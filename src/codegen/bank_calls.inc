/* Private out-of-line entries, never AST inlining. Public signatures and the
 * unknown-pointer path retain the normal ABI. Only actual object extents prove
 * containment; a bank number alone is not a sufficient proof. */
typedef struct BankVariant {
    Function *function;
    FarLeafPlan plan;
    ReductionPlan reduction;
    int is_reduction;
    Expr *anchor;
    unsigned mask;
    int used;
    char entry[196];
} BankVariant;

// Private state owned by bank_calls.inc for fixed-bank call specializations
typedef struct {
    BankVariant *variants[256]; // planned private specialized entries
    unsigned count; // number of entries in variants[]
} BankCallState;

static BankCallState bank_state;

static Expr *bank_root(Expr *e)
{
    while (e->kind == EX_CAST && value_type(e->type).pointers &&
           value_type(e->left->type).pointers) {
        e = e->left;
    }

    return e;
}

static int bank_object(Expr *e, unsigned *bytes)
{
    Symbol *s;

    e = bank_root(e);

    if (e->kind == EX_STRING) {
        *bytes = (unsigned)e->string->size;
        return 2;
    }

    if (e->kind == EX_OBJECT && e->symbol->type.array)
        s = e->symbol;
    else if (e->kind == EX_ADDRESS && e->left->kind == EX_OBJECT && !e->left->symbol->function)
        s = e->left->symbol;
    else
        return 0;

    *bytes = width(s->type);
    if (!*bytes || *bytes > 65535)
        return 0;
    if (s->wram)
        return 0;
    if (s->type.banked)
        return s->defined && s->initializer ? 2 : 0;

    return 1;
}

static void bank_symbol_name(Expr *e, char *name, size_t size)
{
    Symbol *s;

    e = bank_root(e);

    if (e->kind == EX_STRING) {
        e->string->used = 1;
        snprintf(name, size, "__str_%s_%u", cg.parser->unit, e->string->id);
    } else {
        s = e->kind == EX_ADDRESS ? e->left->symbol : e->symbol;
        s->used = 1;
        snprintf(name, size, "%s", s->asm_name);
    }
}

static void bank_reference(Expr *e)
{
    char name[140];

    bank_symbol_name(e, name, sizeof name);
    code("%s", name);
}

static int bank_reduction_signature(Symbol *s)
{
    Type base, bound;

    if (s->param_count < 2)
        return 0;

    base = value_type(s->params[0]);
    bound = value_type(s->params[1]);
    return far_pointer(base) && base.pointers == 1 && base.base == TY_STRUCT && !bound.pointers &&
           bound.base == TY_INT && !bound.is_unsigned;
}

static int bank_signature(Expr *call, unsigned *mask, Expr **anchor)
{
    unsigned i, bytes;
    int kind;
    Symbol *s = call->symbol;

    *mask = 0;
    *anchor = NULL;
    if (!s || s->noclone || structure_object(s->type) || volatile_expression(call) ||
        call->arg_count != 2 || s->param_count != 2 || s->variadic || s->interrupt)
        return 0;

    if (bank_reduction_signature(s)) {
        kind = bank_object(call->args[0], &bytes);

        if (!kind)
            return 0;

        if (kind == 2) {
            *mask = 1;
            *anchor = call->args[0];
        }

        return 1;
    }

    for (i = 0; i < 2; ++i) {
        Type t = value_type(s->params[i]);

        if (t.pointers != 1 || t.base != TY_CHAR || width(pointed_type(t)) != 1)
            return 0;

        if (far_pointer(t)) {
            kind = bank_object(call->args[i], &bytes);

            if (!kind)
                return 0;

            if (kind == 2) {
                *mask |= 1u << i;
                *anchor = call->args[i];
            }
        }
    }

    /* Absolute long,Y does not exist. Retain the general path for two ROM
     * cursors rather than changing DBR or adding per-character bank switches. */
    return *mask != 3;
}

static void bank_find_calls(Expr *e)
{
    unsigned i, mask;
    Expr *anchor;
    Function *f;

    BankVariant *v;
    Function *saved;

    if (!e)
        return;

    if (e->kind == EX_CALL && !e->inline_in_zir && bank_state.count < 256 &&
        bank_signature(e, &mask, &anchor)) {
        for (i = 0; i < bank_state.count; ++i) {
            if (bank_state.variants[i]->function->symbol == e->symbol &&
                bank_state.variants[i]->mask == mask)
                break;
        }

        if (i == bank_state.count) {
            for (f = cg.parser->functions; f && f->symbol != e->symbol; f = f->next) {
            }

            if (f && !volatile_statements(f->body)) {
                FarLeafPlan plan = {0};
                ReductionPlan reduction = {0};
                int near, accepted, is_reduction = bank_reduction_signature(e->symbol);

                saved = cg.function;
                cg.function = f;
                accepted = is_reduction
                               ? reduction_plan(f, &reduction)
                               : far_leaf_plan(f, &plan) && far_indexed_plan(&plan.loop, &near) &&
                                     !plan.loop.remaining && plan.loop.pointer_count == 2 &&
                                     plan.loop.instruction_count <= 48;
                cg.function = saved;

                if (accepted) {
                    for (i = 0; i < plan.loop.instruction_count; ++i) {
                        LoopInstruction *instruction = &plan.loop.instructions[i];

                        unsigned parameter =
                            (unsigned)loop_parameter(f, plan.loop.pointers[instruction->reg]);

                        if (instruction->kind == LOOP_STORE && (mask & (1u << parameter)))
                            accepted = 0;
                    }

                    for (i = 0; i < plan.ns; ++i) {
                        unsigned j;

                        for (j = 0; j < 2; ++j) {
                            if (plan.loop.pointers[j] ==
                                plan.stores[i]->expression->left->left->symbol)
                                break;
                        }

                        if (mask & (1u << (unsigned)loop_parameter(f, plan.loop.pointers[j])))
                            accepted = 0;
                    }

                    if (accepted) {
                        v = allocate(sizeof *v);
                        v->function = f;
                        v->plan = plan;
                        v->reduction = reduction;
                        v->is_reduction = is_reduction;
                        v->mask = mask;
                        v->anchor = anchor;
                        snprintf(v->entry, sizeof v->entry, "__bank_%s_%u_%u", cg.parser->unit,
                                 f->id, mask);
                        bank_state.variants[bank_state.count++] = v;
                        f->has_bank_entries = 1;
                    }
                }
            }
        }
    }

    bank_find_calls(e->left);
    bank_find_calls(e->right);
    bank_find_calls(e->third);

    for (i = 0; i < e->arg_count; ++i) {
        bank_find_calls(e->args[i]);
    }
}

static void bank_statements(Statement *s)
{
    for (; s; s = s->next) {
        bank_find_calls(s->expression);
        bank_find_calls(s->step);
        bank_statements(s->initial);
        bank_statements(s->body);
        bank_statements(s->alternate);
    }
}

static void bank_prepare(void)
{
    Function *f;

    memset(&bank_state, 0, sizeof bank_state);

    if (cg.parser->no_bank_specialization || cg.parser->no_register_loops)
        return;

    for (f = cg.parser->functions; f; f = f->next) {
        if (!f->symbol->inline_omit)
            bank_statements(f->body);
    }

    cg.function = NULL;
}

// The caller and private entry share the same link-time bank proof
static const char *bank_call_entry(Expr *e)
{
    unsigned i, j, mask, bytes;
    Expr *anchor;
    BankVariant *v;

    if (!bank_state.count || !bank_signature(e, &mask, &anchor)) {
        return NULL;
    }

    for (i = 0; i < bank_state.count; ++i) {
        if (bank_state.variants[i]->function->symbol == e->symbol &&
            bank_state.variants[i]->mask == mask)
            break;
    }

    if (i == bank_state.count) {
        return NULL;
    }

    v = bank_state.variants[i];
    v->used = 1;

    for (j = 0; j < 2; ++j) {
        if (mask & (1u << j)) {
            bank_object(e->args[j], &bytes);
            code(".assert .bankbyte(");
            bank_reference(e->args[j]);
            code(") = .bankbyte(");
            bank_reference(v->anchor);
            code("), lderror, \"specialized ROM bank changed\"\n.assert .bankbyte(");
            bank_reference(e->args[j]);
            code(") = .bankbyte(");
            bank_reference(e->args[j]);
            code(" + $%04X), lderror, \"specialized ROM object crosses bank\"\n", bytes - 1);
        }
    }

    return v->entry;
}

static MirFunc *bank_select_loop(BankVariant *v, const char *rom_symbol)
{
    FarLeafPlan *leaf = &v->plan;
    RegisterLoop *loop = &leaf->loop;
    BankLoopStore stores[128];
    BankLoopPlan plan = {
        .instructions = loop->instructions,
        .instruction_count = loop->instruction_count,
        .predicates = loop->predicates,
        .predicate_count = loop->predicate_count,
        .sentinel = loop->sentinel,
        .stores = stores,
        .store_count = leaf->ns,
        .result_test = leaf->predicate ? &leaf->result : NULL,
        .return_cursor = leaf->return_pointer,
        .coefficient = leaf->coefficient,
        .constant = leaf->constant,
        .result_type = v->function->symbol->type,
    };

    if (!v->mask && loop->strides[0] != 1) {
        plan.cursor_x = 1;
    }

    for (int cursor = 0; cursor < 2; ++cursor) {
        unsigned parameter = (unsigned)loop_parameter(v->function, loop->pointers[cursor]);

        if (v->mask & (1u << parameter)) {
            plan.cursor_x = cursor;
        }
    }

    plan.parameter_x = loop_parameter(v->function, loop->pointers[plan.cursor_x]);

    for (unsigned i = 0; i < leaf->ns; ++i) {
        Expr *expr = leaf->stores[i]->expression;
        uint32_t value;

        integer_constant(expr->right, &value);
        stores[i].value = value & 255;
        stores[i].cursor = loop->pointers[0] == expr->left->left->symbol ? 0 : 1;
    }

    return mir_select_bank_loop(v->entry, rom_symbol, &plan, cg.parser->long_return);
}

static void bank_emit_variant(BankVariant *v, const IrEmitCallbacks *cb)
{
    const char *entry = v->entry;
    const char *banks;
    const char *rom_symbol = NULL;
    char anchor[140];
    MirFunc *mir;

    if (v->mask) {
        bank_symbol_name(v->anchor, anchor, sizeof anchor);
        rom_symbol = anchor;
        code("__bank_value_%s = .bankbyte(%s)\n.export __bank_value_%s\n", entry + 1, anchor, entry + 1);
    }

    if (v->is_reduction) {
        ReductionPlan *plan = &v->reduction;

        banks = rom_symbol ? "RW" : "NW";
        cb->need_helper(NULL, "__mul16x32");
        mir = mir_select_bank_reduction(entry, rom_symbol, plan->stride, plan->lo, plan->ro,
                                         cg.parser->long_return);
    } else {
        banks = v->mask == 1 ? "RN" : v->mask == 2 ? "NR" : "NN";
        mir = bank_select_loop(v, rom_symbol);
    }

    if (cg.parser->ir_verify && !mir_func_verify(mir, stderr)) {
        mir_func_print(mir, stderr);
        exit(EXIT_FAILURE);
    }

    if (cg.parser->ir_dump & IR_DUMP_MIR) {
        mir_func_print(mir, stderr);
    }

    code("; bank specialization: %s %s %s\n", entry, v->function->symbol->asm_name, banks);
    mir_emit_function(mir, cg.parser, cb, NULL);
    mir_func_destroy(mir);
}

static void bank_emit(const IrEmitCallbacks *cb)
{
    for (unsigned i = 0; i < bank_state.count; ++i) {
        BankVariant *variant = bank_state.variants[i];

        if (variant->used) {
            bank_emit_variant(variant, cb);
        }

        free(variant);
    }
}
