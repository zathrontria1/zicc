// Normalize source bodies before ZIR plans call expansion
typedef struct {
    Parser *p;
    Function **by_symbol; // defined function for each symbol present when preparation began
    unsigned symbol_limit;
    unsigned *calls; // call count for each function id
} InlinePreparation;

static InlinePreparation inl;

static Expr *inl_number(unsigned n, Location at)
{
    Expr *e = new_expr(EX_INT, at, type(TY_INT, 0));

    e->value = n;
    return e;
}

enum { INL_CALL_COST = 12 };

static unsigned inl_expr_cost(Expr *e)
{
    unsigned i, n;

    if (!e)
        return 0;

    n = 1;

    if (e->kind == EX_CALL)
        n += INL_CALL_COST;
    if (e->kind == EX_BINARY && (e->op == '*' || e->op == '/' || e->op == '%'))
        n += 8;

    n += inl_expr_cost(e->left) + inl_expr_cost(e->right) + inl_expr_cost(e->third);

    for (i = 0; i < e->arg_count; ++i) {
        n += inl_expr_cost(e->args[i]);
    }

    return n;
}

// Temporaries made after preparation began are never functions
static Function *inl_definition(const Symbol *s)
{
    unsigned index = (unsigned)(s - inl.p->symbols);

    return index < inl.symbol_limit ? inl.by_symbol[index] : NULL;
}

static void inl_count_calls_expr(Expr *e)
{
    unsigned i;

    if (!e)
        return;

    if (e->kind == EX_CALL && e->symbol && inl_definition(e->symbol)) {
        Function *f = inl_definition(e->symbol);

        ++inl.calls[f->id - 1];
    }

    inl_count_calls_expr(e->left);
    inl_count_calls_expr(e->right);
    inl_count_calls_expr(e->third);

    for (i = 0; i < e->arg_count; ++i) {
        inl_count_calls_expr(e->args[i]);
    }
}

static void inl_count_calls(Statement *s)
{
    for (; s; s = s->next) {
        inl_count_calls_expr(s->expression);
        inl_count_calls_expr(s->step);
        inl_count_calls(s->body);
        inl_count_calls(s->alternate);
        inl_count_calls(s->initial);
    }
}

static int inl_compact_literal_guard(Function *f, Expr *test, Expr *yes, Expr *no)
{
    uint32_t value;

    return !f->slots && !f->symbol->noinline && f->symbol->param_count == 0 &&
           known_integer(f->symbol->type) && inl_expr_cost(test) <= 4 &&
           integer_constant(yes, &value) && integer_constant(no, &value);
}

/* Two tail returns have a single scalar result and no exit flag */

static void inl_join_guarded_return(Function *f)
{
    Statement *guard = f->body, *yes, *no, *other;
    Expr *choose;
    uint32_t a, b;
    Type result = f->symbol->type;

    if (f->uses_wide || f->jump_label_count || result.pointers || result.array ||
        (result.base != TY_INT && result.base != TY_CHAR))
        return;
    if (guard && guard->kind == ST_BLOCK && !guard->next)
        guard = guard->body;
    if (!guard || guard->kind != ST_IF || !guard->expression || (guard->alternate && guard->next))
        return;

    other = guard->alternate ? guard->alternate : guard->next;
    no = body_single(other);
    yes = body_single(guard->body);

    if (!no || no->kind != ST_RETURN || no->next || !no->expression || !yes ||
        yes->kind != ST_RETURN || yes->next || !yes->expression || body_effect(yes->expression) ||
        body_effect(no->expression))
        return;

    int effect = body_effect(guard->expression);
    /* A small nullary selection can inline without binding any arguments */
    int compact = inl_compact_literal_guard(f, guard->expression, yes->expression, no->expression);

    if (!f->symbol->internal && !compact)
        return;

    /* Pure if/else can return directly from either arm in a scalar leaf */
    if (guard->alternate && !effect && !compact)
        return;
    if (effect && !compact &&
        !(integer_constant(yes->expression, &a) && integer_constant(no->expression, &b) && a <= 1 &&
          b <= 1 && a != b))
        return;

    choose = new_expr(EX_CHOOSE, guard->location, f->symbol->type);
    choose->left = guard->expression;
    choose->right = yes->expression;
    choose->third = no->expression;
    yes->expression = no->expression = NULL;
    free_statements(guard->body);
    free_statements(other);
    guard->kind = ST_RETURN;
    guard->expression = choose;
    guard->body = guard->alternate = guard->next = NULL;
}

static int literal_integer_tree(Expr *e)
{
    if (!e)
        return 1;
    if (!numeric(e->type) || e->type.base == TY_FLOAT || e->type.base == TY_DOUBLE ||
        volatile_expression(e))
        return 0;
    if (e->kind == EX_INT || e->kind == EX_OBJECT)
        return 1;
    if (e->kind != EX_CAST && e->kind != EX_UNARY && e->kind != EX_BINARY && e->kind != EX_CHOOSE)
        return 0;

    return literal_integer_tree(e->left) && literal_integer_tree(e->right) &&
           literal_integer_tree(e->third);
}

static void inl_replace_return_jumps(Statement *s, Statement **targets)
{
    for (; s; s = s->next) {
        if (s->kind == ST_GOTO) {
            Statement *target = targets[s->jump_label];

            s->kind = target->kind;
            s->expression = body_clone(target->expression);
            s->jump_label = 0;
            continue;
        }

        inl_replace_return_jumps(s->initial, targets);
        inl_replace_return_jumps(s->body, targets);
        inl_replace_return_jumps(s->alternate, targets);
    }
}

static void inl_literal_return_labels(Function *f)
{
    if (!f->jump_label_count || f->body->kind != ST_BLOCK || body_asm_statements(f->body))
        return;

    unsigned count = 0;

    for (Statement *s = f->body->body; s; s = s->next) {
        if (s->kind == ST_LABEL && s->body && !s->body->next && s->body->expression &&
            ((s->body->kind == ST_RETURN && s->body->expression->kind == EX_INT) ||
             (s->body->kind == ST_EXPR && body_termination_call(s->body->expression))))
            ++count;
    }

    if (count != f->jump_label_count)
        return;

    Statement **targets = allocate((count + 1) * sizeof *targets);

    for (Statement *s = f->body->body; s; s = s->next) {
        if (s->kind == ST_LABEL)
            targets[s->jump_label] = s->body;
    }

    inl_replace_return_jumps(f->body, targets);

    for (Statement *s = f->body->body; s; s = s->next) {
        if (s->kind == ST_LABEL) {
            s->kind = ST_BLOCK;
            s->jump_label = 0;
        }
    }

    free(targets);
    f->jump_label_count = 0;
}

static int inl_labels_without_jumps(Statement *s, int remove)
{
    for (; s; s = s->next) {
        if (s->kind == ST_GOTO)
            return 0;
        if (!inl_labels_without_jumps(s->initial, remove) ||
            !inl_labels_without_jumps(s->body, remove) ||
            !inl_labels_without_jumps(s->alternate, remove))
            return 0;

        if (remove && s->kind == ST_LABEL) {
            s->kind = ST_BLOCK;
            s->jump_label = 0;
        }
    }

    return 1;
}

/* A trailing jump to the next label can fall through enclosing blocks
 * and conditional arms. A loop or switch has its own continuation. */
static void inl_drop_fallthrough_jumps(Statement *s, unsigned following)
{
    for (; s; s = s->next) {
        Statement *next = s->next;

        while (next && next->kind == ST_EMPTY) {
            next = next->next;
        }

        unsigned label = next ? (next->kind == ST_LABEL ? next->jump_label : 0) : following;

        if (s->kind == ST_GOTO && s->jump_label == label) {
            s->kind = ST_EMPTY;
            s->jump_label = 0;
            continue;
        }

        int falls_through = s->kind == ST_BLOCK || s->kind == ST_IF || s->kind == ST_LABEL;

        inl_drop_fallthrough_jumps(s->initial, 0);
        inl_drop_fallthrough_jumps(s->body, falls_through ? label : 0);
        inl_drop_fallthrough_jumps(s->alternate, falls_through ? label : 0);
    }
}

static Expr **inl_offset_post_dereference(Expr **at, Symbol *cursor)
{
    Expr *e = *at;

    if (!e || volatile_expression(e) || e->type.pointers || !numeric(e->type) ||
        e->type.base == TY_FLOAT || e->type.base == TY_DOUBLE)
        return NULL;
    if (e->kind == EX_DEREF && e->left->kind == EX_POST && e->left->op == TOK_INC &&
        e->left->left->kind == EX_OBJECT && e->left->left->symbol == cursor)
        return &e->left;
    if (e->kind == EX_CAST)
        return inl_offset_post_dereference(&e->left, cursor);

    uint32_t amount;

    if (e->kind == EX_BINARY && (e->op == TOK_SHL || e->op == TOK_SHR) &&
        integer_constant(e->right, &amount))
        return inl_offset_post_dereference(&e->left, cursor);

    return NULL;
}

/* Read through the original private cursor and form its advanced value
 * separately. The shifted temporary is only used as a near offset. */
static int inl_forward_post_offset(Function *f, Expr *store, Statement *last)
{
    Expr *result = last->expression;
    Symbol *temp = store->left->symbol;

    if (result->kind != EX_BINARY || result->op != '+' || !result->type.pointers ||
        far_pointer(result->type) || result->left->kind != EX_OBJECT)
        return 0;

    Expr *offset = result->right;

    while (offset->kind == EX_CAST && !offset->type.pointers && numeric(offset->type) &&
           offset->type.base != TY_FLOAT && offset->type.base != TY_DOUBLE) {
        offset = offset->left;
    }

    if (offset->kind != EX_OBJECT || offset->symbol != temp)
        return 0;

    Symbol *cursor = result->left->symbol;

    if (cursor->owner != f->id || !loop_private(cursor) || object_volatile(cursor->type) ||
        !cursor->type.pointers || far_pointer(cursor->type) || !width(pointed_type(cursor->type)))
        return 0;

    Expr *value = body_clone(store->right);
    Expr **at = inl_offset_post_dereference(&value, cursor);

    if (!at) {
        free_expression(value);
        return 0;
    }

    Expr *post = *at;

    *at = post->left;
    post->left = NULL;
    free_expression(post);
    Expr *advance = new_expr(EX_BINARY, result->location, result->left->type);

    advance->op = '+';
    advance->left = result->left;
    advance->right = inl_number(1, result->location);
    result->left = advance;
    value = convert(value, unqualified_value(temp->type));
    scalar_replace_expr(&result->right, temp, value);
    free_expression(value);
    return 1;
}

/* A two-statement pure return wrapper does not need a snapshot of a
 * private temporary used just once. Preserve the assignment conversion. */
static void inl_forward_return_temporary(Function *f)
{
    Statement *items[2];

    unsigned count = 0;

    if (!reduction_statements(f->body, items, &count, 2) || count != 2 ||
        items[0]->kind != ST_EXPR || items[1]->kind != ST_RETURN)
        return;

    Statement *first = items[0], *last = items[1];
    Expr *store = first->expression, *result = last->expression;

    if (!store || store->kind != EX_ASSIGN || store->op || store->left->kind != EX_OBJECT ||
        !result)
        return;

    Symbol *v = store->left->symbol;

    if (v->owner != f->id || !v->scope || v->storage || object_volatile(v->type) ||
        expression_references(result, v) != 1 || loop_mentions(store->right, v))
        return;

    if (literal_integer_tree(store->right) && literal_integer_tree(result)) {
        Expr *value = convert(body_clone(store->right), unqualified_value(v->type));

        scalar_replace_expr(&last->expression, v, value);
        free_expression(value);
    } else if (!inl_forward_post_offset(f, store, last))
        return;

    first->kind = ST_EMPTY;
    first->expression = NULL;
    free_expression(store);
}

/* Dead local tables should not make a private, once-called leaf look
 * expensive to clone. A discarded table may expose another dead home. */
static void inl_prepare_local_tables(Function *f)
{
    if (!f->symbol->internal || f->symbol->address_taken || f->symbol->noinline ||
        f->symbol->interrupt || inl.calls[f->id - 1] != 1 || f->slots < 24 || f->jump_label_count ||
        f->uses_wide || f->aggregate_abi || f->uses_bitfields)
        return;

    for (unsigned i = 0; i < inl.p->symbol_count; ++i) {
        Symbol *s = &inl.p->symbols[i];

        if (s->owner != f->id || !s->offset || !s->scope ||
            !(s->type.array || structure_object(s->type)) || width(s->type) < 16)
            continue;

        cg.function = f;
        unsigned slots = f->slots;
        body_drop_unused_homes(f);

        if (f->slots < slots) {
            body_drop_unused_homes(f);
            body_optimize(f);
        }

        return;
    }
}

static void prepare_zir_bodies(Parser *p)
{
    Function *f;

    memset(&inl, 0, sizeof inl);
    inl.p = p;
    inl.symbol_limit = p->symbol_count;
    inl.by_symbol = allocate((p->symbol_count + 1) * sizeof *inl.by_symbol);
    inl.calls = allocate((p->function_count + 1) * sizeof *inl.calls);

    for (f = p->functions; f; f = f->next) {
        inl.by_symbol[f->symbol - p->symbols] = f;
    }

    if (!p->no_inline && !p->no_strength_reduction && !p->no_body_optimizations)
        for (f = p->functions; f; f = f->next) {
            if (!f->symbol->interrupt && !body_asm_statements(f->body)) {
                if (!f->jump_label_count)
                    continue;

                body_simplify_branches(f->body, f->symbol->type);
                inl_drop_fallthrough_jumps(f->body, 0);
                inl_literal_return_labels(f);

                if (f->jump_label_count && inl_labels_without_jumps(f->body, 0)) {
                    inl_labels_without_jumps(f->body, 1);
                    f->jump_label_count = 0;
                }
            }
        }

    if (!p->no_body_optimizations && !p->no_strength_reduction)
        for (f = p->functions; f; f = f->next) {
            if (!f->jump_label_count && !body_asm_statements(f->body)) {
                body_fold_constant_switches(f->body);

                if (!p->no_inline && !f->symbol->interrupt) {
                    cg.function = f;
                    inl_forward_return_temporary(f);
                }
            }
        }

    if (!p->no_inline && !p->no_body_optimizations)
        for (f = p->functions; f; f = f->next) {
            inl_join_guarded_return(f);
        }

    for (f = p->functions; f; f = f->next) {
        inl_count_calls(f->body);
    }

    if (!p->no_inline && !p->no_body_optimizations && !p->no_strength_reduction)
        for (f = p->functions; f; f = f->next) {
            inl_prepare_local_tables(f);
        }

    /* Estimate a called fixed-trip loop after the existing bounded
     * transformations have had a chance to reduce it to fixed stores. */
    if (!p->no_inline && !p->no_body_optimizations && !p->no_strength_reduction &&
        !p->no_loop_unroll)

        for (f = p->functions; f; f = f->next) {
            Statement *items[2], *loop, *guarded;

            unsigned count = 0;
            uint32_t bound;

            if (!inl.calls[f->id - 1] || f->symbol->noinline || f->symbol->interrupt ||
                f->uses_wide || f->aggregate_abi || f->jump_label_count ||
                !reduction_statements(f->body, items, &count, 2) || !count ||
                body_asm_statements(f->body))
                continue;

            guarded = items[count - 1];

            if (guarded->kind == ST_IF && !guarded->alternate)
                guarded = body_single(guarded->body);

            if (!f->symbol->param_count && guarded && guarded->kind == ST_DO && !guarded->next &&
                guarded->expression && guarded->expression->kind == EX_BINARY &&
                integer_constant(guarded->expression->right, &bound) &&
                bound <= FIXED_STORE_TRIPS) {
                cg.function = f;
                body_optimize(f);
                continue;
            }

            if (count != 1)
                continue;

            loop = items[0];

            if (loop->kind != ST_FOR || !loop->expression)
                continue;

            if (!f->symbol->param_count && loop->expression->kind == EX_BINARY) {
                if (!integer_constant(loop->expression->right, &bound) || bound > FIXED_INDEX_TRIPS)
                    continue;
            } else {
                Statement *initial = body_single(loop->initial);
                Expr *set = initial ? initial->expression : NULL, *test = loop->expression;

                if (f->symbol->param_count != 1 || !f->symbol->params[0].pointers || loop->step ||
                    test->kind != EX_PRE || test->op != TOK_DEC || !initial || initial->next ||
                    initial->kind != ST_EXPR || !set || set->kind != EX_ASSIGN || set->op ||
                    set->left->kind != EX_OBJECT || !body_equal(set->left, test->left) ||
                    !integer_constant(set->right, &bound) || !bound ||
                    bound > FIXED_INDEX_TRIPS + 1)
                    continue;
            }

            cg.function = f;
            body_optimize(f);
        }

    free(inl.by_symbol);
    free(inl.calls);
    inl.by_symbol = NULL;
    inl.calls = NULL;
}

static int prepare_zir_inline_caller(Function *f)
{
    cg.function = f;
    body_optimize(f);
    f->frame = f->slots ? f->slots + 4 : 0;
    return 1;
}
