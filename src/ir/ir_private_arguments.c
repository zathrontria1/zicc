// Discover and apply facts about every direct call to a private function

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

enum { ARG_UNKNOWN, ARG_INTEGER, ARG_OBJECT, ARG_NEAR };

struct IrPrivateArgument {
    Symbol *object;
    String *string;
    uint64_t integer;
    int32_t offset;
    int32_t bank;
    IrType type;
    IrAddrSpace space;
    uint8_t kind;
    uint8_t widen;
};

typedef struct {
    IrFunc *ir;
    IrPrivateArgument *incoming;
    unsigned calls;
    unsigned observed;
    int exposed;
    int can_narrow;
} PrivateFunction;

static int emits_body(const Symbol *s)
{
    return !s->inline_omit && (!s->inline_hint || s->internal || s->inline_external);
}

static int near_encoding(IrPrivateArgument fact)
{
    return fact.kind == ARG_NEAR || (fact.kind == ARG_OBJECT && fact.widen);
}

static int same_argument(IrPrivateArgument a, IrPrivateArgument b)
{
    return a.kind == b.kind && a.integer == b.integer && a.object == b.object &&
           a.string == b.string && a.offset == b.offset && a.bank == b.bank &&
           a.type == b.type && a.space == b.space && a.widen == b.widen;
}

static IrPrivateArgument meet_arguments(IrPrivateArgument a, IrPrivateArgument b)
{
    if (same_argument(a, b)) {
        return a;
    }

    if (near_encoding(a) && near_encoding(b)) {
        return (IrPrivateArgument){.kind = ARG_NEAR};
    }

    return (IrPrivateArgument){0};
}

static IrPrivateArgument argument_fact(const IrFunc *ir, IrValId id, unsigned budget);

static IrPrivateArgument block_argument_fact(const IrFunc *ir, const IrValue *value,
                                              unsigned budget)
{
    const IrBlock *block = ir->blocks[value->def_block];
    IrPrivateArgument joined = {0};
    unsigned index = value->def_param_index;
    unsigned seen = 0;

    for (unsigned i = 0; i < block->pred_count; ++i) {
        const IrInst *branch = ir->blocks[block->preds[i]]->last;
        const IrValList *args = NULL;
        IrPrivateArgument fact;

        if (!branch) {
            return (IrPrivateArgument){0};
        }

        if (branch->op == IR_BR) {
            args = &branch->u.br.args;
        } else if (branch->op == IR_COND_BR) {
            if (branch->u.cond_br.true_target == block->id &&
                branch->u.cond_br.false_target == block->id) {
                return (IrPrivateArgument){0};
            }

            args = branch->u.cond_br.true_target == block->id
                       ? &branch->u.cond_br.true_args : &branch->u.cond_br.false_args;
        }

        if (!args || index >= args->count) {
            return (IrPrivateArgument){0};
        }

        fact = argument_fact(ir, args->items[index], budget);
        joined = seen++ ? meet_arguments(joined, fact) : fact;

        if (joined.kind == ARG_UNKNOWN) {
            break;
        }
    }

    return joined;
}

static IrPrivateArgument argument_fact(const IrFunc *ir, IrValId id, unsigned budget)
{
    const IrValue *value = &ir->values[id];
    const IrInst *def = value->def_inst;
    uint64_t integer;
    uint64_t pointer;

    if (!budget) {
        return (IrPrivateArgument){0};
    }

    if (value->is_param) {
        return block_argument_fact(ir, value, budget - 1);
    }

    if (ir_type_is_int(value->type) && ir_type_bytes(value->type) <= 2 &&
        ir_const_integer(ir, id, &integer)) {
        return (IrPrivateArgument){.kind = ARG_INTEGER, .integer = integer};
    }

    if (!def) {
        return (IrPrivateArgument){0};
    }

    if (def->op == IR_PARAM && ir->ast_func->private_arguments) {
        return ir->ast_func->private_arguments[def->u.param.index];
    }

    if (def->op == IR_SYM_ADDR && !def->u.sym.is_func_adapter &&
        (def->u.sym.str || (def->u.sym.sym && !def->u.sym.sym->owner &&
                           !def->u.sym.sym->function))) {
        return (IrPrivateArgument){
            .kind = ARG_OBJECT, .object = def->u.sym.sym, .string = def->u.sym.str,
            .offset = def->u.sym.offset, .bank = def->u.sym.fixed_bank,
            .type = value->type, .space = value->addr_space,
        };
    }

    if (def->op == IR_NEAR_TO_FAR) {
        IrPrivateArgument near = argument_fact(ir, def->ops[0], budget - 1);

        if (near.kind == ARG_OBJECT && near.type == IR_PTR16) {
            near.widen = 1;
            return near;
        }

        return (IrPrivateArgument){.kind = ARG_NEAR};
    }

    if (value->type == IR_PTR24) {
        if (def->op == IR_CONST) {
            pointer = def->u.imm.u64;
        } else if (def->op == IR_INT_TO_PTR && ir_const_integer(ir, def->ops[0], &integer)) {
            pointer = integer & 0xffffffu;
        } else {
            return (IrPrivateArgument){0};
        }

        // The zero word decodes to null, so $7E0000 needs all three bytes
        if (pointer == 0 || (pointer > 0x7e0000u && pointer <= 0x7effffu)) {
            return (IrPrivateArgument){.kind = ARG_NEAR};
        }
    }

    return (IrPrivateArgument){0};
}

static IrInst *insert_parameter_value(IrFunc *ir, IrBlock *entry, IrInst *param,
                                      IrOp op, IrType type, IrAddrSpace space)
{
    IrInst *value = ir_inst_create(ir, op, type, space);

    ir_block_insert_before(entry, param->next, value);
    ir->values[value->result].def_block = entry->id;
    return value;
}

static void set_object_value(IrFunc *ir, IrInst *value, const IrPrivateArgument *fact)
{
    char name[96];

    if (fact->string) {
        snprintf(name, sizeof name, "__str_%s_%u", ir->parser->unit, fact->string->id);
    }

    value->u.sym.sym = fact->object;
    value->u.sym.str = fact->string;
    value->u.sym.name = ir_pool_strdup(&ir->pool, fact->string ? name : fact->object->asm_name);
    value->u.sym.offset = fact->offset;
    value->u.sym.fixed_bank = fact->bank;
    value->u.sym.is_func_adapter = 0;
    value->u.sym.is_wide_adapter = 0;
}

int ir_private_argument_is_near(const Function *f, unsigned index)
{
    return f && f->private_arguments && f->private_arguments[index].kind == ARG_NEAR;
}

Type ir_private_argument_type(const Function *f, unsigned index)
{
    Type type = f->symbol->params[index];

    if (ir_private_argument_is_near(f, index)) {
        type.far_pointers &= ~ast_pointer_bit(type.pointers);
    }

    return type;
}

void ir_apply_private_arguments(IrFunc *ir, int narrow)
{
    const IrPrivateArgument *facts = ir->ast_func ? ir->ast_func->private_arguments : NULL;
    IrBlock *entry = ir->blocks[0];

    if (!facts) {
        return;
    }

    for (IrInst *param = entry->first; param; param = param->next) {
        const IrPrivateArgument *fact;
        IrInst *address;
        IrInst *wide;

        if (param->op != IR_PARAM) {
            continue;
        }

        fact = &facts[param->u.param.index];

        if (fact->kind == ARG_INTEGER) {
            param->op = IR_CONST;
            param->u.imm.u64 = fact->integer;
        } else if (fact->kind == ARG_OBJECT && fact->widen) {
            address = insert_parameter_value(ir, entry, param, IR_SYM_ADDR,
                                             fact->type, fact->space);
            set_object_value(ir, address, fact);
            wide = insert_parameter_value(ir, entry, address, IR_NEAR_TO_FAR,
                                          param->type, param->addr_space);
            wide->ops[0] = address->result;
            wide->op_count = 1;
            ir_func_replace_all_uses(ir, param->result, wide->result);
            param->op = IR_UNDEF;
        } else if (fact->kind == ARG_OBJECT) {
            param->op = IR_SYM_ADDR;
            param->addr_space = fact->space;
            ir->values[param->result].addr_space = fact->space;
            set_object_value(ir, param, fact);
        } else if (narrow && fact->kind == ARG_NEAR && param->type == IR_PTR24) {
            wide = insert_parameter_value(ir, entry, param, IR_NEAR_TO_FAR,
                                          IR_PTR24, param->addr_space);
            ir_func_replace_all_uses(ir, param->result, wide->result);
            wide->ops[0] = param->result;
            wide->op_count = 1;
            param->type = IR_PTR16;
            param->addr_space = AS_NEAR;
            ir->values[param->result].type = IR_PTR16;
            ir->values[param->result].addr_space = AS_NEAR;
        }
    }
}

static int candidate(const Function *f, const PrivateFunction *record)
{
    const Symbol *s = f->symbol;

    return s->internal && !s->external && !s->address_taken && !record->exposed &&
           !s->variadic && !s->old_style && !s->interrupt && !f->uses_varargs &&
           !f->aggregate_abi && !f->uses_wide && !f->jump_label_count &&
           s->param_count > 0 && record->calls;
}

static void record_references(Parser *p, PrivateFunction *functions, const IrFunc *ir)
{
    for (unsigned i = 0; i < ir->block_count; ++i) {
        for (const IrInst *inst = ir->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_SYM_ADDR && inst->u.sym.sym && inst->u.sym.sym->function) {
                functions[inst->u.sym.sym - p->symbols].exposed = 1;
            } else if (inst->op == IR_CALL && inst->u.call.callee &&
                       inst->u.call.callee_val == IR_VAL_NONE) {
                const Symbol *callee = inst->u.call.callee;
                PrivateFunction *record = &functions[callee - p->symbols];

                ++record->calls;

                if (inst->u.call.args.count != (unsigned)callee->param_count) {
                    record->exposed = 1;
                }
            } else if (inst->op == IR_INLINE_ASM) {
                functions[ir->symbol - p->symbols].exposed = 1;
            }
        }
    }
}

static void collect_arguments(const Parser *p, PrivateFunction *functions, const IrFunc *ir)
{
    for (unsigned i = 0; i < ir->block_count; ++i) {
        for (const IrInst *inst = ir->blocks[i]->first; inst; inst = inst->next) {
            PrivateFunction *target;

            if (inst->op != IR_CALL || !inst->u.call.callee ||
                inst->u.call.callee_val != IR_VAL_NONE) {
                continue;
            }

            target = &functions[inst->u.call.callee - p->symbols];

            if (!target->incoming) {
                continue;
            }

            for (unsigned k = 0; k < (unsigned)target->ir->symbol->param_count; ++k) {
                IrPrivateArgument fact = {0};

                if (inst->u.call.args.count == (unsigned)target->ir->symbol->param_count) {
                    fact = argument_fact(ir, inst->u.call.args.items[k], 8);
                }

                target->incoming[k] = target->observed
                                          ? meet_arguments(target->incoming[k], fact) : fact;
            }

            ++target->observed;
        }
    }
}

static int update_arguments(Parser *p, PrivateFunction *functions)
{
    int changed = 0;

    for (unsigned i = 0; i < p->symbol_count; ++i) {
        PrivateFunction *record = &functions[i];
        IrPrivateArgument *facts;

        if (!record->incoming || !record->observed) {
            continue;
        }

        facts = record->ir->ast_func->private_arguments;

        for (unsigned k = 0; k < (unsigned)record->ir->symbol->param_count; ++k) {
            IrPrivateArgument fact = record->incoming[k];

            if (fact.kind == ARG_NEAR && !record->can_narrow) {
                continue;
            }

            if (fact.kind != ARG_UNKNOWN && facts[k].kind == ARG_UNKNOWN) {
                facts[k] = fact;
                changed = 1;
            }
        }

        record->observed = 0;
    }

    return changed;
}

void ir_prepare_private_arguments(Parser *p)
{
    PrivateFunction *functions;
    Function *first_private;
    unsigned targets = 0;

    if (p->no_body_optimizations || p->no_strength_reduction || p->runtime_objects) {
        return;
    }

    for (first_private = p->functions; first_private; first_private = first_private->next) {
        if (first_private->symbol->internal && first_private->symbol->param_count > 0 &&
            emits_body(first_private->symbol)) {
            break;
        }
    }

    if (!first_private) {
        return;
    }

    functions = calloc(p->symbol_count, sizeof *functions);

    if (!functions) {
        fputs("zicc: out of memory preparing private arguments\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (unsigned i = 0; i < p->symbol_count; ++i) {
        for (const Relocation *r = p->symbols[i].relocations; r; r = r->next) {
            if (r->symbol) {
                functions[r->symbol - p->symbols].exposed = 1;
            }
        }
    }

    for (Function *f = p->functions; f; f = f->next) {
        PrivateFunction *record = &functions[f->symbol - p->symbols];
        char reason[128];

        if (!emits_body(f->symbol)) {
            continue;
        }

        record->ir = ir_lower_inlined_function(p, f, reason, sizeof reason);

        if (!record->ir) {
            goto cleanup;
        }

        record_references(p, functions, record->ir);
    }

    for (Function *f = p->functions; f; f = f->next) {
        PrivateFunction *record = &functions[f->symbol - p->symbols];
        unsigned count = (unsigned)f->symbol->param_count;

        if (!record->ir) {
            continue;
        }

        if (candidate(f, record)) {
            f->ipa_internal = 1;

            if (!f->has_bank_entries) {
                record->incoming = calloc(count, sizeof *record->incoming);
                f->private_arguments = calloc(count, sizeof *f->private_arguments);

                if (!record->incoming || !f->private_arguments) {
                    fputs("zicc: out of memory collecting private arguments\n", stderr);
                    exit(EXIT_FAILURE);
                }

                record->can_narrow = !p->no_bank_specialization && !p->no_known_values;
                ++targets;

                for (unsigned i = 0; i < record->ir->slot_count; ++i) {
                    if (record->ir->slots[i].uses_incoming_stack) {
                        record->can_narrow = 0;
                    }
                }
            }
        }

    }

    if (!targets) {
        goto cleanup;
    }

    {
        uint8_t *needs_opt = calloc(p->symbol_count, sizeof *needs_opt);

        if (!needs_opt) {
            fputs("zicc: out of memory preparing private arguments\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (unsigned i = 0; i < p->symbol_count; ++i) {
            IrFunc *ir = functions[i].ir;

            if (!ir) {
                continue;
            }

            if (functions[i].incoming) {
                needs_opt[i] = 1;
                continue;
            }

            for (uint32_t bi = 0; bi < ir->block_count && !needs_opt[i]; ++bi) {
                for (const IrInst *inst = ir->blocks[bi]->first; inst; inst = inst->next) {
                    if (inst->op == IR_CALL && inst->u.call.callee &&
                        functions[inst->u.call.callee - p->symbols].incoming) {
                        needs_opt[i] = 1;
                        break;
                    }
                }
            }
        }

        for (unsigned i = 0; i < p->symbol_count; ++i) {
            IrFunc *ir = functions[i].ir;

            if (ir && needs_opt[i]) {
                ir_legalize(ir, p);
                ir_mem2reg(ir);
            }
        }

        for (unsigned round = 0; round < 8; ++round) {
            for (unsigned i = 0; i < p->symbol_count; ++i) {
                IrFunc *ir = functions[i].ir;

                if (ir && needs_opt[i]) {
                    if (round == 0u || functions[i].incoming) {
                        ir_apply_private_arguments(ir, 0);
                        ir_gvn_optimize(ir, p);
                        ir_cfg_simplify(ir);
                    }

                    collect_arguments(p, functions, ir);
                }
            }

            if (!update_arguments(p, functions)) {
                break;
            }
        }

        free(needs_opt);
    }

cleanup:
    for (unsigned i = 0; i < p->symbol_count; ++i) {
        if (functions[i].ir) {
            ir_func_destroy(functions[i].ir);
        }

        free(functions[i].incoming);
    }

    free(functions);
}

void ir_release_private_arguments(Parser *p)
{
    for (Function *f = p->functions; f; f = f->next) {
        free(f->private_arguments);
        f->private_arguments = NULL;
    }
}
