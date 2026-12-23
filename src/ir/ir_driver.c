// Top-level IR compilation driver orchestrating ZIR and MIR passes per function

#include "ir_backend.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    KnownValue value;
    int unknown;
} IrArgumentRange;

static void join_argument_range(IrArgumentRange *range, const IrValue *argument)
{
    const IrKnown *known = &argument->known;
    int32_t minimum, maximum;

    if (!known->valid || (!ir_type_is_int(argument->type) && !ir_type_is_ptr(argument->type)) ||
        ir_type_bytes(argument->type) > 2u ||
        (ir_type_is_signed(argument->type) && !known->signed_valid)) {
        range->unknown = 1;
        return;
    }

    minimum = ir_type_is_signed(argument->type) ? known->min : (int32_t)known->umin;
    maximum = ir_type_is_signed(argument->type) ? known->max : (int32_t)known->umax;

    if (!range->value.valid) {
        range->value = (KnownValue){known->zero_mask, known->one_mask, minimum, maximum, 1};
        return;
    }

    range->value.zero &= known->zero_mask;
    range->value.one &= known->one_mask;
    if (minimum < range->value.min) {
        range->value.min = minimum;
    }
    if (maximum > range->value.max) {
        range->value.max = maximum;
    }
}

static int discardable_scalar_instruction(const IrFunc *ir, const IrInst *inst)
{
    switch (inst->op) {
    case IR_ADD: case IR_SUB: case IR_MUL:
    case IR_UDIV: case IR_SDIV: case IR_UMOD: case IR_SMOD:
    case IR_AND: case IR_OR: case IR_XOR: case IR_SHL: case IR_LSHR: case IR_ASHR:
    case IR_NEG: case IR_NOT: case IR_SELECT:
    case IR_ZEXT: case IR_SEXT: case IR_TRUNC:
    case IR_SYM_ADDR: case IR_SLOT_ADDR: case IR_PTR_ADD: case IR_PTR_DIFF:
    case IR_PTR_TO_INT: case IR_INT_TO_PTR: case IR_NEAR_TO_FAR: case IR_FAR_TO_NEAR:
        return 1;
    case IR_CMP:
    case IR_BOOL:
        return !ir_type_is_float(ir->values[inst->ops[0]].type);
    case IR_LOAD:
        return !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));
    case IR_SLOT_LOAD:
        return !(inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));
    default:
        return 0;
    }
}

void ir_seed_static_ranges(Parser *p)
{
    enum { MAX_TARGETS = 64, MAX_RANGE_ARGS = 16 };
    Function *targets[MAX_TARGETS];
    unsigned count = 0;

    if (p->no_known_values || p->no_inline || p->runtime_objects) {
        return;
    }

    for (Function *f = p->functions; f && count < MAX_TARGETS; f = f->next) {
        if (f->ipa_internal) {
            targets[count++] = f;
        }
    }

    IrArgumentRange non_target_joined[MAX_TARGETS][MAX_RANGE_ARGS] = {0};
    int any_pure_const = 0;

    for (unsigned round = 0; round < 2u; ++round) {
        IrArgumentRange joined[MAX_TARGETS][MAX_RANGE_ARGS] = {0};
        int any_changed = 0;

        if (round > 0u && !any_pure_const) {
            memcpy(joined, non_target_joined, sizeof joined);
        }

        for (Function *f = p->functions; f; f = f->next) {
            Symbol *symbol = f->symbol;
            char reason[128];
            IrFunc *ir;
            int is_target = 0;
            int may_be_leaf;

            if (symbol->inline_omit ||
                (symbol->inline_hint && !symbol->internal && !symbol->inline_external)) {
                continue;
            }

            for (unsigned i = 0; i < count; ++i) {
                if (targets[i] == f) {
                    is_target = 1;
                    break;
                }
            }

            may_be_leaf = symbol->defined && !symbol->noinline && !symbol->interrupt &&
                          !symbol->variadic && strcmp(symbol->name, "main") != 0;

            // When there are no internal IPA targets, only pure/discardable leaves need analysis
            if (count == 0u && !may_be_leaf) {
                continue;
            }

            // In round 1, non-target functions cannot change unless a callee became ipa_pure_const
            if (round > 0u && !any_pure_const && !is_target) {
                continue;
            }

            ir = ir_lower_inlined_function(p, f, reason, sizeof reason);
            if (!ir) {
                return;
            }

            if (!may_be_leaf && count > 0u) {
                int calls_target = 0;

                for (uint32_t bi = 0; bi < ir->block_count && !calls_target; ++bi) {
                    for (const IrInst *ci = ir->blocks[bi]->first; ci; ci = ci->next) {
                        if (ci->op == IR_CALL) {
                            if (!ci->u.call.callee) {
                                calls_target = 1;
                            } else {
                                for (unsigned i = 0; i < count; ++i) {
                                    if (ci->u.call.callee == targets[i]->symbol) {
                                        calls_target = 1;
                                        break;
                                    }
                                }
                            }
                        }

                        if (calls_target) {
                            break;
                        }
                    }
                }

                if (!calls_target) {
                    ir_func_destroy(ir);
                    continue;
                }
            }

            ir_apply_private_arguments(ir, 0);
            ir_legalize(ir, p);
            ir_mem2reg(ir);
            // Lower any switch whose target gained block params during mem2reg
            ir_legalize_switches(ir);
            ir_known_optimize(ir, p);
            ir_cfg_simplify(ir);
            ir_gvn_optimize(ir, p);
            ir_loops_optimize(ir, p);
            ir_known_optimize(ir, p);
            ir_gvn_optimize(ir, p);
            ir_cfg_simplify(ir);

            if (!p->no_loop_unroll && !p->no_body_optimizations && ir_unroll_short_loops(ir)) {
                ir_known_optimize(ir, p);
                ir_gvn_optimize(ir, p);
                ir_cfg_simplify(ir);
            }

            // A straight-line scalar leaf can be discarded if all its work has no observable effects
            if (may_be_leaf && !ir->has_sret && ir->block_count == 1u &&
                ir->blocks[0]->last && ir->blocks[0]->last->op == IR_RET) {
                int all_pure = 1;
                int discardable = symbol->internal && !ir->has_volatile && !p->no_body_optimizations;

                for (const IrInst *ci = ir->blocks[0]->first; ci != ir->blocks[0]->last; ci = ci->next) {
                    if (ci->op != IR_CONST && ci->op != IR_NOP && ci->op != IR_INLINE_MARK &&
                        ci->op != IR_PARAM) {
                        all_pure = 0;
                        if (!discardable || !discardable_scalar_instruction(ir, ci)) {
                            discardable = 0;
                            break;
                        }
                    }
                }

                f->ipa_discardable = (uint8_t)discardable;

                if (all_pure) {
                    const IrInst *ret_i = ir->blocks[0]->last;

                    if (ret_i->op_count == 0u) {
                        f->ipa_pure_const = 1u;
                        any_pure_const = 1;
                    } else if (ret_i->op_count == 1u) {
                        const IrValue *rv = &ir->values[ret_i->ops[0]];

                        if (!rv->is_param && rv->def_inst && rv->def_inst->op == IR_CONST &&
                            ir_type_is_int(rv->type)) {
                            f->ipa_pure_const = 2u;
                            f->ipa_const_ret = rv->def_inst->u.imm.u64;
                            any_pure_const = 1;
                        }
                    }
                }
            }

            for (uint32_t bi = 0; bi < ir->block_count; ++bi) {
                for (const IrInst *inst = ir->blocks[bi]->first; inst; inst = inst->next) {
                    if (inst->op != IR_CALL || !inst->u.call.callee) {
                        continue;
                    }

                    for (unsigned i = 0; i < count; ++i) {
                        if (inst->u.call.callee != targets[i]->symbol) {
                            continue;
                        }

                        for (unsigned k = 0; k < inst->u.call.args.count && k < MAX_RANGE_ARGS; ++k) {
                            join_argument_range(&joined[i][k], &ir->values[inst->u.call.args.items[k]]);

                            if (round == 0u && !is_target) {
                                join_argument_range(&non_target_joined[i][k],
                                                    &ir->values[inst->u.call.args.items[k]]);
                            }
                        }

                        break;
                    }
                }
            }

            ir_func_destroy(ir);
        }

        if (count == 0u) {
            break;
        }

        for (unsigned i = 0; i < count; ++i) {
            for (unsigned k = 0; k < MAX_RANGE_ARGS; ++k) {
                int new_valid = joined[i][k].value.valid && !joined[i][k].unknown;

                if (targets[i]->ipa_known_valid[k] != new_valid ||
                    (new_valid && memcmp(&targets[i]->ipa_known[k], &joined[i][k].value,
                                         sizeof(KnownValue)) != 0)) {
                    any_changed = 1;
                }

                targets[i]->ipa_known[k] = joined[i][k].value;
                targets[i]->ipa_known_valid[k] = (uint8_t)new_valid;
            }
        }

        if (!any_changed) {
            break;
        }
    }
}

static int inst_reads_value(const IrInst *inst, IrValId value)
{
    for (uint32_t k = 0; k < inst->op_count; ++k) {
        if (inst->ops[k] == value) {
            return 1;
        }
    }

    return ir_inst_uses_value(inst, value);
}

// A pointer some load or store reads through
static int addresses_memory(const IrFunc *f, IrValId value)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == value) {
                return 1;
            }
        }
    }

    return 0;
}

// Whether pointer can die at the step small once big is made from small. Small must be the first
// step the block makes from pointer, and nothing but big may read pointer after the block's last
// read of small. Otherwise pointer stays alive anyway, and small gives up its folded displacement
// for nothing
static int pointer_dies_at_step(const IrBlock *b, const IrInst *small, const IrInst *big, IrValId pointer)
{
    const IrInst *last_step_read = small;

    for (const IrInst *inst = b->first; inst != small; inst = inst->next) {
        if (inst != big && inst->op == IR_PTR_ADD && inst->ops[0] == pointer) {
            return 0;
        }
    }

    for (const IrInst *inst = small->next; inst; inst = inst->next) {
        if (inst != big && inst_reads_value(inst, small->result)) {
            last_step_read = inst;
        }
    }

    for (const IrInst *inst = last_step_read->next; inst; inst = inst->next) {
        if (inst != big && inst_reads_value(inst, pointer)) {
            return 0;
        }
    }

    return 1;
}

// When a block makes p + a and p + b from one near pointer with a < b, make the larger step
// from the smaller one, right after it, when the larger one only carries the cursor on.
// Then p can die at its first step, and the cursor can keep one home, as in *p++ = x; *p++ = y
static void rebase_pointer_steps(IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        for (IrInst *small = b->first; small; small = small->next) {
            if (small->op != IR_PTR_ADD || small->op_count != 1u || small->type != IR_PTR16 ||
                (small->u.ptr_add.flags & IR_MEM_CURSOR_FIELD) ||
                small->u.ptr_add.imm_offset <= 0 || small->result == IR_VAL_NONE) {
                continue;
            }

            for (IrInst *big = b->first, *next; big; big = next) {
                IrInst *scan;
                int used_between = 0;

                next = big->next;

                if (big == small || big->op != IR_PTR_ADD || big->op_count != 1u || big->type != IR_PTR16 ||
                    big->ops[0] != small->ops[0] || big->u.ptr_add.flags != small->u.ptr_add.flags ||
                    big->u.ptr_add.imm_offset <= small->u.ptr_add.imm_offset ||
                    addresses_memory(f, big->result)) {
                    continue;
                }

                if (!pointer_dies_at_step(b, small, big, small->ops[0])) {
                    continue;
                }

                // A step made earlier moves down to the smaller one, if nothing reads it on the way
                for (scan = big->next; scan && scan != small; scan = scan->next) {
                    used_between |= inst_reads_value(scan, big->result);
                }

                if (scan == small && used_between) {
                    continue;
                }

                if (scan == small) {
                    ir_block_remove(b, big);

                    if (small->next) {
                        ir_block_insert_before(b, small->next, big);
                    } else {
                        ir_block_append(b, big);
                    }
                }

                big->ops[0] = small->result;
                big->u.ptr_add.imm_offset -= small->u.ptr_add.imm_offset;
            }
        }
    }
}

static uint32_t count_zir_insts(const IrFunc *f)
{
    uint32_t total = 0;
    uint32_t i;

    for (i = 0; i < f->block_count; ++i) {
        total += f->blocks[i]->inst_count;
    }

    return total;
}

// Every directed cycle contains an edge to a block with id <= source id
static int ir_may_have_loops(const IrFunc *ir)
{
    for (uint32_t bi = 0; bi < ir->block_count; ++bi) {
        const IrInst *last = ir->blocks[bi]->last;

        if (!last) {
            continue;
        }

        if (last->op == IR_BR) {
            if (last->u.br.target <= bi) {
                return 1;
            }
        } else if (last->op == IR_COND_BR) {
            if (last->u.cond_br.true_target <= bi || last->u.cond_br.false_target <= bi) {
                return 1;
            }
        } else if (last->op == IR_SWITCH) {
            if (last->u.sw.default_target <= bi) {
                return 1;
            }

            for (uint32_t c = 0; c < last->u.sw.case_count; ++c) {
                if (last->u.sw.cases[c].target <= bi) {
                    return 1;
                }
            }
        }
    }

    return 0;
}

static uint32_t count_mir_insts(const MirFunc *mf)
{
    uint32_t total = 0;
    uint32_t i;

    for (i = 0; i < mf->block_count; ++i) {
        total += mf->blocks[i]->inst_count;
    }

    return total;
}

static void resolve_callback_targets(IrFunc *ir, const IrEmitCallbacks *cb)
{
    uint32_t bi;
    int changed = 0;

    for (bi = 0; bi < ir->block_count; ++bi) {
        IrInst *call;

        for (call = ir->blocks[bi]->first; call; call = call->next) {
            const IrInst *address;
            Symbol *target;

            if (call->op != IR_CALL || !call->u.call.callee_val || !cb || !cb->callback_signature_matches) {
                continue;
            }

            address = ir->values[call->u.call.callee_val].def_inst;

            if (!address || address->op != IR_SYM_ADDR || !address->u.sym.is_func_adapter ||
                address->u.sym.offset != 0) {
                continue;
            }

            target = address->u.sym.sym;

            if (cb->callback_signature_matches(call->u.call.source_call, target)) {
                call->u.call.callee = target;
                call->u.call.callee_name = target->asm_name;
                call->u.call.callee_val = IR_VAL_NONE;
                call->u.call.source_call = NULL;
                changed = 1;
            }
        }
    }

    if (changed) {
        ir_dce(ir);
    }
}

static uint64_t driver_type_mask(IrType t)
{
    uint32_t bytes = ir_type_bytes(t);

    if (t == IR_I1) {
        return 1ULL;
    }

    if (bytes >= 8u) {
        return ~0ULL;
    }

    return (1ULL << (bytes * 8u)) - 1ULL;
}

enum { FOLD_NEG_MAX_ARGS = 16u, FOLD_NEG_BUCKETS = 1024u, FOLD_NEG_MASK = FOLD_NEG_BUCKETS - 1u };

typedef struct {
    uint8_t kind;
    uint8_t type;
    uint8_t as;
    uint8_t flags;
    uint64_t val;
    const Symbol *sym;
} FoldArgSig;

typedef struct {
    const Parser *parser;
    const Function *callee;
    uint32_t argc;
    uint8_t void_result;
    uint8_t depth;
    uint32_t hash;
    FoldArgSig args[FOLD_NEG_MAX_ARGS];
} FoldNegEntry;

static FoldNegEntry fold_neg_cache[FOLD_NEG_BUCKETS];
static int fold_const_depth;

void ir_driver_reset_caches(void)
{
    memset(fold_neg_cache, 0, sizeof fold_neg_cache);
    fold_const_depth = 0;
}

static int build_fold_neg_key(const Parser *p, const Function *cf, const IrFunc *ir,
                              const IrInst *call, int depth, FoldNegEntry *out)
{
    uint32_t argc = call->u.call.args.count;
    uint32_t h = 2166136261u;

    if (argc > FOLD_NEG_MAX_ARGS) {
        return 0;
    }

    memset(out, 0, sizeof *out);
    out->parser = p;
    out->callee = cf;
    out->argc = argc;
    out->void_result = (uint8_t)(call->result == IR_VAL_NONE);
    out->depth = (uint8_t)depth;
    h = (h ^ (uint32_t)(uintptr_t)cf) * 16777619u;
    h = (h ^ argc) * 16777619u;
    h = (h ^ out->void_result) * 16777619u;
    h = (h ^ out->depth) * 16777619u;

    for (uint32_t i = 0; i < argc; ++i) {
        IrValId arg = call->u.call.args.items[i];
        const IrValue *av = &ir->values[arg];
        const IrInst *def = av->def_inst;
        uint64_t bits = 0;
        FoldArgSig *sig = &out->args[i];

        sig->type = (uint8_t)av->type;
        sig->as = (uint8_t)av->addr_space;

        if (def && def->op == IR_SYM_ADDR) {
            sig->kind = 2u;
            sig->sym = def->u.sym.sym;
            sig->val = ((uint64_t)(uint32_t)def->u.sym.offset) |
                       ((uint64_t)(uint32_t)def->u.sym.fixed_bank << 32);
            sig->flags = (uint8_t)((def->u.sym.is_func_adapter ? 1u : 0u) |
                                   (def->u.sym.is_wide_adapter ? 2u : 0u));
        } else if (def && def->op == IR_CONST) {
            sig->kind = 1u;
            sig->val = def->u.imm.u64;
        } else if (def && def->op == IR_INT_TO_PTR && ir_const_integer(ir, def->ops[0], &bits)) {
            sig->kind = 1u;
            sig->val = bits;
        } else if (ir_const_integer(ir, arg, &bits)) {
            sig->kind = 1u;
            sig->val = bits;
        } else {
            sig->kind = 0u;
        }

        h = (h ^ sig->kind) * 16777619u;
        h = (h ^ sig->type) * 16777619u;
        h = (h ^ sig->as) * 16777619u;
        h = (h ^ sig->flags) * 16777619u;
        h = (h ^ (uint32_t)sig->val) * 16777619u;
        h = (h ^ (uint32_t)(sig->val >> 32)) * 16777619u;
        h = (h ^ (uint32_t)(uintptr_t)sig->sym) * 16777619u;
    }

    out->hash = h ? h : 1u;
    return 1;
}

static int fold_neg_lookup(const FoldNegEntry *key)
{
    uint32_t slot = key->hash & FOLD_NEG_MASK;
    const FoldNegEntry *e = &fold_neg_cache[slot];

    if (e->hash != key->hash || e->parser != key->parser || e->callee != key->callee ||
        e->argc != key->argc || e->void_result != key->void_result || e->depth != key->depth) {
        return 0;
    }

    return memcmp(e->args, key->args, key->argc * sizeof key->args[0]) == 0;
}

static void fold_neg_record(const FoldNegEntry *key)
{
    fold_neg_cache[key->hash & FOLD_NEG_MASK] = *key;
}

static int fold_const_arg_calls(IrFunc *ir, Parser *p, int entry_stores)
{
    int folded_any = 0;
    int uses_computed = 0;

    if (!p || p->runtime_objects || p->no_known_values || p->no_body_optimizations ||
        p->no_inline || fold_const_depth >= 2) {
        return 0;
    }

    for (uint32_t bi = 0; bi < ir->block_count; ++bi) {
        IrBlock *b = ir->blocks[bi];
        IrInst *inst = b->first;

        while (inst) {
            IrInst *next = inst->next;
            Function *cf = NULL;
            const IrInst *entry_store = NULL;
            uint32_t argc;

            if (inst->op != IR_CALL || !inst->u.call.callee ||
                inst->u.call.callee_val != IR_VAL_NONE || inst->u.call.sret_ptr != IR_VAL_NONE) {
                inst = next;
                continue;
            }

            if (inst->result != IR_VAL_NONE && !ir_type_is_int(inst->type)) {
                inst = next;
                continue;
            }

            for (Function *fn = p->functions; fn; fn = fn->next) {
                if (fn->symbol == inst->u.call.callee) {
                    cf = fn;
                    break;
                }
            }

            if (!cf || (cf == ir->ast_func && fold_const_depth > 0) || !cf->symbol->defined ||
                cf->symbol->interrupt || cf->symbol->variadic || cf->symbol->noinline ||
                cf->symbol->noclone || strcmp(cf->symbol->name, "main") == 0) {
                inst = next;
                continue;
            }

            argc = inst->u.call.args.count;

            if ((int)argc != cf->symbol->param_count) {
                inst = next;
                continue;
            }

            if (!entry_stores && cf->ipa_discardable) {
                if (inst->result != IR_VAL_NONE && !uses_computed) {
                    ir_func_recompute_uses(ir);
                    uses_computed = 1;
                }

                if (inst->result == IR_VAL_NONE || !ir->values[inst->result].use_count) {
                    // The call's operands were evaluated in the caller, so their effects stay in place
                    ir_block_remove(b, inst);
                    folded_any = 1;
                    inst = next;
                    continue;
                }
            }

            if (entry_stores) {
                if (!bi && !argc && cf->symbol->internal) {
                    entry_store = ir_find_call_entry_store(ir, inst);
                }

                if (!entry_store) {
                    inst = next;
                    continue;
                }
            }

            if ((argc || cf == ir->ast_func) && !ir_count_literal_call_arguments(ir, inst)) {
                inst = next;
                continue;
            }

            {
                char reason[128];
                IrFunc *cir;
                int ok_sub = 1;
                int folded_this = 0;
                FoldNegEntry neg_key;
                int has_neg_key = !entry_stores && build_fold_neg_key(p, cf, ir, inst, fold_const_depth, &neg_key);

                if (has_neg_key && fold_neg_lookup(&neg_key)) {
                    inst = next;
                    continue;
                }

                ++fold_const_depth;
                cir = ir_lower_function(p, cf, reason, sizeof reason);

                if (cir) {
                    ir_bind_literal_call_arguments(cir, ir, inst);

                    if (ok_sub) {
                        ir_legalize(cir, p);
                        ir_mem2reg(cir);
                        if (entry_store && !ir_forward_call_entry_store(p, ir, entry_store, cir, IR_ENTRY_FOLD_CALL)) {
                            ir_func_destroy(cir);
                            --fold_const_depth;
                            inst = next;
                            continue;
                        }

                        ir_known_optimize(cir, p);
                        ir_cfg_simplify(cir);
                        ir_gvn_optimize(cir, p);
                        ir_loops_optimize(cir, p);

                        {
                            uint32_t prev_n;
                            int unrolled;

                            do {
                                prev_n = count_zir_insts(cir);
                                ir_known_optimize(cir, p);
                                ir_gvn_optimize(cir, p);
                                ir_cfg_simplify(cir);
                                unrolled = !p->no_loop_unroll && ir_unroll_short_loops(cir);
                                if (fold_const_arg_calls(cir, p, 0)) {
                                    unrolled = 1;
                                }
                            } while (unrolled || count_zir_insts(cir) < prev_n);
                        }

                        if (cir->block_count == 1u && cir->blocks[0]->last &&
                            cir->blocks[0]->last->op == IR_RET) {
                            int all_pure = 1;
                            uint32_t store_count = 0;
                            const IrInst *rmw_load = NULL;
                            const IrInst *rmw_bin = NULL;
                            const IrInst *rmw_store = NULL;

                            for (const IrInst *ci = cir->blocks[0]->first;
                                 ci != cir->blocks[0]->last; ci = ci->next) {
                                if (ci->op == IR_LOAD && !rmw_load && store_count == 0u &&
                                    !(ci->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                                    ir_type_is_int(ci->type) && ir_type_bytes(ci->type) <= 2u) {
                                    const IrValue *pv = &cir->values[ci->ops[0]];

                                    if (!pv->is_param && pv->def_inst &&
                                        pv->def_inst->op == IR_SYM_ADDR) {
                                        rmw_load = ci;
                                        continue;
                                    }
                                }

                                if ((ci->op == IR_ADD || ci->op == IR_SUB) && rmw_load && !rmw_bin &&
                                    ci->ops[0] == rmw_load->result) {
                                    const IrValue *cv = &cir->values[ci->ops[1]];

                                    if (!cv->is_param && cv->def_inst &&
                                        cv->def_inst->op == IR_CONST) {
                                        rmw_bin = ci;
                                        continue;
                                    }
                                }

                                if (ci->op == IR_STORE &&
                                    !(ci->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                                    store_count < 4u) {
                                    const IrValue *pv = &cir->values[ci->ops[0]];
                                    const IrValue *vv = &cir->values[ci->ops[1]];

                                    if (rmw_bin && !rmw_store && ci->ops[1] == rmw_bin->result &&
                                        !pv->is_param && pv->def_inst &&
                                        pv->def_inst->op == IR_SYM_ADDR &&
                                        pv->def_inst->u.sym.sym ==
                                            cir->values[rmw_load->ops[0]].def_inst->u.sym.sym &&
                                        pv->def_inst->u.sym.offset ==
                                            cir->values[rmw_load->ops[0]].def_inst->u.sym.offset &&
                                        ci->u.mem.access_bytes == rmw_load->u.mem.access_bytes) {
                                        rmw_store = ci;
                                        ++store_count;
                                        continue;
                                    }

                                    if (!rmw_load && !pv->is_param && pv->def_inst &&
                                        pv->def_inst->op == IR_SYM_ADDR &&
                                        !vv->is_param && vv->def_inst &&
                                        vv->def_inst->op == IR_CONST && ir_type_is_int(vv->type)) {
                                        ++store_count;
                                        continue;
                                    }
                                }

                                if (ci->op != IR_CONST && ci->op != IR_SYM_ADDR &&
                                    ci->op != IR_NOP && ci->op != IR_INLINE_MARK &&
                                    ci->op != IR_PARAM && ci->op != IR_ZEXT &&
                                    ci->op != IR_SEXT && ci->op != IR_TRUNC &&
                                    ci->op != IR_PTR_TO_INT && ci->op != IR_INT_TO_PTR &&
                                    ci->op != IR_NEAR_TO_FAR && ci->op != IR_FAR_TO_NEAR) {
                                    all_pure = 0;
                                    break;
                                }
                            }

                            if (rmw_load && !rmw_store) {
                                all_pure = 0;
                            }

                            if (all_pure) {
                                const IrInst *ret_i = cir->blocks[0]->last;
                                int can_replace = 0;
                                uint64_t ret_u64 = 0;

                                if (inst->result == IR_VAL_NONE) {
                                    can_replace = 1;
                                } else if (ret_i->op_count == 1u) {
                                    can_replace = ir_const_integer(cir, ret_i->ops[0], &ret_u64);
                                    ret_u64 &= driver_type_mask(inst->type);
                                }

                                if (can_replace) {
                                    if (rmw_store) {
                                        const IrInst *pdef = cir->values[rmw_load->ops[0]].def_inst;
                                        const IrInst *cdef = cir->values[rmw_bin->ops[1]].def_inst;
                                        IrInst *ns = ir_inst_create(ir, IR_SYM_ADDR,
                                                                    pdef->type, pdef->addr_space);
                                        IrInst *nld = ir_inst_create(ir, IR_LOAD,
                                                                     rmw_load->type, AS_NONE);
                                        IrInst *nc = ir_inst_create(ir, IR_CONST,
                                                                    cdef->type, AS_NONE);
                                        IrInst *nbin = ir_inst_create(ir, rmw_bin->op,
                                                                      rmw_bin->type, AS_NONE);
                                        IrInst *nst = ir_inst_create(ir, IR_STORE, IR_VOID,
                                                                     rmw_store->addr_space);

                                        ns->u.sym = pdef->u.sym;
                                        ns->u.sym.name = pdef->u.sym.name
                                                             ? ir_pool_strdup(&ir->pool, pdef->u.sym.name)
                                                             : NULL;
                                        ir_block_insert_before(b, inst, ns);
                                        ir->values[ns->result].def_block = bi;

                                        nld->op_count = 1u;
                                        nld->ops[0] = ns->result;
                                        nld->u.mem = rmw_load->u.mem;
                                        ir_block_insert_before(b, inst, nld);
                                        ir->values[nld->result].def_block = bi;

                                        nc->u.imm.u64 = cdef->u.imm.u64;
                                        ir_block_insert_before(b, inst, nc);
                                        ir->values[nc->result].def_block = bi;

                                        nbin->op_count = 2u;
                                        nbin->ops[0] = nld->result;
                                        nbin->ops[1] = nc->result;
                                        ir_block_insert_before(b, inst, nbin);
                                        ir->values[nbin->result].def_block = bi;

                                        nst->op_count = 2u;
                                        nst->ops[0] = ns->result;
                                        nst->ops[1] = nbin->result;
                                        nst->u.mem = rmw_store->u.mem;
                                        ir_block_insert_before(b, inst, nst);
                                    } else {
                                        for (const IrInst *ci = cir->blocks[0]->first;
                                             ci != cir->blocks[0]->last; ci = ci->next) {
                                            if (ci->op == IR_STORE) {
                                                const IrInst *pdef = cir->values[ci->ops[0]].def_inst;
                                                const IrInst *vdef = cir->values[ci->ops[1]].def_inst;
                                                IrInst *ns = ir_inst_create(ir, IR_SYM_ADDR,
                                                                            pdef->type, pdef->addr_space);
                                                IrInst *nv = ir_inst_create(ir, IR_CONST,
                                                                            vdef->type, AS_NONE);
                                                IrInst *nst = ir_inst_create(ir, IR_STORE, IR_VOID,
                                                                             ci->addr_space);

                                                ns->u.sym = pdef->u.sym;
                                                ns->u.sym.name = pdef->u.sym.name
                                                                     ? ir_pool_strdup(&ir->pool, pdef->u.sym.name)
                                                                     : NULL;
                                                ir_block_insert_before(b, inst, ns);
                                                ir->values[ns->result].def_block = bi;

                                                nv->u.imm.u64 = vdef->u.imm.u64;
                                                ir_block_insert_before(b, inst, nv);
                                                ir->values[nv->result].def_block = bi;

                                                nst->op_count = 2u;
                                                nst->ops[0] = ns->result;
                                                nst->ops[1] = nv->result;
                                                nst->u.mem = ci->u.mem;
                                                ir_block_insert_before(b, inst, nst);
                                            }
                                        }
                                    }

                                    if (inst->result != IR_VAL_NONE) {
                                        IrInst *ci = ir_inst_create(ir, IR_CONST, inst->type, AS_NONE);

                                        ci->u.imm.u64 = ret_u64;
                                        ir_block_insert_before(b, inst, ci);
                                        ir->values[ci->result].def_block = bi;
                                        ir_func_replace_all_uses(ir, inst->result, ci->result);
                                    }

                                    ir_block_remove(b, inst);
                                    folded_any = 1;
                                    folded_this = 1;
                                }
                            }
                        }
                    }

                    ir_func_destroy(cir);
                }

                --fold_const_depth;

                if (has_neg_key && !folded_this && fold_const_depth == 0) {
                    fold_neg_record(&neg_key);
                }
            }

            inst = next;
        }
    }

    if (folded_any) {
        ir_dce(ir);
    }

    return folded_any;
}

static int is_self_tail_call(const IrFunc *f, const IrBlock *block, const IrValId *params,
                             uint32_t count)
{
    const IrInst *ret = block->last;
    const IrInst *call = ret ? ret->prev : NULL;

    if (!ret || ret->op != IR_RET || !call || call->op != IR_CALL ||
        call->u.call.callee != f->symbol || call->u.call.callee_val != IR_VAL_NONE ||
        call->u.call.args.count != count || call->u.call.has_sret ||
        (ret->op_count ? ret->ops[0] != call->result : call->result != IR_VAL_NONE)) {
        return 0;
    }

    for (uint32_t i = 0; i < count; ++i) {
        const IrValue *arg = &f->values[call->u.call.args.items[i]];
        const IrValue *param = &f->values[params[i]];

        if (arg->type != param->type || arg->addr_space != param->addr_space) {
            return 0;
        }
    }

    return 1;
}

// A tail call with no live frame address can pass new parameters to a loop header
static void loop_self_tail_calls(IrFunc *f)
{
    IrBlock *entry = f->blocks[0];
    IrBlock *head;
    IrValId params[2] = {IR_VAL_NONE, IR_VAL_NONE};
    uint32_t count;
    int found = 0;

    if (f->is_interrupt || f->is_variadic || f->has_sret || f->uses_varargs || !f->symbol ||
        f->symbol->old_style || f->symbol->param_count < 0 || f->symbol->param_count > 2 ||
        !strcmp(f->symbol->name, "main") || entry->pred_count || entry->param_count) {
        return;
    }

    count = (uint32_t)f->symbol->param_count;

    for (const IrInst *inst = entry->first; inst && inst->op == IR_PARAM; inst = inst->next) {
        if (inst->u.param.index >= count || ir_type_bytes(inst->type) != 2u) {
            return;
        }

        params[inst->u.param.index] = inst->result;
    }

    for (uint32_t i = 0; i < count; ++i) {
        if (params[i] == IR_VAL_NONE) {
            return;
        }
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *block = f->blocks[i];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_SLOT_ADDR || inst->op == IR_INLINE_ASM || inst->op == IR_VA_START) {
                return;
            }
        }

        found |= is_self_tail_call(f, block, params, count);
    }

    if (!found) {
        return;
    }

    head = ir_func_add_block(f, "tail_loop");

    for (IrInst *inst = entry->first; inst;) {
        IrInst *next = inst->next;

        if (inst->op != IR_PARAM) {
            ir_block_remove(entry, inst);
            ir_block_append(head, inst);

            if (inst->result) {
                f->values[inst->result].def_block = head->id;
            }
        }

        inst = next;
    }

    for (uint32_t i = 0; i < count; ++i) {
        IrType type = f->values[params[i]].type;
        IrAddrSpace space = f->values[params[i]].addr_space;
        IrValId loop_param = ir_block_add_param(f, head, type, space);

        ir_func_replace_all_uses(f, params[i], loop_param);
    }

    ir_build_br(f, entry, head->id, params, count);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];

        if (is_self_tail_call(f, block, params, count)) {
            IrInst *ret = block->last;
            IrInst *call = ret->prev;
            IrValList args = call->u.call.args;

            ir_block_remove(block, ret);
            ir_block_remove(block, call);
            ir_build_br(f, block, head->id, args.items, args.count);
        }
    }
}

void ir_compile_function(Parser *p, Function *f, int frame_address_visible,
                         const IrEmitCallbacks *cb, void *ctx)
{
    char reason[256];
    IrFunc *ir;
    MirFunc *mf;
    uint32_t zir_before = 0;
    uint32_t zir_after = 0;

    reason[0] = 0;
    ir = ir_lower_inlined_function(p, f, reason, sizeof reason);

    if (!ir) {
        fprintf(stderr, "zicc --ir: cannot lower function '%s': %s\n",
                f->symbol->asm_name, reason[0] ? reason : "unsupported construct");
        exit(EXIT_FAILURE);
    }

    ir_apply_private_arguments(ir, 1);
    zir_before = count_zir_insts(ir);

    if (p->ir_verify && !ir_func_verify(ir, stderr)) {
        fprintf(stderr, "zicc --ir: ZIR verification failed after lowering %s\n",
                f->symbol->asm_name);
        ir_func_print(ir, stderr);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    ir_legalize(ir, p);

    if (p->ir_verify && !ir_func_verify(ir, stderr)) {
        fprintf(stderr, "zicc --ir: ZIR verification failed after legalize %s\n",
                f->symbol->asm_name);
        ir_func_print(ir, stderr);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    ir_mem2reg(ir);
    // Lower any switch whose target gained block params during mem2reg
    ir_legalize_switches(ir);

    if (ir->inlined_calls && !p->no_body_optimizations && ir_recover_scalar_slots(ir)) {
        ir_mem2reg(ir);
        ir_legalize_switches(ir);
    }

    if (p->ir_verify && !ir_func_verify(ir, stderr)) {
        fprintf(stderr, "zicc --ir: ZIR verification failed after mem2reg %s\n",
                f->symbol->asm_name);
        ir_func_print(ir, stderr);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    // Phase 3 ZIR optimization pipeline: known -> cfg -> gvn/load-cse -> loops -> cleanup
    if (p->opt_level > 0) {
        fold_const_arg_calls(ir, p, 1);
    }

    if (p->opt_level > 0 || !p->no_known_values) {
        ir_known_optimize(ir, p);
    }

    if (p->ir_verify && !ir_func_verify(ir, stderr)) {
        fprintf(stderr, "zicc --ir: ZIR verification failed after known %s\n",
                f->symbol->asm_name);
        ir_func_print(ir, stderr);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    {
        uint32_t blocks_before_cfg = ir->block_count;
        uint32_t before_gvn;
        int gvn_changed = 0;
        int ran_loops = 0;
        int run_zir_opt = p->opt_level > 0 || !p->no_known_values || !p->no_value_reuse ||
                          !p->no_body_optimizations || !p->no_strength_reduction ||
                          p->loop_unroll_mode != OPT_LOOP_UNROLL_OFF ||
                          p->lut_synthesis_mode != OPT_LUT_OFF;

        ir_cfg_simplify(ir);

        if (p->ir_verify && !ir_func_verify(ir, stderr)) {
            fprintf(stderr, "zicc --ir: ZIR verification failed after cfg_simplify %s\n",
                    f->symbol->asm_name);
            ir_func_print(ir, stderr);
            ir_func_destroy(ir);
            exit(EXIT_FAILURE);
        }

        before_gvn = count_zir_insts(ir);

        if (p->opt_level > 0 || !p->no_value_reuse) {
            gvn_changed = ir_gvn_optimize(ir, p);
        }

        if (p->ir_verify && !ir_func_verify(ir, stderr)) {
            fprintf(stderr, "zicc --ir: ZIR verification failed after gvn %s\n",
                    f->symbol->asm_name);
            ir_func_print(ir, stderr);
            ir_func_destroy(ir);
            exit(EXIT_FAILURE);
        }

        if (!p->no_body_optimizations) {
            loop_self_tail_calls(ir);
        }

        if (run_zir_opt && ir_may_have_loops(ir)) {
            ran_loops = 1;
            ir_loops_optimize(ir, p);
        }

        if (p->ir_verify && !ir_func_verify(ir, stderr)) {
            fprintf(stderr, "zicc --ir: ZIR verification failed after loops %s\n",
                    f->symbol->asm_name);
            ir_func_print(ir, stderr);
            ir_func_destroy(ir);
            exit(EXIT_FAILURE);
        }

        // Removing a branch can expose stores and loads in the same straight-line block
        if (run_zir_opt) {
            uint32_t previous_insts;
            int unrolled;
            int skip_initial_straightline = !ran_loops && blocks_before_cfg == 1u &&
                                            ir->block_count == 1u && !gvn_changed &&
                                            count_zir_insts(ir) == before_gvn;

            do {
                int has_loops;

                previous_insts = count_zir_insts(ir);

                if (!skip_initial_straightline) {
                    if (p->opt_level > 0 || !p->no_known_values) {
                        ir_known_optimize(ir, p);
                    }

                    // Values both sides of a branch build are built once above it
                    if (!p->no_body_optimizations && ir->block_count > 1u) {
                        ir_hoist_shared_values(ir);
                    }

                    if (p->opt_level > 0 || !p->no_value_reuse) {
                        ir_gvn_optimize(ir, p);
                    }

                    ir_cfg_simplify(ir);
                }

                skip_initial_straightline = 0;
                has_loops = ir_may_have_loops(ir);

                if (has_loops && !p->no_body_optimizations) {
                    ir_fold_exact_binary32_loops(ir, p);
                }

                unrolled = has_loops && p->loop_unroll_mode >= OPT_LOOP_UNROLL_FULL &&
                           !p->no_loop_unroll && !p->no_body_optimizations &&
                           ir_unroll_short_loops(ir);

                if (has_loops && !p->no_strength_reduction && !p->no_body_optimizations &&
                    ir_collapse_counted_recurrences(ir, p)) {
                    unrolled = 1;
                }

                if (has_loops && !p->no_loop_index_retention && !p->no_body_optimizations &&
                    ir_compress_wide_counters(ir)) {
                    unrolled = 1;
                }

                if (p->opt_level > 0 && fold_const_arg_calls(ir, p, 0)) {
                    unrolled = 1;
                }

                // Preserve memory recurrences until the loop passes can collapse them
                if (!unrolled && count_zir_insts(ir) >= previous_insts &&
                    p->loop_unroll_mode >= OPT_LOOP_UNROLL_FULL && !p->no_loop_unroll &&
                    !p->no_body_optimizations && !p->no_value_reuse &&
                    ir_forward_tested_loads(ir)) {
                    unrolled = 1;
                }
            } while (unrolled || count_zir_insts(ir) < previous_insts);
        }
    }

    if (p->lut_synthesis_mode >= OPT_LUT_ALL && !p->no_strength_reduction && !p->no_body_optimizations) {
        while (ir_fold_crc_shift_chains(ir)) {
        }
    }

    if (p->lut_synthesis_mode >= OPT_LUT_SMALL && !p->no_strength_reduction &&
        !p->no_body_optimizations && !p->no_indexed_operands) {
        while (ir_fold_periodic_stores(ir)) {
        }

        while (ir_fold_rom_table_selects(ir, p)) {
        }
    }

    // Neighbour reads of two arrays at one moved position share a single index sum
    if (!p->no_body_optimizations && !p->no_indexed_operands && ir_share_neighbour_indexes(ir)) {
        ir_gvn_optimize(ir, p);
    }

    if (p->opt_level > 0 || !p->no_body_optimizations) {
        ir_early_exit_optimize(ir, p);
    }

    {
        int has_loops = ir_may_have_loops(ir);

        if (has_loops && !p->no_body_optimizations && !p->no_strength_reduction &&
            !p->no_indexed_operands && ir_test_scaled_countdowns(ir)) {
            ir_cfg_simplify(ir);
            has_loops = ir_may_have_loops(ir);
        }

        if (has_loops && !p->no_body_optimizations && !p->no_known_values && !ir->is_interrupt &&
            ir_version_word_divide_loops(ir)) {
            ir_known_optimize(ir, p);
            ir_cfg_simplify(ir);
            has_loops = ir_may_have_loops(ir);
        }

        if (has_loops && !p->no_body_optimizations && !p->no_known_values &&
            !p->no_strength_reduction && ir_split_zero_quotient_prefix(ir)) {
            ir_known_optimize(ir, p);
            ir_gvn_optimize(ir, p);
            ir_cfg_simplify(ir);
            has_loops = ir_may_have_loops(ir);
        }

        if (!p->no_body_optimizations && !p->no_strength_reduction && !p->no_indexed_operands) {
            ir_order_near_word_reads(ir);

            if (!ir->is_interrupt) {
                ir_share_copy_offsets(ir, p);
            }

            if (has_loops && !p->no_known_values) {
                ir_version_bounded_word_rings(ir);
            }

            if (has_loops) {
                while (ir_version_near_byte_guards(ir)) {
                }
            }

            if (has_loops && !p->no_known_values) {
                ir_version_near_index_regions(ir, p);
                ir_version_parallel_near_loops(ir, p);
            }

            if (has_loops) {
                ir_delay_join_cursor_steps(ir);
            }
        }

        if (has_loops && !p->no_body_optimizations && !p->no_strength_reduction &&
            !p->no_copy_selection && !ir->is_interrupt) {
            ir_compact_memory_loops(ir, p);
        }
    }

    // Step p + 4 from p + 2 when a block builds both, so p can die at the first step
    if (!p->no_body_optimizations) {
        rebase_pointer_steps(ir);
    }

    // Sink pure pointer post-increments right after the last in-block use of the old pointer
    for (uint32_t bi = 0; bi < ir->block_count; ++bi) {
        IrBlock *b = ir->blocks[bi];
        IrInst *inst;

        if (!b->last || (b->last->op != IR_BR && b->last->op != IR_COND_BR)) {
            continue;
        }

        for (inst = b->last->prev; inst;) {
            IrInst *prev = inst->prev;

            if (inst->op == IR_PTR_ADD && inst->op_count == 1u &&
                inst->u.ptr_add.imm_offset != 0 && inst->result != IR_VAL_NONE) {
                IrValId base = inst->ops[0];
                IrValId res = inst->result;
                IrValId loaded = IR_VAL_NONE;
                IrInst *last_base_use = NULL;
                int res_used_before = 0;
                IrInst *scan;

                if (b->loop_depth && prev && prev->op == IR_LOAD && prev->ops[0] == base &&
                    prev->u.mem.access_bytes == 2u &&
                    !(prev->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    loaded = prev->result;
                }

                for (scan = inst->next; scan && scan != b->last; scan = scan->next) {
                    int uses_base = 0;
                    int uses_res = 0;

                    for (uint32_t k = 0; k < scan->op_count; ++k) {
                        if (scan->ops[k] == base) {
                            uses_base = 1;
                        }

                        if (scan->ops[k] == res) {
                            uses_res = 1;
                        }
                    }

                    if (scan->op == IR_CALL) {
                        for (uint32_t k = 0; k < scan->u.call.args.count; ++k) {
                            if (scan->u.call.args.items[k] == base) {
                                uses_base = 1;
                            }

                            if (scan->u.call.args.items[k] == res) {
                                uses_res = 1;
                            }
                        }

                        if (scan->u.call.callee_val == base || scan->u.call.sret_ptr == base) {
                            uses_base = 1;
                        }

                        if (scan->u.call.callee_val == res || scan->u.call.sret_ptr == res) {
                            uses_res = 1;
                        }
                    }

                    if (uses_res) {
                        res_used_before = 1;
                        break;
                    }

                    // The selector can fold the read into a word ALU instruction. Keep the
                    // old cursor live until that instruction actually uses the address
                    if (uses_base ||
                        (loaded != IR_VAL_NONE &&
                         (scan->op == IR_ADD || scan->op == IR_SUB || scan->op == IR_AND ||
                          scan->op == IR_OR || scan->op == IR_XOR) &&
                         ir_inst_uses_value(scan, loaded))) {
                        last_base_use = scan;
                    }
                }

                if (last_base_use && !res_used_before) {
                    if (inst->prev) {
                        inst->prev->next = inst->next;
                    } else {
                        b->first = inst->next;
                    }

                    if (inst->next) {
                        inst->next->prev = inst->prev;
                    }

                    inst->prev = last_base_use;
                    inst->next = last_base_use->next;

                    if (last_base_use->next) {
                        last_base_use->next->prev = inst;
                    } else {
                        b->last = inst;
                    }

                    last_base_use->next = inst;
                }
            }

            inst = prev;
        }
    }

    // Move single-use reads next to their only use so selection can fold them
    if (p->opt_level > 0 || !p->no_body_optimizations) {
        ir_sink_single_use_loads(ir);
    }

    // Paths that already proved a returned flag return 1, so the flag need not outlive the test
    if (!p->no_body_optimizations) {
        ir_return_known_flags(ir);
    }

    if (!p->no_strength_reduction && !p->no_register_loops && !p->no_body_optimizations && !ir->is_interrupt) {
        while (ir_select_adjacent_byte_pass(ir)) {
            ir_cfg_simplify(ir);
        }

        while (ir_select_byte_sum(ir)) {
            ir_cfg_simplify(ir);
        }
    }

    // Read a shared global again at each ALU use so each read folds into its operation
    if (!p->no_body_optimizations) {
        ir_split_global_reloads(ir);
        ir_split_shared_compares(ir);
    }

    resolve_callback_targets(ir, cb);

    if (p->opt_level > 0) {
        ir_apply_private_abi(ir, p);
    }

    if (p->ir_verify && !ir_func_verify(ir, stderr)) {
        fprintf(stderr, "zicc --ir: ZIR verification failed after final cleanup %s\n",
                f->symbol->asm_name);
        ir_func_print(ir, stderr);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    zir_after = count_zir_insts(ir);

    if (p->ir_dump & IR_DUMP_ZIR) {
        ir_func_print(ir, stderr);
    }

    mf = mir_isel(ir, p, cb, ctx);

    if (p->ir_verify && !mir_func_verify(mf, stderr)) {
        fprintf(stderr, "zicc --ir: MIR verification failed after isel %s\n",
                f->symbol->asm_name);
        mir_func_print(mf, stderr);
        mir_func_destroy(mf);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    mir_regalloc(mf, p, cb, ctx);
    mir_peephole_optimize(mf, p);
    mir_width_place(mf);
    mir_frame_lower(mf);
    mir_peephole_post(mf, p);

    frame_address_visible |= ir->exposes_inlined_frame;

    if (!frame_address_visible && p->opt_level > 0) {
        mir_fold_near_tail_calls(mf, p);
    }

    if (p->ir_verify && !mir_func_verify(mf, stderr)) {
        fprintf(stderr, "zicc --ir: MIR verification failed after frame lowering %s\n",
                f->symbol->asm_name);
        mir_func_print(mf, stderr);
        mir_func_destroy(mf);
        ir_func_destroy(ir);
        exit(EXIT_FAILURE);
    }

    if (p->ir_dump & IR_DUMP_MIR) {
        mir_func_print(mf, stderr);
    }

    if (p->ir_stats) {
        fprintf(stderr, "ir stats %s: zir %u->%u insts, mir %u insts, frame=%uB, dp=0x%04X\n",
                f->symbol->asm_name, zir_before, zir_after, count_mir_insts(mf),
                mf->frame_bytes, mf->dp_used_mask);
    }

    if (frame_address_visible && cb && cb->append_asm) {
        static const char marker[] = "; caller frame address visible\n";

        cb->append_asm(ctx, marker, sizeof marker - 1);
    }

    if (mf->is_long_return && p->opt_level > 0 && f->symbol->internal &&
        !f->symbol->address_taken && !f->symbol->adapter_used && !mf->is_interrupt &&
        !frame_address_visible && cb && cb->append_asm) {
        static const char marker[] = "; private direct entry\n";

        cb->append_asm(ctx, marker, sizeof marker - 1);
    }

    mir_emit_function(mf, p, cb, ctx);

    mir_func_destroy(mf);
    ir_func_destroy(ir);
}
