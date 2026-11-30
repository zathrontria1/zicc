// Shared hoisting: build an indexed address once above a branch when every path below builds it
//
// if (id == a->clip) { ...clips[id]... } ... clips[id] builds the same far address on the
// branch and again at the join. When both sides of a branch already build the same indexed
// address from values that exist above the branch, one copy above the branch serves them
// all and no path gets longer, because every path through the branch computed it anyway
#include <stdlib.h>
#include <string.h>

#include "ir_backend.h"

#define HOIST_MAX_CANDIDATES 48u
#define HOIST_MAX_COPIES 8u
#define HOIST_CAST_DEPTH 2

// Only indexed address builds are worth moving: they cost several instructions, and the
// access that uses one reads through it in place. A plain shift or sum is cheap to redo,
// and keeping it alive across the branch costs more in registers and width changes
static int is_hoistable_op(IrOp op)
{
    return op == IR_PTR_ADD;
}

// Width changes are free to rebuild above the branch, so they are copied along with their user
static int is_cast_op(IrOp op)
{
    return op == IR_ZEXT || op == IR_SEXT || op == IR_TRUNC;
}

static const IrInst *cast_def(const IrFunc *f, IrValId v)
{
    const IrValue *value = &f->values[v];

    if (v == IR_VAL_NONE || value->is_param || !value->def_inst) {
        return NULL;
    }

    return is_cast_op(value->def_inst->op) ? value->def_inst : NULL;
}

// Same value, or the same width change of the same value
static int values_equivalent(const IrFunc *f, IrValId a, IrValId b, int depth)
{
    const IrInst *ca;
    const IrInst *cb;

    if (a == b) {
        return 1;
    }

    ca = cast_def(f, a);
    cb = cast_def(f, b);

    if (depth <= 0 || !ca || !cb || ca->op != cb->op || ca->type != cb->type ||
        ca->addr_space != cb->addr_space) {
        return 0;
    }

    return values_equivalent(f, ca->ops[0], cb->ops[0], depth - 1);
}

// The value exists at the end of block d, or is a width change of something that does
static int available_at(const IrFunc *f, IrBlockId d, IrValId v, int depth)
{
    const IrInst *cast;

    if (v == IR_VAL_NONE) {
        return 1;
    }

    if (f->values[v].def_block != IR_BLOCK_NONE &&
        ir_block_dominates(f, f->values[v].def_block, d)) {
        return 1;
    }

    cast = cast_def(f, v);

    if (depth <= 0 || !cast) {
        return 0;
    }

    return available_at(f, d, cast->ops[0], depth - 1);
}

static int same_expression(const IrFunc *f, const IrInst *a, const IrInst *b)
{
    if (a->op != b->op || a->type != b->type || a->addr_space != b->addr_space ||
        a->op_count != b->op_count) {
        return 0;
    }

    if (a->op == IR_PTR_ADD &&
        (a->u.ptr_add.imm_offset != b->u.ptr_add.imm_offset ||
         a->u.ptr_add.scale != b->u.ptr_add.scale || a->u.ptr_add.flags != b->u.ptr_add.flags)) {
        return 0;
    }

    for (uint32_t i = 0; i < a->op_count; ++i) {
        if (!values_equivalent(f, a->ops[i], b->ops[i], HOIST_CAST_DEPTH)) {
            return 0;
        }
    }

    return 1;
}

// Where new values go in the branch block: above the compare that feeds the branch, so
// instruction selection still sees the compare right next to its branch
static IrInst *insert_point(const IrFunc *f, const IrBlock *block)
{
    IrInst *branch = block->last;
    IrInst *test = branch->prev;

    // Only when the branch is the compare's one use, so nothing hoisted can need it
    if (test && test->result != IR_VAL_NONE && test->result == branch->ops[0] &&
        f->values[test->result].use_count == 1u) {
        return test;
    }

    return branch;
}

// Build the value in block d, copying width changes that only exist below the branch
static IrValId materialize(IrFunc *f, IrBlockId d, IrValId v)
{
    IrBlock *block = f->blocks[d];
    IrInst *cast;
    IrInst *copy;

    if (v == IR_VAL_NONE ||
        (f->values[v].def_block != IR_BLOCK_NONE &&
         ir_block_dominates(f, f->values[v].def_block, d))) {
        return v;
    }

    cast = f->values[v].def_inst;
    copy = ir_inst_create(f, cast->op, cast->type, cast->addr_space);
    copy->ops[0] = materialize(f, d, cast->ops[0]);
    copy->op_count = 1;
    ir_block_insert_before(block, insert_point(f, block), copy);
    f->values[copy->result].def_block = d;
    return copy->result;
}

static int block_computes(const IrFunc *f, const IrBlock *b, const IrInst *like)
{
    for (const IrInst *inst = b->first; inst; inst = inst->next) {
        if (inst->op == like->op && same_expression(f, inst, like)) {
            return 1;
        }
    }

    return 0;
}

// Every path from the start of block b computes the expression before leaving the function
static int anticipated(const IrFunc *f, IrBlockId b, const IrInst *like, uint8_t *state)
{
    const IrBlock *block = f->blocks[b];
    int result = 1;

    if (state[b] == 1u) {
        return 0;
    }

    if (state[b] >= 2u) {
        return state[b] == 2u;
    }

    state[b] = 1u;

    if (block_computes(f, block, like)) {
        state[b] = 2u;
        return 1;
    }

    if (block->succ_count == 0u) {
        result = 0;
    }

    for (uint32_t i = 0; i < block->succ_count && result; ++i) {
        if (!anticipated(f, block->succs[i], like, state)) {
            result = 0;
        }
    }

    state[b] = result ? 2u : 3u;
    return result;
}

// Try one branch block: returns 1 when it hoisted something
static int hoist_at(IrFunc *f, IrBlockId d, IrInst *const *all_hoist, uint32_t all_count)
{
    IrBlock *block = f->blocks[d];
    IrInst *cand[HOIST_MAX_CANDIDATES];
    uint32_t cand_count = 0;
    uint8_t *state = NULL;

    if (!block->last || block->last->op != IR_COND_BR) {
        return 0;
    }

    for (uint32_t idx = 0; idx < all_count && cand_count < HOIST_MAX_CANDIDATES; ++idx) {
        IrInst *inst = all_hoist[idx];
        IrBlockId bi = inst->block_id;
        int ok;

        if (bi == d || !f->blocks[bi]->reachable || !ir_block_dominates(f, d, bi)) {
            continue;
        }

        ok = inst->result != IR_VAL_NONE && f->values[inst->result].use_count > 0u;

        for (uint32_t k = 0; k < inst->op_count && ok; ++k) {
            ok = available_at(f, d, inst->ops[k], HOIST_CAST_DEPTH);
        }

        if (ok) {
            cand[cand_count++] = inst;
        }
    }

    if (cand_count < 2u) {
        return 0;
    }

    state = malloc(f->block_count);

    if (!state) {
        return 0;
    }

    for (uint32_t i = 0; i < cand_count; ++i) {
        IrInst *copies[HOIST_MAX_COPIES];
        uint32_t copy_count = 0;
        uint32_t distinct = 0;
        IrInst *hoisted;

        if (!cand[i]) {
            continue;
        }

        for (uint32_t j = i; j < cand_count && copy_count < HOIST_MAX_COPIES; ++j) {
            if (cand[j] && same_expression(f, cand[i], cand[j])) {
                int fresh = 1;

                for (uint32_t k = 0; k < copy_count; ++k) {
                    if (copies[k]->block_id == cand[j]->block_id) {
                        fresh = 0;
                    }
                }

                distinct += fresh;
                copies[copy_count++] = cand[j];
            }
        }

        if (distinct < 2u) {
            continue;
        }

        // Skip it when some path below the branch never builds the value
        memset(state, 0, f->block_count);

        if (!anticipated(f, block->last->u.cond_br.true_target, cand[i], state) ||
            !anticipated(f, block->last->u.cond_br.false_target, cand[i], state)) {
            continue;
        }

        hoisted = ir_inst_create(f, cand[i]->op, cand[i]->type, cand[i]->addr_space);
        hoisted->op_count = cand[i]->op_count;
        hoisted->u = cand[i]->u;

        for (uint32_t k = 0; k < cand[i]->op_count; ++k) {
            hoisted->ops[k] = materialize(f, d, cand[i]->ops[k]);
        }

        ir_block_insert_before(block, insert_point(f, block), hoisted);
        f->values[hoisted->result].def_block = d;

        for (uint32_t k = 0; k < copy_count; ++k) {
            ir_func_replace_all_uses(f, copies[k]->result, hoisted->result);
            ir_block_remove(f->blocks[copies[k]->block_id], copies[k]);

            for (uint32_t j = 0; j < cand_count; ++j) {
                if (cand[j] == copies[k]) {
                    cand[j] = NULL;
                }
            }
        }

        free(state);
        return 1;
    }

    free(state);
    return 0;
}

int ir_hoist_shared_values(IrFunc *f)
{
    int changed = 0;
    int again = 1;
    uint32_t cond_br_count = 0;
    uint32_t hoist_count = 0;
    uint32_t hoist_cap = 0;
    IrInst **all_hoist = NULL;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        if (b->last && b->last->op == IR_COND_BR) {
            ++cond_br_count;
        }

        for (IrInst *inst = b->first; inst; inst = inst->next) {
            if (is_hoistable_op(inst->op) && inst->result != IR_VAL_NONE &&
                (inst->op != IR_PTR_ADD || inst->op_count >= 2u)) {
                ++hoist_count;
            }
        }
    }

    if (cond_br_count == 0u || hoist_count < 2u) {
        return 0;
    }

    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    // Each hoist can expose a larger expression whose parts now match, so repeat
    while (again) {
        again = 0;
        hoist_count = 0;

        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];

            if (!b->reachable) {
                continue;
            }

            for (IrInst *inst = b->first; inst; inst = inst->next) {
                if (is_hoistable_op(inst->op) && inst->result != IR_VAL_NONE &&
                    f->values[inst->result].use_count > 0u &&
                    (inst->op != IR_PTR_ADD || inst->op_count >= 2u)) {
                    if (hoist_count == hoist_cap) {
                        uint32_t new_cap = hoist_cap ? hoist_cap * 2u : 32u;
                        IrInst **grown = realloc(all_hoist, new_cap * sizeof *grown);

                        if (!grown) {
                            free(all_hoist);
                            return changed;
                        }

                        all_hoist = grown;
                        hoist_cap = new_cap;
                    }

                    all_hoist[hoist_count++] = inst;
                }
            }
        }

        if (hoist_count < 2u) {
            break;
        }

        for (uint32_t i = 0; i < f->rpo_count; ++i) {
            if (hoist_at(f, f->rpo_order[i], all_hoist, hoist_count)) {
                ir_func_recompute_uses(f);
                again = 1;
                changed = 1;
                break;
            }
        }
    }

    free(all_hoist);

    if (changed) {
        ir_dce(f);
    }

    return changed;
}
