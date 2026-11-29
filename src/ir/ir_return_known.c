// Known returns: give the paths where a branch proved a flag their own return of 1
//
// In bool hit = f(); if (hit && x) { ... } return hit; every path through the true side of
// if (hit) returns 1. Sending those paths to a separate return 1 leaves hit live only on the
// path that skipped the test, so it can stay in the accumulator instead of a scratch word
#include "ir_backend.h"

// A value that is only ever 0 or 1
static int is_flag_value(const IrFunc *f, IrValId v)
{
    const IrValue *value = &f->values[v];

    if (value->type == IR_I1) {
        return 1;
    }

    return ir_type_is_int(value->type) && value->known.valid && value->known.umax == 1u;
}

// The block a branch on value reaches only when value is non-zero, or none
static IrBlockId true_side_of(const IrFunc *f, IrValId value)
{
    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *b = f->blocks[i];
        const IrInst *term = b->last;
        IrBlockId side;

        if (!b->reachable || !term || term->op != IR_COND_BR || term->ops[0] != value) {
            continue;
        }

        side = term->u.cond_br.true_target;

        if (side == term->u.cond_br.false_target || f->blocks[side]->pred_count != 1u) {
            continue;
        }

        return side;
    }

    return IR_BLOCK_NONE;
}

// Point every edge from pred to old_target at new_target instead
static int retarget_edges(IrBlock *pred, IrBlockId old_target, IrBlockId new_target)
{
    IrInst *term = pred->last;
    int changed = 0;

    if (!term) {
        return 0;
    }

    if (term->op == IR_BR && term->u.br.target == old_target) {
        term->u.br.target = new_target;
        changed = 1;
    } else if (term->op == IR_COND_BR) {
        if (term->u.cond_br.true_target == old_target) {
            term->u.cond_br.true_target = new_target;
            changed = 1;
        }

        if (term->u.cond_br.false_target == old_target) {
            term->u.cond_br.false_target = new_target;
            changed = 1;
        }
    }

    return changed;
}

int ir_return_known_flags(IrFunc *f)
{
    int changed = 0;
    uint32_t block_count;

    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    block_count = f->block_count;

    for (uint32_t i = 0; i < block_count; ++i) {
        IrBlock *ret_block = f->blocks[i];
        IrInst *ret = ret_block->first;
        IrBlock *known = NULL;
        IrValId flag;
        IrBlockId side;
        IrBlockId preds[8];
        uint32_t pred_count;

        // Only a join that does nothing but return the flag is worth splitting
        if (!ret_block->reachable || !ret || ret != ret_block->last || ret->op != IR_RET ||
            ret->op_count != 1u || ret_block->param_count != 0u || ret_block->pred_count < 2u ||
            ret_block->pred_count > 8u) {
            continue;
        }

        flag = ret->ops[0];

        if (f->values[flag].is_param || !is_flag_value(f, flag)) {
            continue;
        }

        side = true_side_of(f, flag);

        if (side == IR_BLOCK_NONE || side == ret_block->id) {
            continue;
        }

        // Copy the list first, since retargeting changes the predecessors
        pred_count = ret_block->pred_count;

        for (uint32_t k = 0; k < pred_count; ++k) {
            preds[k] = ret_block->preds[k];
        }

        for (uint32_t k = 0; k < pred_count; ++k) {
            IrBlock *pred = f->blocks[preds[k]];

            if (!ir_block_dominates(f, side, pred->id)) {
                continue;
            }

            if (!known) {
                IrInst *one;
                IrInst *known_ret;

                known = ir_func_add_block(f, "known_ret");
                one = ir_build_const(f, known, f->values[flag].type, 1u);
                known_ret = ir_build_ret(f, known, one->result);
                known_ret->u.ret = ret->u.ret;

                // Adding a block can move the block table
                ret_block = f->blocks[i];
                pred = f->blocks[preds[k]];
            }

            changed |= retarget_edges(pred, ret_block->id, known->id);
        }

        // Refresh predecessors and dominators for the next return block
        if (known) {
            ir_func_rebuild_cfg(f);
            ir_func_compute_doms(f);
        }
    }

    if (changed) {
        ir_func_recompute_uses(f);
    }

    return changed;
}
