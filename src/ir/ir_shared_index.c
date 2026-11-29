// Shared neighbour indexes: read a named array at a moved position through the position itself
//
// Code like t = taken + cell; t[side]; return cell + side builds a pointer and adds side to
// it, then adds side to cell again for the result. Rewriting (taken + cell) + side as
// taken + (cell + side) leaves one sum that the read (as taken,x) and the result share
#include <stdlib.h>
#include <string.h>

#include "ir_backend.h"

#define SHARED_INDEX_MAX 64 // candidate reads looked at per function

typedef struct {
    IrInst *access; // ptr_add (base + index) + step
    IrValId base; // what the inner pointer adds the index to, read before any rewrite
    int32_t offset; // the inner pointer's constant offset
    IrValId index;
    IrValId step; // the stepped value, or what it negates
    int negated;
} SharedIndex;

// A 16-bit near pointer add of one plain index, which a moved position can be folded into
static int plain_index_add(const IrFunc *f, const IrInst *inst)
{
    IrValId index;

    if (!inst || inst->op != IR_PTR_ADD || inst->type != IR_PTR16 || inst->op_count != 2u ||
        inst->u.ptr_add.scale != 1u || (inst->u.ptr_add.flags & IR_MEM_NOWRAP)) {
        return 0;
    }

    if (inst->addr_space != AS_NEAR && inst->addr_space != AS_DP) {
        return 0;
    }

    index = inst->ops[1];
    return ir_type_bytes(f->values[index].type) == 2u;
}

// Whether a value is the index plus or minus the step, as a return of cell + side would be
static int matches_sum(const IrFunc *f, const IrInst *inst, const SharedIndex *key)
{
    const IrInst *other;

    if (!inst || inst->op != (key->negated ? IR_SUB : IR_ADD) || inst->op_count != 2u ||
        inst->ops[0] != key->index || ir_type_bytes(inst->type) != 2u) {
        return 0;
    }

    if (inst->ops[1] == key->step) {
        return 1;
    }

    other = f->values[inst->ops[1]].def_inst;
    return other && other->op == IR_ZEXT && other->ops[0] == key->step;
}

static int same_key(const SharedIndex *a, const SharedIndex *b)
{
    return a->index == b->index && a->step == b->step && a->negated == b->negated;
}

// Rewrite one stepped read as base + (index +/- step)
static void share_index(IrFunc *f, const SharedIndex *item)
{
    IrBlock *block = f->blocks[item->access->block_id];
    IrValId step = item->step;
    IrInst *sum;
    IrInst *address;

    if (f->values[step].type != IR_U16) {
        IrInst *widen = ir_build_cast(f, block, IR_ZEXT, IR_U16, AS_NONE, step);

        ir_block_remove(block, widen);
        ir_block_insert_before(block, item->access, widen);
        step = widen->result;
    }

    sum = ir_build_binary(f, block, item->negated ? IR_SUB : IR_ADD, IR_U16, item->index, step);
    ir_block_remove(block, sum);
    ir_block_insert_before(block, item->access, sum);

    address = item->access;
    address->ops[0] = item->base;
    address->ops[1] = sum->result;
    address->u.ptr_add.imm_offset += item->offset;
}

int ir_share_neighbour_indexes(IrFunc *f)
{
    SharedIndex items[SHARED_INDEX_MAX];
    uint32_t count = 0;
    uint32_t b;
    int changed = 0;

    for (b = 0; b < f->block_count; ++b) {
        IrInst *inst;

        for (inst = f->blocks[b]->first; inst; inst = inst->next) {
            IrInst *inner;
            IrInst *step;
            SharedIndex item;

            if (!plain_index_add(f, inst) || count == SHARED_INDEX_MAX) {
                continue;
            }

            inner = f->values[inst->ops[0]].def_inst;

            // Only a named array takes the moved position into its addressing for free. A pointer
            // base would need its own add on every read, where stepping the pointer needs one
            if (!plain_index_add(f, inner) || inner->addr_space != inst->addr_space ||
                !f->values[inner->ops[0]].def_inst ||
                f->values[inner->ops[0]].def_inst->op != IR_SYM_ADDR) {
                continue;
            }

            step = f->values[inst->ops[1]].def_inst;
            item.access = inst;
            item.base = inner->ops[0];
            item.offset = inner->u.ptr_add.imm_offset;
            item.index = inner->ops[1];
            item.negated = step && step->op == IR_NEG && ir_type_bytes(step->type) == 2u;
            item.step = item.negated ? step->ops[0] : inst->ops[1];
            items[count++] = item;
        }
    }

    // A rewrite pays only when the sum is shared: with another stepped read of a named array,
    // or with a value that already adds the same step to the same index
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t partners = 0;

        for (uint32_t j = 0; j < count; ++j) {
            if (j != i && same_key(&items[i], &items[j])) {
                ++partners;
            }
        }

        for (b = 0; b < f->block_count && !partners; ++b) {
            const IrInst *inst;

            for (inst = f->blocks[b]->first; inst && !partners; inst = inst->next) {
                partners += matches_sum(f, inst, &items[i]);
            }
        }

        if (partners) {
            share_index(f, &items[i]);
            changed = 1;
        }
    }

    if (changed) {
        ir_func_recompute_uses(f);
    }

    return changed;
}
