// Load sinking: move a single-use memory read down to the block that uses it
//
// A value read early and used only on one later path keeps a register or scratch word
// busy across the branches in between. Moving the read next to its use lets instruction
// selection fold it into that use, as long as nothing on the way can change memory
#include <stdlib.h>
#include <string.h>

#include "ir_backend.h"

// Anything that may write memory, or a volatile read whose order must be kept
static int clobbers_memory(const IrInst *inst)
{
    switch (inst->op) {
    case IR_STORE:
    case IR_SLOT_STORE:
    case IR_MEMCPY:
    case IR_MEMSET:
    case IR_BITFIELD_SET:
    case IR_CALL:
    case IR_INLINE_ASM:
    case IR_VA_START:
        return 1;
    case IR_LOAD:
        return (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_SLOT_LOAD:
        return (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_BITFIELD_GET:
        return (inst->u.bitfield.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    default:
        return 0;
    }
}

static int range_clobbers(const IrInst *from, const IrInst *to)
{
    for (const IrInst *inst = from; inst && inst != to; inst = inst->next) {
        if (clobbers_memory(inst)) {
            return 1;
        }
    }

    return 0;
}

// Mark blocks reachable from the successors of start without passing through stop
static void mark_forward(const IrFunc *f, IrBlockId start, IrBlockId stop, uint8_t *seen,
                         IrBlockId *stack)
{
    uint32_t top = 0;
    const IrBlock *first = f->blocks[start];

    for (uint32_t s = 0; s < first->succ_count; ++s) {
        IrBlockId next = first->succs[s];

        if (next != stop && !seen[next]) {
            seen[next] = 1;
            stack[top++] = next;
        }
    }

    while (top) {
        const IrBlock *block = f->blocks[stack[--top]];

        for (uint32_t s = 0; s < block->succ_count; ++s) {
            IrBlockId next = block->succs[s];

            if (next != stop && !seen[next]) {
                seen[next] = 1;
                stack[top++] = next;
            }
        }
    }
}

// Mark blocks that can reach target without passing through stop
static void mark_backward(const IrFunc *f, IrBlockId target, IrBlockId stop, uint8_t *seen,
                          IrBlockId *stack)
{
    uint32_t top = 0;

    seen[target] = 1;
    stack[top++] = target;

    while (top) {
        const IrBlock *block = f->blocks[stack[--top]];

        for (uint32_t p = 0; p < block->pred_count; ++p) {
            IrBlockId prev = block->preds[p];

            if (prev != stop && !seen[prev]) {
                seen[prev] = 1;
                stack[top++] = prev;
            }
        }
    }
}

static IrInst *find_single_use(const IrFunc *f, IrValId value)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (ir_inst_uses_value(inst, value)) {
                return inst;
            }
        }
    }

    return NULL;
}

// Every path from the load to its use must leave memory untouched
static int path_is_clean(const IrFunc *f, const IrInst *load, const IrInst *use,
                         uint8_t *forward, uint8_t *backward, IrBlockId *stack)
{
    IrBlockId from = load->block_id;
    IrBlockId to = use->block_id;
    uint32_t n = f->block_count;

    if (range_clobbers(load->next, NULL) || range_clobbers(f->blocks[to]->first, use)) {
        return 0;
    }

    // A use inside a loop that the load is outside of would read memory on every pass
    memset(forward, 0, n);
    mark_forward(f, to, from, forward, stack);

    if (forward[to]) {
        return 0;
    }

    memset(forward, 0, n);
    memset(backward, 0, n);
    mark_forward(f, from, from, forward, stack);
    mark_backward(f, to, from, backward, stack);

    for (uint32_t bi = 0; bi < n; ++bi) {
        if (bi != to && forward[bi] && backward[bi] &&
            range_clobbers(f->blocks[bi]->first, NULL)) {
            return 0;
        }
    }

    return 1;
}

// A plain, non-volatile word read of a near global
static int is_plain_global_read(const IrFunc *f, const IrInst *inst)
{
    const IrInst *address;

    if (inst->op != IR_LOAD || inst->result == IR_VAL_NONE ||
        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) || inst->u.mem.access_bytes != 2u ||
        ir_type_bytes(inst->type) != 2u) {
        return 0;
    }

    address = f->values[inst->ops[0]].def_inst;

    return address && address->op == IR_SYM_ADDR && address->type == IR_PTR16;
}

// A plain word read of a global that a later block feeds into an ALU op
static int is_copyable_global_read(const IrFunc *f, const IrInst *inst)
{
    return is_plain_global_read(f, inst) && f->values[inst->result].use_count >= 2u &&
           f->values[inst->result].use_count <= 4u;
}

static int folds_second_operand(const IrInst *use, IrValId value)
{
    int alu = use->op == IR_ADD || use->op == IR_SUB || use->op == IR_AND ||
              use->op == IR_OR || use->op == IR_XOR || use->op == IR_CMP;

    return alu && use->op_count == 2u && use->ops[1] == value && use->ops[0] != value;
}

// Give each later block that reads a global in an ALU op its own copy of the read, so the copy
// can become that op's memory operand instead of a value kept in scratch across the branch
static int copy_global_reads(IrFunc *f, uint8_t *forward, uint8_t *backward, IrBlockId *stack)
{
    int changed = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (!is_copyable_global_read(f, inst)) {
                continue;
            }

            for (uint32_t ub = 0; ub < f->block_count; ++ub) {
                if (ub == bi || !f->blocks[ub]->reachable || !ir_block_dominates(f, bi, ub)) {
                    continue;
                }

                for (IrInst *use = f->blocks[ub]->first; use; use = use->next) {
                    IrInst *copy;

                    // The last use is left for the plain sinking below
                    if (f->values[inst->result].use_count < 2u ||
                        !folds_second_operand(use, inst->result) ||
                        !path_is_clean(f, inst, use, forward, backward, stack)) {
                        continue;
                    }

                    copy = ir_inst_create(f, IR_LOAD, inst->type, inst->addr_space);
                    copy->ops[0] = inst->ops[0];
                    copy->op_count = 1u;
                    copy->u.mem = inst->u.mem;
                    f->values[copy->result].known = f->values[inst->result].known;
                    f->values[copy->result].def_block = ub;
                    ir_block_insert_before(f->blocks[ub], use, copy);
                    use->ops[1] = copy->result;
                    --f->values[inst->result].use_count;
                    f->values[copy->result].use_count = 1u;
                    changed = 1;
                }
            }
        }
    }

    return changed;
}

// A same-width cast that moves no bits, so it can sit on a global read without changing the read
static int is_noop_cast(const IrFunc *f, const IrInst *inst, IrValId value)
{
    return (inst->op == IR_ZEXT || inst->op == IR_TRUNC || inst->op == IR_PTR_TO_INT ||
            inst->op == IR_INT_TO_PTR) &&
           inst->op_count == 1u && inst->ops[0] == value && inst->result != IR_VAL_NONE &&
           ir_type_bytes(inst->type) == 2u && ir_type_bytes(f->values[value].type) == 2u;
}

// Another block's use that has its own operand slot for the value (not a call or a branch)
static int is_plain_operand_use(const IrInst *use, IrValId value)
{
    if (use->op == IR_CALL || ir_op_is_terminator(use->op)) {
        return 0;
    }

    for (uint8_t k = 0; k < use->op_count; ++k) {
        if (use->ops[k] == value) {
            return 1;
        }
    }

    return 0;
}

// Give a later block its own read for a use of a global that a compare in the reading block
// already takes as its memory operand. The read, and a no-op cast on it, is redone just before
// that use, so the compare folds the read instead of both uses sharing a value kept in scratch
static int copy_compared_global_reads(IrFunc *f, uint8_t *forward, uint8_t *backward,
                                      IrBlockId *stack)
{
    int changed = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *load = f->blocks[bi]->first; load; load = load->next) {
            IrInst *cast = NULL;
            int compared = 0;

            if (!is_plain_global_read(f, load) || f->values[load->result].use_count > 4u) {
                continue;
            }

            // A direct-page global costs the same as the scratch word it would be kept in,
            // so a second read only adds work
            if (f->values[load->ops[0]].def_inst->addr_space == AS_DP) {
                continue;
            }

            // The compare must be in this block, on the read itself or on one no-op cast of it
            for (IrInst *inst = load->next; inst; inst = inst->next) {
                if (!cast && is_noop_cast(f, inst, load->result)) {
                    cast = inst;
                }

                if (folds_second_operand(inst, load->result) && inst->op == IR_CMP) {
                    compared = 1;
                } else if (cast && folds_second_operand(inst, cast->result) && inst->op == IR_CMP) {
                    compared = 1;
                }
            }

            if (!compared) {
                continue;
            }

            for (uint32_t ub = 0; ub < f->block_count; ++ub) {
                if (ub == bi || !f->blocks[ub]->reachable || !ir_block_dominates(f, bi, ub)) {
                    continue;
                }

                for (IrInst *use = f->blocks[ub]->first; use; use = use->next) {
                    IrValId from = IR_VAL_NONE;
                    IrInst *load_copy;
                    IrInst *cast_copy = NULL;

                    if (is_plain_operand_use(use, load->result)) {
                        from = load->result;
                    } else if (cast && is_plain_operand_use(use, cast->result)) {
                        from = cast->result;
                    }

                    if (from == IR_VAL_NONE || !path_is_clean(f, load, use, forward, backward, stack)) {
                        continue;
                    }

                    load_copy = ir_inst_create(f, IR_LOAD, load->type, load->addr_space);
                    load_copy->ops[0] = load->ops[0];
                    load_copy->op_count = 1u;
                    load_copy->u.mem = load->u.mem;
                    f->values[load_copy->result].known = f->values[load->result].known;
                    f->values[load_copy->result].def_block = ub;
                    ir_block_insert_before(f->blocks[ub], use, load_copy);

                    if (from == load->result) {
                        for (uint8_t k = 0; k < use->op_count; ++k) {
                            if (use->ops[k] == from) {
                                use->ops[k] = load_copy->result;
                            }
                        }
                    } else {
                        cast_copy = ir_inst_create(f, cast->op, cast->type, cast->addr_space);
                        cast_copy->ops[0] = load_copy->result;
                        cast_copy->op_count = 1u;
                        cast_copy->u = cast->u;
                        f->values[cast_copy->result].known = f->values[cast->result].known;
                        f->values[cast_copy->result].def_block = ub;
                        ir_block_insert_before(f->blocks[ub], use, cast_copy);

                        for (uint8_t k = 0; k < use->op_count; ++k) {
                            if (use->ops[k] == from) {
                                use->ops[k] = cast_copy->result;
                            }
                        }
                    }

                    changed = 1;
                }
            }
        }
    }

    return changed;
}

static int is_fixed_value(const IrFunc *f, IrValId value)
{
    const IrInst *def = f->values[value].is_param ? NULL : f->values[value].def_inst;

    return def && (def->op == IR_SYM_ADDR || def->op == IR_CONST);
}

// A near symbol plus one variable index: cheap to redo and needs nothing but the index
static int is_copyable_address(const IrFunc *f, const IrInst *inst)
{
    if (inst->op != IR_PTR_ADD || inst->op_count != 2u || inst->result == IR_VAL_NONE ||
        inst->type != IR_PTR16 || inst->u.ptr_add.scale != 1u || !is_fixed_value(f, inst->ops[0]) ||
        is_fixed_value(f, inst->ops[1])) {
        return 0;
    }

    // In its own block it may only feed fixed-offset steps, which fold into an address mode
    for (const IrInst *use = inst->next; use; use = use->next) {
        if (ir_inst_uses_value(use, inst->result) &&
            (use->op != IR_PTR_ADD || use->op_count != 1u || use->ops[0] != inst->result)) {
            return 0;
        }
    }

    return 1;
}

static int only_call_argument(const IrInst *call, IrValId value)
{
    if (call->u.call.callee_val == value || call->u.call.sret_ptr == value) {
        return 0;
    }

    for (uint8_t k = 0; k < call->op_count; ++k) {
        if (call->ops[k] == value) {
            return 0;
        }
    }

    return 1;
}

// Give each branch that passes an object address to a call its own copy of the add, as legacy
// does. The address then is not built and kept in scratch on paths that never use it
static int copy_branch_addresses(IrFunc *f, uint8_t *seen, IrBlockId *stack)
{
    enum { MAX_COPIES = 4 };
    int changed = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            IrBlockId users[MAX_COPIES];
            uint32_t user_count = 0;
            int ok;

            if (!is_copyable_address(f, inst)) {
                continue;
            }

            ok = 1;

            for (uint32_t ub = 0; ub < f->block_count && ok; ++ub) {
                const IrBlock *block = f->blocks[ub];
                int used = 0;

                if (ub == bi) {
                    continue;
                }

                for (const IrInst *use = block->first; use; use = use->next) {
                    if (!ir_inst_uses_value(use, inst->result)) {
                        continue;
                    }

                    // A read or write through the address folds into an indexed access, so it
                    // needs no built pointer and keeps none alive
                    if ((use->op == IR_LOAD && use->ops[0] == inst->result) ||
                        (use->op == IR_STORE && use->ops[0] == inst->result &&
                         use->ops[1] != inst->result)) {
                        continue;
                    }

                    // Only a call argument loads the copy straight into its register. Other
                    // uses would keep the copy in scratch just like the original
                    if (use->op != IR_CALL || !only_call_argument(use, inst->result)) {
                        ok = 0;
                    }

                    used = 1;
                }

                if (!used || !ok) {
                    continue;
                }

                memset(seen, 0, f->block_count);
                mark_forward(f, ub, bi, seen, stack);

                // A block that repeats without passing the original would redo the add every pass
                if (!block->reachable || !ir_block_dominates(f, bi, ub) || seen[ub] ||
                    user_count == MAX_COPIES) {
                    ok = 0;
                } else {
                    users[user_count++] = ub;
                }
            }

            // With one using block, or one user block reached through another, a single
            // definition placed lower would serve, and copying would only add code
            for (uint32_t i = 0; i < user_count && ok; ++i) {
                for (uint32_t j = 0; j < user_count; ++j) {
                    if (i != j && ir_block_dominates(f, users[i], users[j])) {
                        ok = 0;
                    }
                }
            }

            if (!ok || user_count < 2u) {
                continue;
            }

            for (uint32_t i = 0; i < user_count; ++i) {
                IrBlock *block = f->blocks[users[i]];
                IrInst *first = block->first;
                IrInst *copy = ir_inst_create(f, IR_PTR_ADD, inst->type, inst->addr_space);

                while (!ir_inst_uses_value(first, inst->result)) {
                    first = first->next;
                }

                copy->ops[0] = inst->ops[0];
                copy->ops[1] = inst->ops[1];
                copy->op_count = 2u;
                copy->u = inst->u;
                f->values[copy->result].known = f->values[inst->result].known;
                f->values[copy->result].def_block = block->id;
                ir_block_insert_before(block, first, copy);
                ir_block_replace_uses(block, inst->result, copy->result);
            }

            changed = 1;
        }
    }

    return changed;
}

// A base computed earlier in this block and first used by this step is still in A here
static int takes_fresh_base(const IrFunc *f, const IrInst *step)
{
    const IrInst *base = f->values[step->ops[0]].is_param ? NULL : f->values[step->ops[0]].def_inst;

    if (!base || base->block_id != step->block_id) {
        return 0;
    }

    for (const IrInst *inst = base->next; inst && inst != step; inst = inst->next) {
        if (ir_inst_uses_value(inst, step->ops[0])) {
            return 0;
        }
    }

    return 1;
}

// Move a pointer-plus-constant down to its first use in the same block. Its base is either
// still needed later or the move just swaps which of the two stays live, so it never adds
// pressure, and an unrolled run of stores then keeps one pointer live instead of two
static void sink_address_steps(IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;
            IrInst *first_use = NULL;
            uint32_t uses = 0;
            int only_steps_between = 1; // other address steps waiting for the same spot

            if (inst->op != IR_PTR_ADD || inst->op_count != 1u || inst->result == IR_VAL_NONE ||
                !f->values[inst->result].use_count || takes_fresh_base(f, inst)) {
                inst = next;
                continue;
            }

            for (IrInst *later = next; later; later = later->next) {
                if (ir_inst_uses_value(later, inst->result)) {
                    first_use = first_use ? first_use : later;
                    ++uses;

                    // A step carried to the next pass of a loop already updates its home in place
                    if (ir_op_is_terminator(later->op)) {
                        uses = 0;
                        break;
                    }
                } else if (!first_use && (later->op != IR_PTR_ADD || later->op_count != 1u)) {
                    only_steps_between = 0;
                }
            }

            // Every use must sit later in this block, one operand slot each. Steps never trade
            // places with each other, or two steps sharing one use would swap forever
            if (first_use && !only_steps_between && uses == f->values[inst->result].use_count) {
                ir_block_remove(block, inst);
                ir_block_insert_before(block, first_use, inst);
            }

            inst = next;
        }
    }
}

static const IrInst *plain_global_store(const IrFunc *f, const IrInst *inst)
{
    const IrInst *address;

    if (!inst || inst->op != IR_STORE || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return NULL;
    }

    address = f->values[inst->ops[0]].is_param ? NULL : f->values[inst->ops[0]].def_inst;

    if (!address || address->op != IR_SYM_ADDR || !address->u.sym.sym ||
        address->u.sym.is_func_adapter || address->u.sym.is_wide_adapter) {
        return NULL;
    }

    return address;
}

// Two different globals, or two byte ranges of one global that do not touch
static int stores_are_apart(const IrFunc *f, const IrInst *first, const IrInst *second)
{
    const IrInst *a = plain_global_store(f, first);
    const IrInst *b = plain_global_store(f, second);
    int32_t a_end;
    int32_t b_end;

    if (!a || !b) {
        return 0;
    }

    if (a->u.sym.sym != b->u.sym.sym) {
        return 1;
    }

    a_end = a->u.sym.offset + first->u.mem.access_bytes;
    b_end = b->u.sym.offset + second->u.mem.access_bytes;
    return a_end <= b->u.sym.offset || b_end <= a->u.sym.offset;
}

// A constant store that sits between a computed value and that value's own store would make
// the value wait in scratch while A loads the constant, so store the computed value first
static void store_values_before_constants(IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;
            const IrInst *constant;
            const IrInst *value;
            const IrInst *before = inst->prev;

            if (inst->op != IR_STORE || !next || next->op != IR_STORE ||
                !stores_are_apart(f, inst, next)) {
                inst = next;
                continue;
            }

            constant = f->values[inst->ops[1]].is_param ? NULL : f->values[inst->ops[1]].def_inst;
            value = f->values[next->ops[1]].is_param ? NULL : f->values[next->ops[1]].def_inst;

            while (before && before->op == IR_CONST) {
                before = before->prev;
            }

            // Only when the second store's value is computed right before the constant store
            if (constant && constant->op == IR_CONST && value && value->op != IR_CONST &&
                value == before) {
                ir_block_remove(block, inst);
                ir_block_insert_before(block, next->next, inst);
            }

            inst = next;
        }
    }
}

// A pure single-use value that a compare reads on its left, the side the accumulator holds
static int sinkable_compare_operand(const IrFunc *f, const IrInst *inst, const IrBlock *block)
{
    if (!inst || inst->block_id != block->id || inst->result == IR_VAL_NONE ||
        f->values[inst->result].use_count != 1u) {
        return 0;
    }

    switch (inst->op) {
    case IR_AND: case IR_OR: case IR_XOR: case IR_ADD: case IR_SUB:
    case IR_SHL: case IR_LSHR: case IR_ZEXT: case IR_TRUNC:
        break;
    default:
        return 0;
    }

    // Moving the end of a chain would split it from the step that feeds it in A
    for (uint32_t i = 0; i < inst->op_count; ++i) {
        const IrInst *feed = f->values[inst->ops[i]].def_inst;

        if (feed && feed->block_id == block->id && feed->op != IR_CONST &&
            f->values[inst->ops[i]].use_count == 1u) {
            return 0;
        }
    }

    return 1;
}

// Compute a compare's left value last, so it is still in A for the compare instead of going
// through a scratch word while the right value is built
static void sink_compare_left_operands(IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *cmp = block->first; cmp; cmp = cmp->next) {
            IrInst *left;
            IrInst *right;
            IrInst *scan;

            if (cmp->op != IR_CMP || cmp->op_count != 2u) {
                continue;
            }

            left = f->values[cmp->ops[0]].def_inst;
            right = f->values[cmp->ops[1]].def_inst;

            if (!sinkable_compare_operand(f, left, block) || !right ||
                right->block_id != block->id || right->op == IR_CONST) {
                continue;
            }

            // Only move when the right value is built between the two
            for (scan = left->next; scan && scan != right && scan != cmp; scan = scan->next) {
            }

            if (scan != right || left->next == cmp) {
                continue;
            }

            ir_block_remove(block, left);
            ir_block_insert_before(block, cmp, left);
        }
    }
}

// An operand that is free to keep available anywhere: a constant, a symbol or a parameter
static int is_free_operand(const IrFunc *f, IrValId value)
{
    const IrValue *v = &f->values[value];

    if (v->is_param) {
        return 0;
    }

    return v->def_inst && (v->def_inst->op == IR_CONST || v->def_inst->op == IR_SYM_ADDR ||
                           v->def_inst->op == IR_PARAM);
}

// A value made only from free operands, which can be built anywhere below its block
// Word shifts may also use non-free operands; the caller keeps them out of repeating paths
static int is_rebuildable_value(const IrFunc *f, const IrInst *inst)
{
    if (inst->result == IR_VAL_NONE || inst->op_count == 0u) {
        return 0;
    }

    switch (inst->op) {
    case IR_ADD: case IR_SUB: case IR_AND: case IR_OR: case IR_XOR:
    case IR_ZEXT: case IR_TRUNC:
        break;
    case IR_SHL: case IR_LSHR: case IR_ASHR:
        return ir_type_is_int(inst->type) && ir_type_bytes(inst->type) <= 2u;
    case IR_SDIV: {
        const IrInst *divisor = f->values[inst->ops[1]].def_inst;
        uint64_t value = divisor && divisor->op == IR_CONST ? divisor->u.imm.u64 : 0;

        // Only sink word divisions that lower to short arithmetic, with no runtime call
        if (inst->type != IR_I16 || value < 2u || value > 0x4000u || (value & (value - 1u))) {
            return 0;
        }

        break;
    }
    case IR_LOAD:
        if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
            return 0;
        }

        break;
    default:
        return 0;
    }

    for (uint32_t k = 0; k < inst->op_count; ++k) {
        if (!is_free_operand(f, inst->ops[k])) {
            return 0;
        }
    }

    return 1;
}

// A word difference can move with its two single-use reads and their constant field addresses
static int sinkable_difference(const IrFunc *f, const IrInst *inst,
                               IrInst *reads[2], IrInst *addresses[2])
{
    if (inst->op != IR_SUB || inst->op_count != 2u || ir_type_bytes(inst->type) != 2u) {
        return 0;
    }

    for (uint32_t i = 0; i < 2u; ++i) {
        const IrValue *value = &f->values[inst->ops[i]];
        IrInst *read = value->def_inst;

        if (!read || read->block_id != inst->block_id || read->op != IR_LOAD ||
            value->use_count != 1u || read->u.mem.access_bytes != 2u ||
            clobbers_memory(read)) {
            return 0;
        }

        reads[i] = read;

        if (!is_free_operand(f, read->ops[0])) {
            const IrValue *ptr = &f->values[read->ops[0]];
            IrInst *address = ptr->def_inst;

            if (!address || address->block_id != inst->block_id || address->op != IR_PTR_ADD ||
                address->op_count != 1u || ptr->use_count != 1u ||
                !is_free_operand(f, address->ops[0])) {
                return 0;
            }

            addresses[i] = address;
        }
    }

    return 1;
}

// An indexed word read can move to its first comparison along with its fixed field address
static IrInst *shared_word_read_address(const IrFunc *f, const IrInst *load)
{
    const IrValue *address;
    IrInst *step;

    if (load->op != IR_LOAD || load->u.mem.access_bytes != 2u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return NULL;
    }

    address = &f->values[load->ops[0]];
    step = address->def_inst;

    if (address->is_param || address->use_count != 1u || !step || step->op != IR_PTR_ADD ||
        step->op_count != 1u || step->block_id != load->block_id ||
        f->values[step->result].type != IR_PTR16) {
        return NULL;
    }

    return step;
}

// The deepest block that dominates both blocks
static IrBlockId common_dominator(const IrFunc *f, IrBlockId a, IrBlockId b)
{
    while (!ir_block_dominates(f, a, b)) {
        a = f->blocks[a]->idom;

        if (a == IR_BLOCK_NONE) {
            return IR_BLOCK_NONE;
        }
    }

    return a;
}

// Where each instruction sits right now. sink_shared_values moves reads without updating
// their block_id, so it keeps its own record of each block and the order inside it
typedef struct {
    IrBlockId *block;    // instruction id -> block holding it
    int64_t *order;      // instruction id -> position key, lower is earlier in its block
    int64_t *front;      // block -> a key below every instruction in that block
    IrInst **first_read; // block -> scratch for the earliest reader found there
} InstPlaces;

static void inst_places_free(InstPlaces *places)
{
    free(places->block);
    free(places->order);
    free(places->front);
    free(places->first_read);
    memset(places, 0, sizeof *places);
}

// Record every instruction's block and position. Fails when memory runs out or ids repeat
static int inst_places_build(InstPlaces *places, const IrFunc *f)
{
    uint32_t limit = f->next_inst_id + 1u;
    uint32_t nb = f->block_count ? f->block_count : 1u;

    places->block = malloc(limit * sizeof *places->block);
    places->order = malloc(limit * sizeof *places->order);
    places->front = calloc(nb, sizeof *places->front);
    places->first_read = calloc(nb, sizeof *places->first_read);

    if (!places->block || !places->order || !places->front || !places->first_read) {
        return 0;
    }

    for (uint32_t id = 0; id < limit; ++id) {
        places->block[id] = IR_BLOCK_NONE;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        int64_t position = 0;

        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->id >= limit || places->block[inst->id] != IR_BLOCK_NONE) {
                return 0;
            }

            places->block[inst->id] = bi;
            places->order[inst->id] = position++;
        }
    }

    return 1;
}

// The moved instructions now open block dest, in this order
static void inst_places_move_to_front(InstPlaces *places, IrBlockId dest, IrInst *const *moved,
                                      uint32_t count)
{
    int64_t base = places->front[dest] - (int64_t)count;

    for (uint32_t i = 0; i < count; ++i) {
        places->block[moved[i]->id] = dest;
        places->order[moved[i]->id] = base + (int64_t)i;
    }

    places->front[dest] = base;
}

// The deepest block that dominates every block reading the value, or IR_BLOCK_NONE when a read
// rules the move out. This matches a scan of every block in order: without a word address only
// the first read in each block is checked, with one every read is
static IrBlockId shared_value_target(const IrFunc *f, const IrValueReaders *readers,
                                     InstPlaces *places, const IrInst *inst, IrBlockId bi,
                                     int word_address)
{
    IrInst *const *list = readers->readers + readers->first[inst->result];
    uint32_t count = readers->count[inst->result];
    IrBlockId target = IR_BLOCK_NONE;
    int ok = 1;

    // Find the earliest read in each block
    if (!word_address) {
        for (uint32_t k = 0; k < count; ++k) {
            IrBlockId ub = places->block[list[k]->id];
            const IrInst *seen = places->first_read[ub];

            if (!seen || places->order[list[k]->id] < places->order[seen->id]) {
                places->first_read[ub] = list[k];
            }
        }
    }

    for (uint32_t k = 0; k < count && ok; ++k) {
        const IrInst *use = list[k];
        IrBlockId ub = places->block[use->id];

        if (!word_address) {
            if (places->first_read[ub] != use) {
                continue;
            }

            places->first_read[ub] = NULL;
        }

        // A sunk division or field read can still supply its value on an edge
        if (ub == bi || !f->blocks[ub]->reachable ||
            (ir_op_is_terminator(use->op) && inst->op != IR_SDIV && !word_address) ||
            (word_address && use->op != IR_CMP && use->op != IR_BR && use->op != IR_COND_BR)) {
            ok = 0;
            break;
        }

        target = target == IR_BLOCK_NONE ? ub : common_dominator(f, target, ub);

        if (target == IR_BLOCK_NONE) {
            ok = 0;
        }
    }

    // An early stop can leave scratch entries behind
    if (!word_address) {
        for (uint32_t k = 0; k < count; ++k) {
            places->first_read[places->block[list[k]->id]] = NULL;
        }
    }

    return ok ? target : IR_BLOCK_NONE;
}

// Move a value read on several later paths down to the block where those paths first meet,
// so paths that never read it skip building it. Any single-use reads move with it
static int sink_shared_values(IrFunc *f, uint8_t *forward, uint8_t *backward, IrBlockId *stack)
{
    int changed = 0;
    IrValueReaders readers = {0};
    InstPlaces places = {0};

    // The readers stay the same while this pass runs, since it only moves instructions
    if (!inst_places_build(&places, f)) {
        inst_places_free(&places);
        return 0;
    }

    ir_value_readers_build(&readers, f);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->last;

        if (!block->reachable) {
            continue;
        }

        while (inst) {
            IrInst *prev = inst->prev;
            IrInst *reads[2] = {NULL, NULL};
            IrInst *addresses[2] = {NULL, NULL};
            IrInst *word_address = shared_word_read_address(f, inst);
            IrBlockId target = IR_BLOCK_NONE;
            int ok = 1;

            if (inst->result == IR_VAL_NONE || !f->values[inst->result].use_count ||
                (!word_address && !is_rebuildable_value(f, inst) &&
                 (block->succ_count < 2u || !sinkable_difference(f, inst, reads, addresses)))) {
                inst = prev;
                continue;
            }

            target = shared_value_target(f, &readers, &places, inst, bi, word_address != NULL);

            if (target == IR_BLOCK_NONE || target == bi || !ir_block_dominates(f, bi, target) ||
                !f->blocks[target]->first) {
                inst = prev;
                continue;
            }

            // A load must see the same memory, and no value may move into a loop it was outside
            if (inst->op == IR_LOAD) {
                ok = path_is_clean(f, inst, f->blocks[target]->first, forward, backward, stack);
            } else if (reads[0]) {
                ok = path_is_clean(f, reads[0], f->blocks[target]->first, forward, backward, stack) &&
                     path_is_clean(f, reads[1], f->blocks[target]->first, forward, backward, stack);
            } else {
                memset(forward, 0, f->block_count);
                mark_forward(f, target, bi, forward, stack);
                ok = !forward[target];
            }

            if (ok) {
                IrBlock *dest = f->blocks[target];
                IrInst *first = dest->first;
                IrInst *moved[6];
                uint32_t moved_count = 0;

                while (prev && (prev == reads[0] || prev == reads[1] ||
                                prev == addresses[0] || prev == addresses[1])) {
                    prev = prev->prev;
                }

                for (uint32_t i = 0; reads[0] && i < 2u; ++i) {
                    if (addresses[i]) {
                        ir_block_remove(block, addresses[i]);
                        ir_block_insert_before(dest, first, addresses[i]);
                        f->values[addresses[i]->result].def_block = target;
                    }

                    ir_block_remove(block, reads[i]);
                    ir_block_insert_before(dest, first, reads[i]);
                    f->values[reads[i]->result].def_block = target;
                }

                if (word_address) {
                    if (prev == word_address) {
                        prev = prev->prev;
                    }

                    ir_block_remove(block, word_address);
                    ir_block_insert_before(dest, first, word_address);
                    f->values[word_address->result].def_block = target;
                }

                ir_block_remove(block, inst);
                ir_block_insert_before(dest, first, inst);
                inst->block_id = target;
                f->values[inst->result].def_block = target;
                changed = 1;

                // Everything moved now sits above the old first instruction, in the order moved
                for (uint32_t i = 0; reads[0] && i < 2u; ++i) {
                    if (addresses[i]) {
                        moved[moved_count++] = addresses[i];
                    }

                    moved[moved_count++] = reads[i];
                }

                if (word_address) {
                    moved[moved_count++] = word_address;
                }

                moved[moved_count++] = inst;
                inst_places_move_to_front(&places, target, moved, moved_count);
            }

            inst = prev;
        }
    }

    ir_value_readers_free(&readers);
    inst_places_free(&places);
    return changed;
}

// The named object a pointer was made from, or NULL. Block parameters take the object all
// their incoming values share. TOP marks a parameter no edge has reached yet
#define OBJECT_TOP ((Symbol *)(uintptr_t)1)

static Symbol *value_object(const IrFunc *f, Symbol **params, IrValId value)
{
    const IrValue *v = &f->values[value];
    const IrInst *def = v->def_inst;

    for (uint32_t depth = 0; depth < 32u; ++depth) {
        if (v->is_param) {
            return params[value];
        }

        if (!def) {
            return NULL;
        }

        if (def->op == IR_SYM_ADDR) {
            return def->u.sym.is_func_adapter || def->u.sym.str ? NULL : def->u.sym.sym;
        }

        if (def->op != IR_PTR_ADD && def->op != IR_NEAR_TO_FAR) {
            return NULL;
        }

        value = def->ops[0];
        v = &f->values[value];
        def = v->def_inst;
    }

    return NULL;
}

static Symbol **find_param_objects(const IrFunc *f)
{
    Symbol **params = calloc(f->value_count ? f->value_count : 1u, sizeof *params);
    int changed = 1;

    if (!params) {
        return NULL;
    }

    for (uint32_t v = 1; v < f->value_count; ++v) {
        params[v] = f->values[v].is_param && f->values[v].def_block != 0u &&
                    f->values[v].def_block != IR_BLOCK_NONE ? OBJECT_TOP : NULL;
    }

    for (uint32_t round = 0; changed && round < 64u; ++round) {
        changed = 0;

        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            const IrInst *term = f->blocks[bi]->last;

            if (!term || (term->op != IR_BR && term->op != IR_COND_BR)) {
                continue;
            }

            for (uint32_t side = 0; side < (term->op == IR_BR ? 1u : 2u); ++side) {
                IrBlockId target = term->op == IR_BR ? term->u.br.target
                                   : side ? term->u.cond_br.false_target : term->u.cond_br.true_target;
                const IrValList *args = term->op == IR_BR ? &term->u.br.args
                                        : side ? &term->u.cond_br.false_args : &term->u.cond_br.true_args;
                const IrBlock *to = f->blocks[target];

                for (uint32_t a = 0; a < args->count && a < to->param_count; ++a) {
                    IrValId param = to->params[a];
                    Symbol *incoming = value_object(f, params, args->items[a]);
                    Symbol *merged = params[param];

                    if (incoming == OBJECT_TOP || merged == NULL) {
                        continue;
                    }

                    merged = merged == OBJECT_TOP ? incoming : merged == incoming ? merged : NULL;

                    if (merged != params[param]) {
                        params[param] = merged;
                        changed = 1;
                    }
                }
            }
        }
    }

    // Parameters no edge ever reached stay unknown
    for (uint32_t v = 1; v < f->value_count; ++v) {
        if (params[v] == OBJECT_TOP) {
            params[v] = NULL;
        }
    }

    return params;
}

// Move a read down to its only use in the same block, past stores into other named objects.
// Reading next to the use lets the selector store or combine the value straight from memory,
// instead of keeping it in scratch while the stores in between use the accumulator
static void sink_reads_past_other_objects(IrFunc *f)
{
    Symbol **params = find_param_objects(f);

    if (!params) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *inst = block->first, *next; inst; inst = next) {
            Symbol *object;
            IrInst *use = NULL;
            IrInst *scan;
            int moved_past = 0;

            next = inst->next;

            if (inst->op != IR_LOAD || inst->result == IR_VAL_NONE ||
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                f->values[inst->result].use_count != 1u ||
                !(object = value_object(f, params, inst->ops[0]))) {
                continue;
            }

            for (scan = inst->next; scan; scan = scan->next) {
                Symbol *store_object;

                if (ir_inst_uses_value(scan, inst->result)) {
                    use = scan;
                    break;
                }

                if (!clobbers_memory(scan)) {
                    continue;
                }

                if (scan->op == IR_SLOT_STORE) {
                    moved_past = 1;
                    continue;
                }

                store_object = scan->op == IR_STORE ? value_object(f, params, scan->ops[0]) : NULL;

                if (!store_object || store_object == object ||
                    (scan->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    break;
                }

                moved_past = 1;
            }

            if (!use || !moved_past || ir_op_is_terminator(use->op)) {
                continue;
            }

            ir_block_remove(block, inst);
            ir_block_insert_before(block, use, inst);
        }
    }

    free(params);
}

// A store or call that may write the object, so a later read of it must not move above it
static int may_write_object(const IrFunc *f, Symbol **params, const IrInst *inst, const Symbol *object)
{
    Symbol *target;

    if (!clobbers_memory(inst) || inst->op == IR_SLOT_STORE) {
        return 0;
    }

    if (inst->op != IR_STORE || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 1;
    }

    target = value_object(f, params, inst->ops[0]);
    return !target || target == object;
}

// All paths to the reload must leave the stored object alone
static int stored_value_path_is_clean(const IrFunc *f, Symbol **params, Symbol *object,
                                      const IrInst *store, const IrInst *use,
                                      uint8_t *forward, uint8_t *backward, IrBlockId *stack)
{
    IrBlockId from = store->block_id;
    IrBlockId to = use->block_id;

    memset(forward, 0, f->block_count);
    mark_forward(f, to, from, forward, stack);

    if (forward[to]) {
        return 0;
    }

    memset(forward, 0, f->block_count);
    memset(backward, 0, f->block_count);
    mark_forward(f, from, from, forward, stack);
    mark_backward(f, to, from, backward, stack);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        const IrInst *first = bi == from ? store->next : f->blocks[bi]->first;
        const IrInst *stop = bi == to ? use : NULL;

        if (bi != from && !(forward[bi] && backward[bi])) {
            continue;
        }

        for (const IrInst *inst = first; inst && inst != stop; inst = inst->next) {
            if (may_write_object(f, params, inst, object)) {
                return 0;
            }
        }
    }

    return 1;
}

// Reload a stored counter on guarded paths so its hot zero test can use INC/DEC memory
static void split_stored_counter_uses(IrFunc *f, uint8_t *forward, uint8_t *backward, IrBlockId *stack)
{
    Symbol **params = find_param_objects(f);

    if (!params) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *store = block->first; store; store = store->next) {
            const IrInst *step, *load, *one;
            Symbol *object;
            IrValId value;

            if (store->op != IR_STORE || store->u.mem.access_bytes != 2u ||
                (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                continue;
            }

            value = store->ops[1];
            step = f->values[value].def_inst;
            one = step && step->op_count == 2u ? f->values[step->ops[1]].def_inst : NULL;
            load = step && step->op_count == 2u ? f->values[step->ops[0]].def_inst : NULL;

            if (!step || (step->op != IR_ADD && step->op != IR_SUB) ||
                ir_type_bytes(step->type) != 2u || step->block_id != bi ||
                !one || one->op != IR_CONST || one->u.imm.u64 != 1u ||
                !load || load->op != IR_LOAD || load->ops[0] != store->ops[0] ||
                load->u.mem.access_bytes != 2u ||
                (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                !(object = value_object(f, params, store->ops[0]))) {
                continue;
            }

            for (uint32_t target = 0; target < f->block_count; ++target) {
                IrBlock *dest = f->blocks[target];

                if (target == bi || !dest->reachable || dest->loop_depth > block->loop_depth ||
                    !ir_block_dominates(f, bi, target)) {
                    continue;
                }

                for (IrInst *use = dest->first; use; use = use->next) {
                    IrInst *copy;
                    int reads_value = 0;

                    for (uint32_t i = 0; i < use->op_count; ++i) {
                        reads_value |= use->ops[i] == value;
                    }

                    if (ir_op_is_terminator(use->op) || !reads_value ||
                        !stored_value_path_is_clean(f, params, object, store, use,
                                                    forward, backward, stack)) {
                        continue;
                    }

                    copy = ir_inst_create(f, IR_LOAD, step->type, load->addr_space);
                    copy->ops[0] = store->ops[0];
                    copy->op_count = 1u;
                    copy->u.mem = load->u.mem;
                    ir_block_insert_before(dest, use, copy);
                    f->values[copy->result].def_block = target;

                    for (uint32_t i = 0; i < use->op_count; ++i) {
                        if (use->ops[i] == value) {
                            use->ops[i] = copy->result;
                        }
                    }
                }
            }
        }
    }

    free(params);
    ir_func_recompute_uses(f);
}

// A use that would bring the value into the accumulator anyway, or a pointer that indirect
// addressing can read in place, so reading the global there costs no more
static int reload_fits_use(const IrFunc *f, const IrInst *use, IrValId value)
{
    switch (use->op) {
    case IR_BOOL:
        return 1;
    case IR_ADD:
    case IR_SUB:
    case IR_AND:
    case IR_OR:
    case IR_XOR:
    case IR_CMP:
        return use->op_count == 2u;
    case IR_STORE:
        return use->ops[0] != value && use->ops[1] == value;
    case IR_PTR_ADD:
        return use->ops[0] == value &&
               (use->op_count == 1u || use->ops[1] != value) && f->values[value].type == IR_PTR16;
    default:
        return 0;
    }
}

// Read a direct page word global again at each nearby use when nothing in between may write
// it. Each copy has a single use, so the selector can fold it into adc, cmp or sta, where one
// shared read would be parked in scratch and read back. A direct page read costs the same as
// reading scratch, so this never loses. Absolute globals cost more per read and stay shared
void ir_split_global_reloads(IrFunc *f)
{
    Symbol **params;
    int32_t *clean_until; // per block: instructions before this index are safe, -1 unreached
    IrBlockId *queue;

    ir_func_recompute_uses(f);
    params = find_param_objects(f);
    clean_until = malloc((f->block_count ? f->block_count : 1u) * sizeof *clean_until);
    queue = malloc((f->block_count ? f->block_count : 1u) * sizeof *queue);

    if (!params || !clean_until || !queue) {
        free(params);
        free(clean_until);
        free(queue);
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *load = block->first, *next; load; load = next) {
            const IrInst *address;
            Symbol *object;
            uint32_t found = 0;
            uint32_t head = 0;
            uint32_t tail = 0;
            int fits = 1;

            next = load->next;

            if (load->op != IR_LOAD || load->result == IR_VAL_NONE ||
                (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                f->values[load->result].use_count < 2u || ir_type_bytes(load->type) != 2u ||
                (load->u.mem.access_bytes && load->u.mem.access_bytes != 2u)) {
                continue;
            }

            address = f->values[load->ops[0]].def_inst;

            if (f->values[load->ops[0]].is_param || !address || address->op != IR_SYM_ADDR ||
                address->type != IR_PTR16 || f->values[load->ops[0]].addr_space != AS_DP ||
                !(object = value_object(f, params, load->ops[0]))) {
                continue;
            }

            for (uint32_t k = 0; k < f->block_count; ++k) {
                clean_until[k] = -1;
            }

            // Walk the load's block from the load, then blocks entered only from a clean end
            queue[tail++] = block->id;

            while (head < tail && fits) {
                IrBlock *at = f->blocks[queue[head++]];
                IrInst *scan = at == block ? load->next : at->first;
                int32_t index = 0;
                int clean = 1;

                for (; scan; scan = scan->next, ++index) {
                    if (ir_inst_uses_value(scan, load->result)) {
                        if (!reload_fits_use(f, scan, load->result)) {
                            fits = 0;
                            break;
                        }

                        ++found;
                    }

                    if (may_write_object(f, params, scan, object)) {
                        clean = 0;
                        break;
                    }
                }

                clean_until[at->id] = index;

                if (!clean || !fits || !at->last || tail + 2u > f->block_count) {
                    continue;
                }

                for (uint32_t side = 0; side < 2u; ++side) {
                    IrBlockId to;

                    if (at->last->op == IR_BR) {
                        if (side) {
                            break;
                        }

                        to = at->last->u.br.target;
                    } else if (at->last->op == IR_COND_BR) {
                        to = side ? at->last->u.cond_br.false_target : at->last->u.cond_br.true_target;
                    } else {
                        break;
                    }

                    if (f->blocks[to]->pred_count == 1u && clean_until[to] < 0 && to != block->id) {
                        clean_until[to] = 0;
                        queue[tail++] = to;
                    }
                }
            }

            // Every use must sit in the safe stretch, or the shared read stays
            if (!fits || found != f->values[load->result].use_count) {
                continue;
            }

            for (uint32_t k = 0; k < tail; ++k) {
                IrBlock *at = f->blocks[queue[k]];

                for (IrInst *use = at == block ? load->next : at->first; use; use = use->next) {
                    IrInst *copy;

                    if (!ir_inst_uses_value(use, load->result)) {
                        continue;
                    }

                    copy = ir_inst_create(f, IR_LOAD, load->type, load->addr_space);
                    copy->op_count = 1u;
                    copy->ops[0] = load->ops[0];
                    copy->u.mem = load->u.mem;
                    ir_block_insert_before(at, use, copy);
                    f->values[copy->result].def_block = at->id;
                    f->values[copy->result].known = f->values[load->result].known;

                    for (uint32_t o = 0; o < use->op_count; ++o) {
                        if (use->ops[o] == load->result) {
                            use->ops[o] = copy->result;
                        }
                    }
                }
            }

            ir_block_remove(block, load);
        }
    }

    free(params);
    free(clean_until);
    free(queue);
    ir_func_recompute_uses(f);
}

static int vallist_has(const IrValList *list, IrValId value)
{
    for (uint32_t i = 0; i < list->count; ++i) {
        if (list->items[i] == value) {
            return 1;
        }
    }

    return 0;
}

static int is_const_value(const IrFunc *f, IrValId v)
{
    const IrInst *def = f->values[v].def_inst;

    return def && def->op == IR_CONST;
}

// A test of one value against a constant that is used in later blocks would be kept as a stored
// 0/1 and read back. A fresh test at each later use checks the operand again instead, which costs
// about the same as reading the stored flag and saves making the 0/1 at all
static int splittable_test(const IrFunc *f, const IrInst *inst)
{
    IrType op_type;

    if (inst->result == IR_VAL_NONE || f->values[inst->result].use_count == 0u) {
        return 0;
    }

    if (inst->op == IR_BOOL) {
        if (inst->op_count != 1u) {
            return 0;
        }

        op_type = f->values[inst->ops[0]].type;
        return !ir_type_is_float(op_type) && ir_type_bytes(op_type) <= 2u;
    }

    if (inst->op != IR_CMP || inst->op_count != 2u ||
        (!is_const_value(f, inst->ops[0]) && !is_const_value(f, inst->ops[1]))) {
        return 0;
    }

    op_type = f->values[inst->ops[0]].type;
    return !ir_type_is_float(op_type) && ir_type_bytes(op_type) <= 2u;
}

static int block_uses_value(const IrBlock *block, IrValId value)
{
    for (const IrInst *scan = block->first; scan; scan = scan->next) {
        if (ir_inst_uses_value(scan, value)) {
            return 1;
        }
    }

    return 0;
}

// Whether an equality test of two changing words only steers branches, at least one of them in
// another block. Such a test would be kept as a stored 0/1
static int is_shared_equality(const IrFunc *f, const IrBlock *block, const IrInst *inst)
{
    int used_later = 0;

    if (inst->op != IR_CMP || inst->op_count != 2u || is_const_value(f, inst->ops[0]) ||
        is_const_value(f, inst->ops[1]) ||
        (inst->u.cmp.pred != IR_CMP_EQ && inst->u.cmp.pred != IR_CMP_NE)) {
        return 0;
    }

    for (uint32_t k = 0; k < 2u; ++k) {
        IrType type = f->values[inst->ops[k]].type;

        if (type != IR_I16 && type != IR_U16) {
            return 0;
        }
    }

    for (uint32_t ui = 0; ui < f->block_count; ++ui) {
        const IrBlock *at = f->blocks[ui];

        for (const IrInst *use = at->first; use; use = use->next) {
            if (!ir_inst_uses_value(use, inst->result)) {
                continue;
            }

            if (use->op != IR_COND_BR || use->ops[0] != inst->result ||
                vallist_has(&use->u.cond_br.true_args, inst->result) ||
                vallist_has(&use->u.cond_br.false_args, inst->result)) {
                return 0;
            }

            used_later |= at != block;
        }
    }

    return used_later;
}

// Keep the difference of the two words instead of a 0/1. It is zero exactly when they are equal, so
// each branch can test it directly and nothing has to build the flag
static void branch_on_difference(IrFunc *f, IrBlock *block, IrInst *inst)
{
    IrValId cond = inst->result;
    IrInst *difference = ir_inst_create(f, IR_XOR, IR_U16, AS_NONE);

    difference->op_count = 2u;
    difference->ops[0] = inst->ops[0];
    difference->ops[1] = inst->ops[1];
    ir_block_insert_before(block, inst, difference);
    f->values[difference->result].def_block = block->id;

    for (uint32_t ui = 0; ui < f->block_count; ++ui) {
        IrBlock *at = f->blocks[ui];
        IrInst *branch = at->last;
        IrInst *test;

        if (!branch || branch->op != IR_COND_BR || branch->ops[0] != cond) {
            continue;
        }

        test = ir_inst_create(f, IR_BOOL, inst->type, AS_NONE);
        test->op_count = 1u;
        test->ops[0] = difference->result;
        ir_block_insert_before(at, branch, test);
        f->values[test->result].def_block = at->id;
        branch->ops[0] = test->result;

        if (inst->u.cmp.pred == IR_CMP_EQ) {
            IrBlockId target = branch->u.cond_br.true_target;
            IrValList args = branch->u.cond_br.true_args;

            branch->u.cond_br.true_target = branch->u.cond_br.false_target;
            branch->u.cond_br.true_args = branch->u.cond_br.false_args;
            branch->u.cond_br.false_target = target;
            branch->u.cond_br.false_args = args;
        }
    }

    ir_block_remove(block, inst);
}

void ir_split_shared_compares(IrFunc *f)
{
    ir_func_recompute_uses(f);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;

            if (is_shared_equality(f, block, inst)) {
                branch_on_difference(f, block, inst);
                inst = next;
                continue;
            }

            IrValId cond = inst->result;
            const IrInst *branch = block->last;
            // A test that steers its own block's branch is made here anyway
            int steers = branch && branch->op == IR_COND_BR && branch->ops[0] == cond;
            int moved = 0;
            int kept_other = 0;

            if (!splittable_test(f, inst) || (steers && f->values[cond].use_count < 2u)) {
                inst = next;
                continue;
            }

            // Each other block gets its own test right before its first use
            for (uint32_t ui = 0; ui < f->block_count; ++ui) {
                IrBlock *at = f->blocks[ui];
                IrInst *use = NULL;
                IrInst *copy;

                if (at == block) {
                    continue;
                }

                // A non-steering test is only computed for later uses; keep one stored flag outside
                // a deeper loop instead of re-testing on every iteration. A steering test already
                // branches on flags here, so splitting it into the loop avoids materializing a 0/1
                // home across the loop
                if (!steers && at->loop_depth > block->loop_depth) {
                    if (block_uses_value(at, cond)) {
                        kept_other = 1;
                    }

                    continue;
                }

                for (IrInst *scan = at->first; scan; scan = scan->next) {
                    if (ir_inst_uses_value(scan, cond)) {
                        use = scan;
                        break;
                    }
                }

                if (!use) {
                    continue;
                }

                copy = ir_inst_create(f, inst->op, inst->type, AS_NONE);
                copy->op_count = inst->op_count;

                for (uint32_t k = 0; k < inst->op_count; ++k) {
                    copy->ops[k] = inst->ops[k];
                }

                copy->u = inst->u;
                ir_block_insert_before(at, use, copy);
                f->values[copy->result].def_block = at->id;
                f->values[copy->result].known = f->values[cond].known;
                ir_block_replace_uses(at, cond, copy->result);
                moved = 1;
            }

            // The original test is dead once every use moved to its own copy
            if (moved && !steers && !kept_other && !block_uses_value(block, cond)) {
                ir_block_remove(block, inst);
            }

            inst = next;
        }
    }

    ir_func_recompute_uses(f);
}

// Sink a cast in a branching block into its single target arm when only that arm uses it
static void sink_branch_only_casts(IrFunc *f)
{
    uint32_t bi;

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *term = block->last;
        IrInst *inst;

        if (!block->reachable || !term || term->op != IR_COND_BR) {
            continue;
        }

        inst = block->last->prev;

        while (inst) {
            IrInst *prev = inst->prev;
            IrBlockId target = IR_BLOCK_NONE;
            int valid = 1;
            uint32_t ubi;

            if ((inst->op != IR_ZEXT && inst->op != IR_SEXT && inst->op != IR_TRUNC) ||
                inst->result == IR_VAL_NONE || f->values[inst->result].use_count == 0) {
                inst = prev;
                continue;
            }

            // Require every use of the cast to be inside one successor with this block as sole pred
            for (ubi = 0; ubi < f->block_count && valid; ++ubi) {
                const IrBlock *ub = f->blocks[ubi];
                const IrInst *scan;

                if (!ub->reachable) {
                    continue;
                }

                for (scan = ub->first; scan; scan = scan->next) {
                    if (!ir_inst_uses_value(scan, inst->result)) {
                        continue;
                    }

                    if (ubi == bi) {
                        valid = 0;
                        break;
                    }

                    if (target == IR_BLOCK_NONE) {
                        target = ubi;
                    } else if (target != ubi) {
                        valid = 0;
                        break;
                    }
                }
            }

            if (valid && target != IR_BLOCK_NONE &&
                (target == term->u.cond_br.true_target || target == term->u.cond_br.false_target) &&
                f->blocks[target]->pred_count == 1u && f->blocks[target]->first) {
                ir_block_remove(block, inst);
                ir_block_insert_before(f->blocks[target], f->blocks[target]->first, inst);
                inst->block_id = target;
                f->values[inst->result].def_block = target;
            }

            inst = prev;
        }
    }
}

// Hoist a loop-body zext(u8 -> 16-bit) next to its outer-loop definition and reuse it for bool(u8)
static void hoist_byte_zext_to_def(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst;

        if (!block->reachable || block->loop_depth == 0) {
            continue;
        }

        inst = block->first;

        while (inst) {
            IrInst *next = inst->next;
            IrValId src;
            IrBlockId def_bid;
            IrInst *def_inst;
            IrBlock *def_blk;

            if (inst->op != IR_ZEXT || inst->op_count != 1u || inst->result == IR_VAL_NONE ||
                ir_type_bytes(inst->type) != 2u) {
                inst = next;
                continue;
            }

            src = inst->ops[0];

            if (f->values[src].type != IR_U8 || f->values[src].is_param ||
                !f->values[src].def_inst) {
                inst = next;
                continue;
            }

            def_inst = f->values[src].def_inst;
            def_bid = def_inst->block_id;
            def_blk = f->blocks[def_bid];

            if (def_bid == bi || def_blk->loop_depth >= block->loop_depth ||
                !ir_block_dominates(f, def_bid, bi) || !def_inst->next) {
                inst = next;
                continue;
            }

            ir_block_remove(block, inst);
            ir_block_insert_before(def_blk, def_inst->next, inst);
            inst->block_id = def_bid;
            f->values[inst->result].def_block = def_bid;
            changed = 1;

            // Reuse the widened word for any bool(src) dominated by the hoisted zext
            for (uint32_t ubi = 0; ubi < f->block_count; ++ubi) {
                IrBlock *ub = f->blocks[ubi];
                IrInst *scan;

                if (!ub->reachable || ubi == def_bid || !ir_block_dominates(f, def_bid, ubi)) {
                    continue;
                }

                for (scan = ub->first; scan; scan = scan->next) {
                    if (scan->op == IR_BOOL && scan->op_count == 1u && scan->ops[0] == src) {
                        scan->ops[0] = inst->result;
                    }
                }
            }

            inst = next;
        }
    }

    if (changed) {
        ir_func_recompute_uses(f);
    }
}

void ir_sink_single_use_loads(IrFunc *f)
{
    uint32_t n = f->block_count;
    uint8_t *forward;
    uint8_t *backward;
    IrBlockId *stack;

    ir_func_recompute_uses(f);
    sink_reads_past_other_objects(f);
    sink_address_steps(f);
    store_values_before_constants(f);
    sink_compare_left_operands(f);

    if (n < 2u) {
        return;
    }

    ir_func_recompute_uses(f);
    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    sink_branch_only_casts(f);
    hoist_byte_zext_to_def(f);

    forward = calloc(n, 1);
    backward = calloc(n, 1);
    stack = calloc(n, sizeof *stack);

    if (!forward || !backward || !stack) {
        free(forward);
        free(backward);
        free(stack);
        return;
    }

    if (copy_global_reads(f, forward, backward, stack)) {
        ir_func_recompute_uses(f);
    }

    if (copy_compared_global_reads(f, forward, backward, stack)) {
        ir_func_recompute_uses(f);
    }

    if (copy_branch_addresses(f, forward, stack)) {
        ir_func_recompute_uses(f);
    }

    split_stored_counter_uses(f, forward, backward, stack);
    sink_shared_values(f, forward, backward, stack);

    for (uint32_t bi = 0; bi < n; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;
            IrInst *use;

            if (inst->op != IR_LOAD || inst->result == IR_VAL_NONE ||
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                f->values[inst->result].use_count != 1u) {
                inst = next;
                continue;
            }

            use = find_single_use(f, inst->result);

            // Keep a masked byte next to its ROM subscript instead of saving it across another read
            if (block->loop_depth && inst->type == IR_U8 && use && use == inst->next &&
                use->op == IR_ZEXT && use->type == IR_U16 && f->values[use->result].use_count == 1u) {
                IrInst *mask = use->next;

                while (mask && !clobbers_memory(mask) && !ir_inst_uses_value(mask, use->result)) {
                    mask = mask->next;
                }

                IrInst *address = mask ? mask->next : NULL;

                if (mask && mask->op == IR_AND && mask != use->next &&
                    address && address->op == IR_PTR_ADD && address->addr_space == AS_ROM &&
                    address->op_count == 2u && address->ops[1] == mask->result) {
                    next = use->next;
                    ir_block_remove(block, inst);
                    ir_block_remove(block, use);
                    ir_block_insert_before(block, mask, inst);
                    ir_block_insert_before(block, mask, use);
                    inst = next;
                    continue;
                }
            }

            // Branch arguments and terminators keep their reads where they are
            if (!use || use->block_id == bi || ir_op_is_terminator(use->op) ||
                !f->blocks[use->block_id]->reachable ||
                !ir_block_dominates(f, bi, use->block_id)) {
                inst = next;
                continue;
            }

            // Stop a loop-invariant base at the guarded entry, before the first iteration
            if (inst->type == IR_PTR24 && use->op == IR_PTR_ADD &&
                use->ops[0] == inst->result && block->last->op == IR_COND_BR &&
                f->blocks[use->block_id]->loop_depth > block->loop_depth) {
                for (uint32_t i = 0; i < block->succ_count; ++i) {
                    IrBlock *entry = f->blocks[block->succs[i]];

                    if (entry->reachable && entry->pred_count == 1u && entry->last && entry->last->op == IR_BR &&
                        entry->loop_depth == block->loop_depth &&
                        ir_block_dominates(f, entry->id, use->block_id)) {
                        use = entry->first;
                        break;
                    }
                }
            }

            if (!path_is_clean(f, inst, use, forward, backward, stack)) {
                inst = next;
                continue;
            }

            ir_block_remove(block, inst);
            ir_block_insert_before(f->blocks[use->block_id], use, inst);
            inst->block_id = use->block_id;
            f->values[inst->result].def_block = use->block_id;
            inst = next;
        }
    }

    free(forward);
    free(backward);
    free(stack);
}
