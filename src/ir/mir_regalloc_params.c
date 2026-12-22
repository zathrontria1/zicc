// An incoming one-word stack argument that has to live in memory can stay where the caller put it
// instead of being copied into a new frame slot

#include "ir_backend.h"
#include <stdlib.h>

// Reads that leave the slot alone
static int op_only_reads_stack(MirOp op)
{
    return op == M65_LDA || op == M65_LDX || op == M65_LDY || op == M65_CMP || op == M65_CPX ||
           op == M65_CPY || op == M65_ADC || op == M65_SBC || op == M65_AND || op == M65_ORA ||
           op == M65_EOR || op == M65_BIT;
}

// Find values whose only definition is a copy of an incoming stack word, with the slot never changed
// home_slot gets the slot id plus one, and home_store the store that makes the copy
void mir_find_param_homes(const MirFunc *mf, uint32_t *home_slot, MirInst **home_store)
{
    uint32_t nv = mf->vreg_count;
    uint32_t *defs = calloc(nv ? nv : 1u, sizeof *defs);
    uint8_t *slot_bad = calloc(mf->slot_count ? mf->slot_count : 1u, 1);
    uint32_t *slot_loads = calloc(mf->slot_count ? mf->slot_count : 1u, sizeof *slot_loads);

    if (!defs || !slot_bad || !slot_loads) {
        fputs("zicc: out of memory finding parameter homes\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t vr;

            if (mir_inst_writes_vreg(inst, &vr)) {
                ++defs[vr];
            }

            // Anything but a plain word read could change the argument or hand out its address
            if (inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id < mf->slot_count &&
                (!op_only_reads_stack(inst->op) || inst->mode != AM_STACK)) {
                slot_bad[inst->src.slot_id] = 1;
            }

            if (inst->dst.kind == MOP_STACK_SLOT && inst->dst.slot_id < mf->slot_count) {
                slot_bad[inst->dst.slot_id] = 1;
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (MirInst *load = mf->blocks[bi]->first; load; load = load->next) {
            MirInst *store = load->next;
            const MirStackSlot *slot;
            uint32_t sid;

            if (load->op != M65_LDA || load->mode != AM_STACK || load->src.kind != MOP_STACK_SLOT ||
                load->src.offset != 0 || !store || store->op != M65_STA || store->src.kind != MOP_VREG) {
                continue;
            }

            sid = load->src.slot_id;
            slot = &mf->slots[sid];

            if (sid >= mf->slot_count || !slot->is_param || slot->size != 2u || slot->addr_taken) {
                continue;
            }

            ++slot_loads[sid];

            if (defs[store->src.vreg] == 1u) {
                home_slot[store->src.vreg] = sid + 1u;
                home_store[store->src.vreg] = store;
            }
        }
    }

    // A slot read into two values, or touched by anything unusual, keeps the plain copy
    for (uint32_t v = 1; v < nv; ++v) {
        if (home_slot[v] && (slot_bad[home_slot[v] - 1u] || slot_loads[home_slot[v] - 1u] != 1u)) {
            home_slot[v] = 0;
            home_store[v] = NULL;
        }
    }

    free(defs);
    free(slot_bad);
    free(slot_loads);
}

#define FLOW_ENTRY 64u

// Find where control can go from a block, in the order its branches are written. Returns 0 once
// index passes the last way out
static int find_successor(const MirFunc *mf, uint32_t block_index, uint32_t index, uint32_t *target)
{
    for (const MirInst *inst = mf->blocks[block_index]->first; inst; inst = inst->next) {
        if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X && inst->src.kind == MOP_IMM &&
            (uint32_t)inst->src.imm < mf->jump_table_count) {
            const MirJumpTable *table = &mf->jump_tables[inst->src.imm];

            if (index >= table->count) {
                return 0;
            }

            *target = table->targets[index]->id;
            return 1;
        }

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block < mf->block_count) {
            int always = inst->op == M65_BRA || inst->op == M65_BRL || inst->op == M65_JMP;

            if (!index) {
                *target = inst->src.label_block;
                return 1;
            }

            if (always) {
                return 0;
            }

            --index;
        }

        if (mir_op_is_terminator(inst->op)) {
            return 0;
        }
    }

    *target = block_index + 1u;
    return !index && *target < mf->block_count;
}

// List the reachable blocks so that each one comes after every block leading to it, apart from the
// jumps back to a loop's start. Block numbers do not follow that order, because blocks made for a loop
// entry or a branch's copies come last. Returns the number of blocks and their places in the list
static uint32_t order_blocks_by_flow(const MirFunc *mf, uint32_t *order, uint32_t *place)
{
    uint32_t nb = mf->block_count;
    uint32_t *stack = calloc(nb, sizeof *stack);
    uint32_t *next = calloc(nb, sizeof *next);
    uint8_t *seen = calloc(nb, 1);
    uint32_t depth = 1;
    uint32_t first = nb;

    if (!stack || !next || !seen) {
        fputs("zicc: out of memory ordering blocks\n", stderr);
        exit(EXIT_FAILURE);
    }

    seen[0] = 1;

    while (depth) {
        uint32_t block = stack[depth - 1u];
        uint32_t target;

        if (!find_successor(mf, block, next[block]++, &target)) {
            order[--first] = block;
            place[block] = first;
            --depth;
        } else if (!seen[target]) {
            seen[target] = 1;
            stack[depth++] = target;
        }
    }

    free(stack);
    free(next);
    free(seen);

    return first;
}

// Guess how often each block runs, where a block that every call reaches scores FLOW_ENTRY times its
// loop weight. The sides of a branch get equal parts of the flow. The caller frees the result
uint32_t *mir_estimate_frequency(const MirFunc *mf)
{
    uint32_t nb = mf->block_count;
    uint32_t *flow = calloc(nb ? nb : 1u, sizeof *flow);
    uint32_t *order = calloc(nb ? nb : 1u, sizeof *order);
    uint32_t *place = calloc(nb ? nb : 1u, sizeof *place);

    if (!flow || !order || !place) {
        fputs("zicc: out of memory estimating block frequency\n", stderr);
        exit(EXIT_FAILURE);
    }

    if (nb) {
        flow[0] = FLOW_ENTRY;

        for (uint32_t oi = order_blocks_by_flow(mf, order, place); oi < nb; ++oi) {
            const MirBlock *block = mf->blocks[order[oi]];
            uint32_t staying = 0;
            uint32_t target;

            for (uint32_t i = 0; find_successor(mf, order[oi], i, &target); ++i) {
                staying += mf->blocks[target]->loop_depth >= block->loop_depth;
            }

            for (uint32_t i = 0; find_successor(mf, order[oi], i, &target); ++i) {
                // Every pass around a loop leaves it in the end, so an exit keeps the whole flow
                int leaves_loop = mf->blocks[target]->loop_depth < block->loop_depth;

                // The loop weight already covers a jump back to the start
                if (place[target] > oi) {
                    flow[target] += leaves_loop ? flow[order[oi]] : flow[order[oi]] / staying;
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < nb; ++bi) {
        uint32_t entered = flow[bi] > FLOW_ENTRY ? FLOW_ENTRY : flow[bi] ? flow[bi] : 1u;

        flow[bi] = entered * mir_block_weight(mf->blocks[bi]);
    }

    free(order);
    free(place);

    return flow;
}

// Extra cycles one read costs when the value sits in a stack slot instead of a direct page word
static uint32_t slot_read_penalty(const MirInst *inst)
{
    // An index register cannot load a stack slot, so the read becomes LDA then TAX or TAY
    if (inst->op == MP_COPY && inst->dst.kind == MOP_PHYS &&
        (inst->dst.phys == REG_X || inst->dst.phys == REG_Y)) {
        return 3u;
    }

    // A direct page word can be pushed with PEI
    if (inst->op == M65_LDA && inst->next && inst->next->op == M65_PHA) {
        return 3u;
    }

    return 1u;
}

// Storing a zero takes one STZ in direct page, but LDA and STA in a stack slot
static uint32_t slot_write_penalty(const MirInst *inst)
{
    int copies_zero = inst->op == MP_COPY && inst->src.kind == MOP_IMM && !inst->src.sym && !inst->src.imm;
    int stores_zero = inst->op == M65_STA && inst->prev && inst->prev->op == M65_LDA &&
                      inst->prev->mode == AM_IMM && !inst->prev->src.sym && !inst->prev->src.imm;

    return copies_zero || stores_zero ? 4u : 1u;
}

// Extra cycles each value costs in a stack slot instead of a direct page word, scaled by how often each
// access runs. The caller frees the result
uint32_t *mir_count_slot_penalty(const MirFunc *mf, const uint32_t *frequency)
{
    uint32_t *penalty = calloc(mf->vreg_count ? mf->vreg_count : 1u, sizeof *penalty);

    if (!penalty) {
        fputs("zicc: out of memory weighing stack homes\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t vr;

            if (mir_inst_reads_vreg(inst, &vr)) {
                penalty[vr] += frequency[bi] * slot_read_penalty(inst);
            }

            if (mir_inst_writes_vreg(inst, &vr)) {
                penalty[vr] += frequency[bi] * slot_write_penalty(inst);
            }
        }
    }

    return penalty;
}

// Mark arguments that cost no more to read in their incoming slot than to copy to direct page first
void mir_prefer_param_slots(const MirFunc *mf, const uint32_t *home_slot, MirInst *const *home_store,
                            uint8_t *prefer_slot)
{
    uint32_t nv = mf->vreg_count;
    uint32_t *penalty = calloc(nv ? nv : 1u, sizeof *penalty);
    uint32_t *copy_cost = calloc(nv ? nv : 1u, sizeof *copy_cost);
    uint32_t *frequency = mir_estimate_frequency(mf);

    if (!penalty || !copy_cost) {
        fputs("zicc: out of memory weighing parameter homes\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *block = mf->blocks[bi];
        uint32_t weight = frequency[bi];

        for (const MirInst *inst = block->first; inst; inst = inst->next) {
            uint32_t vr;

            if (mir_inst_reads_vreg(inst, &vr) && home_slot[vr]) {
                penalty[vr] += weight * slot_read_penalty(inst);
            }

            // The copy is a store, plus a load when nothing else needs the accumulator
            if (mir_inst_writes_vreg(inst, &vr) && home_slot[vr] && home_store[vr] == inst) {
                copy_cost[vr] = weight * (mir_accumulator_live_after(inst) ? 4u : 9u);
            }
        }
    }

    for (uint32_t v = 1; v < nv; ++v) {
        prefer_slot[v] = home_slot[v] && penalty[v] <= copy_cost[v];
    }

    free(penalty);
    free(copy_cost);
    free(frequency);
}

// The value now reads the argument slot directly, so its copy is not needed
void mir_drop_param_home_copy(MirFunc *mf, MirInst *store)
{
    MirInst *load = store->prev;
    int accumulator_needed = mir_accumulator_live_after(store);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *inst = block->first; inst; inst = inst->next) {
            if (inst != store) {
                continue;
            }

            mir_block_remove(block, store);

            if (!accumulator_needed && load) {
                mir_block_remove(block, load);
            }

            return;
        }
    }
}
