// Live-range splitting around calls: a loop value that only meets a rarely taken call keeps its
// fast home (X or direct page) and is saved to a stack slot just around that call

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

// One value that is alive while a call runs
typedef struct {
    MirInst *call;
    MirBlock *block;
    uint32_t vreg;
} CallCrossing;

static void *split_xcalloc(size_t count, size_t size)
{
    void *p = calloc(count ? count : 1u, size);

    if (!p) {
        fputs("zicc: out of memory splitting call values\n", stderr);
        exit(EXIT_FAILURE);
    }

    return p;
}

static int bit_test(const uint32_t *bits, uint32_t idx)
{
    return (bits[idx >> 5] & (1u << (idx & 31u))) != 0;
}

static void bit_set(uint32_t *bits, uint32_t idx)
{
    bits[idx >> 5] |= (1u << (idx & 31u));
}

static void bit_clear(uint32_t *bits, uint32_t idx)
{
    bits[idx >> 5] &= ~(1u << (idx & 31u));
}

static uint32_t find_group(uint32_t *group, uint32_t v)
{
    while (group[v] != v) {
        group[v] = group[group[v]];
        v = group[v];
    }

    return v;
}

static int is_conditional_branch(const MirInst *inst)
{
    return mir_op_is_branch(inst->op) && inst->op != M65_BRA && inst->op != M65_BRL &&
           inst->op != M65_JMP;
}

static int splittable_vreg(const MirFunc *mf, uint32_t v, int conditional_call)
{
    const MirVReg *vr = &mf->vregs[v];

    if (vr->byte_width != 2u || vr->split_save || vr->reg_class == RC_PAIR32) {
        return 0;
    }

    // Save the words separately on the guarded path and reload into their original homes
    return conditional_call || (vr->reg_class != RC_DP_PTR &&
                                (v == 0u || mf->vregs[v - 1u].reg_class != RC_DP_PTR));
}

// The top block of the loop that a back edge repeats around this block
static int find_loop_head(const MirFunc *mf, uint32_t block, uint32_t *head)
{
    int found = 0;

    for (uint32_t bi = block; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t target;

            if (!mir_op_is_branch(inst->op) || inst->src.kind != MOP_LABEL) {
                continue;
            }

            target = inst->src.label_block;

            if (target <= block && target < mf->block_count &&
                mf->blocks[target]->loop_depth == mf->blocks[block]->loop_depth &&
                (!found || target < *head)) {
                *head = target;
                found = 1;
            }
        }
    }

    return found;
}

// Whether a block jumps back to the loop top
static int block_repeats_loop(const MirBlock *block, uint32_t head)
{
    for (const MirInst *inst = block->first; inst; inst = inst->next) {
        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block == head) {
            return 1;
        }
    }

    return 0;
}

// Whether one pass of the loop can skip this call
static int call_is_conditional(const MirFunc *mf, const MirBlock *block, const MirInst *call)
{
    uint32_t head;
    uint32_t depth = 0;
    uint8_t *seen;
    uint32_t *stack;
    int bypass = 0;

    if (!find_loop_head(mf, block->id, &head)) {
        return 0;
    }

    // A branch ahead of the call in its own block can jump over it
    for (const MirInst *inst = block->first; inst != call; inst = inst->next) {
        if (is_conditional_branch(inst) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block < mf->block_count &&
            mf->blocks[inst->src.label_block]->loop_depth >= block->loop_depth) {
            return 1;
        }
    }

    if (block->id == head || block_repeats_loop(block, head)) {
        return 0;
    }

    // Otherwise look for a way from the loop top back to the loop top that avoids this block
    seen = split_xcalloc(mf->block_count, sizeof *seen);
    stack = split_xcalloc(mf->block_count, sizeof *stack);
    seen[head] = 1;
    stack[depth++] = head;

    while (depth && !bypass) {
        const MirBlock *b = mf->blocks[stack[--depth]];

        if (block_repeats_loop(b, head)) {
            bypass = 1;
            break;
        }

        for (uint32_t si = 0; si < b->succ_count; ++si) {
            uint32_t next = b->succs[si];

            if (next != block->id && !seen[next] && mf->blocks[next]->loop_depth >= block->loop_depth) {
                seen[next] = 1;
                stack[depth++] = next;
            }
        }
    }

    free(seen);
    free(stack);
    return bypass;
}

// Whether the accumulator still carries a value (such as the return value) after this call
int mir_accumulator_live_after(const MirInst *call)
{
    for (const MirInst *inst = call->next; inst; inst = inst->next) {
        if ((inst->uses & MR_A) || (inst->op == MP_COPY && inst->src.kind == MOP_PHYS &&
                                    inst->src.phys == REG_A)) {
            return 1;
        }

        if (inst->defs & MR_A) {
            return 0;
        }

        if (mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op)) {
            return 1;
        }
    }

    return 1;
}

// Fill in which values are alive at the start of each block
static void compute_block_liveness(const MirFunc *mf, uint32_t words, uint32_t *live_in)
{
    uint32_t nb = mf->block_count;
    uint32_t *cur = split_xcalloc(words, sizeof *cur);
    int changed = 1;

    while (changed) {
        changed = 0;

        for (uint32_t bi = nb; bi > 0; --bi) {
            const MirBlock *b = mf->blocks[bi - 1u];
            int falls_through = !b->last || !mir_op_is_terminator(b->last->op);
            uint32_t *in = live_in + (size_t)(bi - 1u) * words;

            memset(cur, 0, words * sizeof *cur);

            if (falls_through && bi < nb) {
                memcpy(cur, live_in + (size_t)bi * words, words * sizeof *cur);
            }

            for (const MirInst *inst = b->last; inst; inst = inst->prev) {
                uint32_t vr;

                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                    inst->src.label_block < nb) {
                    const uint32_t *target = live_in + (size_t)inst->src.label_block * words;

                    for (uint32_t k = 0; k < words; ++k) {
                        cur[k] |= target[k];
                    }
                }

                if (mir_inst_writes_vreg(inst, &vr)) {
                    bit_clear(cur, vr);
                }

                if (mir_inst_reads_vreg(inst, &vr)) {
                    bit_set(cur, vr);
                }
            }

            for (uint32_t k = 0; k < words; ++k) {
                if (cur[k] != in[k]) {
                    in[k] = cur[k];
                    changed = 1;
                }
            }
        }
    }

    free(cur);
}

// Put the saves before a call and the reloads after it, keeping the accumulator intact when it is busy
static void wrap_call_with_saves(MirFunc *mf, MirBlock *block, MirInst *call, const uint32_t *vregs,
                                 const uint32_t *slots, uint32_t count)
{
    int save_a_before = (call->aux & MR_A) != 0u;
    int save_a_after = mir_accumulator_live_after(call);
    MirInst *anchor = call;

    // Reloads after the call
    if (save_a_after) {
        anchor = mir_inst_create(mf, M65_PHA, AM_IMP, MW_A16, mop_none());
        mir_block_insert_after(block, call, anchor);
    }

    for (uint32_t i = 0; i < count; ++i) {
        MirInst *copy = mir_inst_create(mf, MP_COPY, AM_IMP, MW_A16, mop_vreg(slots[i]));

        copy->dst = mop_vreg(vregs[i]);
        mir_block_insert_after(block, anchor, copy);
        anchor = copy;
    }

    if (save_a_after) {
        mir_block_insert_after(block, anchor, mir_inst_create(mf, M65_PLA, AM_IMP, MW_A16, mop_none()));
    }

    // Saves before the call
    if (save_a_before) {
        mir_block_insert_before(block, call, mir_inst_create(mf, M65_PHA, AM_IMP, MW_A16, mop_none()));
    }

    for (uint32_t i = 0; i < count; ++i) {
        MirInst *copy = mir_inst_create(mf, MP_COPY, AM_IMP, MW_A16, mop_vreg(vregs[i]));

        copy->dst = mop_vreg(slots[i]);
        mir_block_insert_before(block, call, copy);
    }

    if (save_a_before) {
        mir_block_insert_before(block, call, mir_inst_create(mf, M65_PLA, AM_IMP, MW_A16, mop_none()));
    }
}

static int is_call_inst(const MirInst *inst)
{
    return inst->op == MP_CALL || inst->op == MP_TAILCALL || inst->op == M65_JSR || inst->op == M65_JSL ||
           (inst->op == M65_JML && inst->mode == AM_IND_LONG);
}

// The call a save copy sits in front of (or a reload copy sits behind), skipping its neighbours
static MirInst *wrapped_call(MirInst *copy, int forward)
{
    MirInst *inst = forward ? copy->next : copy->prev;

    while (inst && (inst->op == MP_COPY || inst->op == M65_PHA || inst->op == M65_PLA)) {
        inst = forward ? inst->next : inst->prev;
    }

    return inst && is_call_inst(inst) ? inst : NULL;
}

// Remove a push right next to a pull when nothing is left between them
static int drop_empty_accumulator_save(MirBlock *block, MirInst *push)
{
    MirInst *pull;

    if (!push || push->op != M65_PHA || !push->next || push->next->op != M65_PLA) {
        return 0;
    }

    pull = push->next;
    mir_block_remove(block, push);
    mir_block_remove(block, pull);
    return 1;
}

// The save slot is not needed when the value's own home survives the call: Y, which callees
// keep, a DP word the call leaves alone, or the slot itself
static int home_survives_call(const MirVReg *home, const MirVReg *src, const MirVReg *dst,
                              const MirInst *call)
{
    uint32_t lost = call->defs | call->clobbers;

    if (src->tier == dst->tier && src->loc == dst->loc) {
        return 1;
    }

    if (home->tier == TIER_PHYS && home->loc == REG_Y) {
        return !(lost & MR_Y);
    }

    return home->tier == TIER_DP && !(lost & mir_dp_bit(home->loc));
}

void mir_drop_saves_kept_at_home(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;

        while (inst) {
            MirInst *next = inst->next;
            const MirVReg *dst;
            const MirVReg *src;
            MirInst *call;
            int is_save;

            if (inst->op != MP_COPY || inst->dst.kind != MOP_VREG || inst->src.kind != MOP_VREG) {
                inst = next;
                continue;
            }

            dst = &mf->vregs[inst->dst.vreg];
            src = &mf->vregs[inst->src.vreg];
            is_save = dst->split_save && !src->split_save;

            if (!is_save && !(src->split_save && !dst->split_save)) {
                inst = next;
                continue;
            }

            call = wrapped_call(inst, is_save);

            if (!call) {
                inst = next;
                continue;
            }

            if (!home_survives_call(is_save ? src : dst, src, dst, call)) {
                inst = next;
                continue;
            }

            mir_block_remove(b, inst);

            // The accumulator guard around the copies is empty once the last copy goes, and the
            // walk then resumes past whatever was removed
            if (is_save) {
                inst = drop_empty_accumulator_save(b, call->prev ? call->prev->prev : NULL) ? call : next;
            } else {
                drop_empty_accumulator_save(b, call->next);
                inst = call->next;
            }
        }
    }
}

void mir_split_cold_call_values(MirFunc *mf)
{
    uint32_t nv = mf->vreg_count;
    uint32_t nb = mf->block_count;
    uint32_t words = (nv + 31u) / 32u;
    uint32_t *live_in = split_xcalloc((size_t)nb * words, sizeof *live_in);
    uint32_t *live = split_xcalloc(words, sizeof *live);
    uint32_t *weight = split_xcalloc(nv, sizeof *weight);
    uint32_t *cost = split_xcalloc(nv, sizeof *cost);
    uint32_t *save_slot = split_xcalloc(nv, sizeof *save_slot);
    uint8_t *blocked = split_xcalloc(nv, sizeof *blocked);
    uint8_t *loop_index = split_xcalloc(nv, sizeof *loop_index); // a loop reads it through X
    uint32_t *group = split_xcalloc(nv, sizeof *group); // values joined by copies share one decision
    CallCrossing *crossings = NULL;
    uint32_t crossing_count = 0;
    uint32_t crossing_cap = 0;
    int any_loop = 0;

    for (uint32_t bi = 0; bi < nb && !any_loop; ++bi) {
        any_loop = mf->blocks[bi]->loop_depth > 0u;
    }

    if (!any_loop || nv <= 1u) {
        goto done;
    }

    mir_func_rebuild_cfg(mf);
    compute_block_liveness(mf, words, live_in);

    for (uint32_t v = 0; v < nv; ++v) {
        group[v] = v;
    }

    // Phi copies split one variable into several values, so judge them together
    for (uint32_t bi = 0; bi < nb; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == MP_COPY && inst->dst.kind == MOP_VREG && inst->src.kind == MOP_VREG) {
                group[find_group(group, inst->dst.vreg)] = find_group(group, inst->src.vreg);
            }
        }
    }

    // Loop-weighted access counts, the same 10^depth scale the allocator uses
    for (uint32_t bi = 0; bi < nb; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        uint32_t w = 1u;

        for (uint32_t d = 0; d < b->loop_depth && d < 4u; ++d) {
            w *= 10u;
        }

        for (const MirInst *inst = b->first; inst; inst = inst->next) {
            uint32_t vr;

            if (mir_inst_reads_vreg(inst, &vr)) {
                weight[find_group(group, vr)] += w;

                if (b->loop_depth && inst->op == MP_COPY && inst->dst.kind == MOP_PHYS &&
                    inst->dst.phys == REG_X) {
                    loop_index[find_group(group, vr)] = 1;
                }
            }

            if (mir_inst_writes_vreg(inst, &vr)) {
                weight[find_group(group, vr)] += w;
            }
        }
    }

    // Walk each block backward to see which values are alive across each call
    for (uint32_t bi = 0; bi < nb; ++bi) {
        MirBlock *b = mf->blocks[bi];
        int falls_through = !b->last || !mir_op_is_terminator(b->last->op);
        uint32_t base = 1u;

        for (uint32_t d = 0; d < b->loop_depth && d < 4u; ++d) {
            base *= 10u;
        }

        memset(live, 0, words * sizeof *live);

        if (falls_through && bi + 1u < nb) {
            memcpy(live, live_in + (size_t)(bi + 1u) * words, words * sizeof *live);
        }

        for (MirInst *inst = b->last; inst; inst = inst->prev) {
            uint32_t vr;
            int direct_call = inst->op == MP_CALL && (inst->aux & 0x100u);
            int unknown_dp = (inst->clobbers & MR_ALL_DP) == MR_ALL_DP;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block < nb) {
                const uint32_t *target = live_in + (size_t)inst->src.label_block * words;

                for (uint32_t k = 0; k < words; ++k) {
                    live[k] |= target[k];
                }
            }

            if ((inst->op == MP_CALL || inst->op == MP_TAILCALL || inst->op == M65_JSR ||
                 inst->op == M65_JSL || (inst->op == M65_JML && inst->mode == AM_IND_LONG)) &&
                (unknown_dp || !direct_call || !b->loop_depth) &&
                (inst->op != MP_CALL || !mir_helper_dp_clobbers(inst->src.sym, NULL))) {
                // A call outside a loop is rare next to the loop it feeds, and one inside costs
                // nothing extra when only some passes reach it
                int conditional_call = b->loop_depth && direct_call && call_is_conditional(mf, b, inst);
                uint32_t call_cost = base;

                if (conditional_call) {
                    call_cost = (base + 3u) / 4u;
                }

                for (uint32_t v = 1; v < nv; ++v) {
                    if (!bit_test(live, v)) {
                        continue;
                    }

                    // A call that leaves some DP words alone only needs a split for a loop index,
                    // which X holds faster than any home that survives the call
                    if (!unknown_dp && direct_call && !loop_index[find_group(group, v)]) {
                        continue;
                    }

                    if (!direct_call || !splittable_vreg(mf, v, conditional_call)) {
                        blocked[find_group(group, v)] = 1;
                        continue;
                    }

                    if (crossing_count == crossing_cap) {
                        crossing_cap = crossing_cap ? crossing_cap * 2u : 16u;
                        crossings = realloc(crossings, crossing_cap * sizeof *crossings);

                        if (!crossings) {
                            fputs("zicc: out of memory splitting call values\n", stderr);
                            exit(EXIT_FAILURE);
                        }
                    }

                    crossings[crossing_count].call = inst;
                    crossings[crossing_count].block = b;
                    crossings[crossing_count].vreg = v;
                    ++crossing_count;
                    cost[find_group(group, v)] += call_cost;
                }
            }

            if (mir_inst_writes_vreg(inst, &vr)) {
                bit_clear(live, vr);
            }

            if (mir_inst_reads_vreg(inst, &vr)) {
                bit_set(live, vr);
            }
        }
    }

    // A save and a reload cost about nine accesses of the stack slot they replace
    for (uint32_t ci = 0; ci < crossing_count;) {
        MirInst *call = crossings[ci].call;
        MirBlock *block = crossings[ci].block;
        uint32_t vregs[32];
        uint32_t slots[32];
        uint32_t count = 0;

        // Crossings of one call sit side by side
        for (; ci < crossing_count && crossings[ci].call == call; ++ci) {
            uint32_t v = crossings[ci].vreg;
            uint32_t g = find_group(group, v);

            if (blocked[g] || weight[g] < cost[g] * 9u || count == 32u) {
                continue;
            }

            if (!save_slot[v]) {
                save_slot[v] = mir_func_add_vreg(mf, RC_DP_WORD, 2u, 0);
                mf->vregs[save_slot[v]].split_save = 1;
            }

            vregs[count] = v;
            slots[count++] = save_slot[v];
        }

        if (count) {
            wrap_call_with_saves(mf, block, call, vregs, slots, count);
        }
    }

done:
    free(crossings);
    free(live_in);
    free(live);
    free(weight);
    free(cost);
    free(save_slot);
    free(blocked);
    free(loop_index);
    free(group);
}
