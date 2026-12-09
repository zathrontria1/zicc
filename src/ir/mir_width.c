// Global CFG-minimal accumulator width placement (inserts minimal sep #$20 / rep #$20)

#include "ir_backend.h"
#include <stdlib.h>

static int uses_fixed_index_width(MirOp op)
{
    switch (op) {
    case M65_LDX:
    case M65_LDY:
    case M65_STX:
    case M65_STY:
    case M65_CPX:
    case M65_CPY:
    case M65_INX:
    case M65_INY:
    case M65_DEX:
    case M65_DEY:
    case M65_TXY:
    case M65_TYX:
    case M65_PHX:
    case M65_PHY:
    case M65_PLX:
    case M65_PLY:
        return 1;
    default:
        return 0;
    }
}

static int inst_needs_m16_abi(const MirInst *inst)
{
    return inst->op == M65_RTS || inst->op == M65_RTL || inst->op == M65_RTI ||
           inst->op == MP_CALL || inst->op == MP_TAILCALL ||
           inst->op == M65_JSR || inst->op == M65_JSL || inst->op == M65_JML;
}

static void insert_width_switch_before(MirFunc *mf, MirBlock *b, MirInst *pos, int to_m8)
{
    MirInst *sw = mir_inst_create(mf, to_m8 ? M65_SEP : M65_REP, AM_IMM,
                                  to_m8 ? MW_SET_A8 : MW_SET_A16, mop_imm(0x20));

    mir_block_insert_before(b, pos, sw);
}

static void append_width_switch(MirFunc *mf, MirBlock *b, int to_m8)
{
    MirInst *sw = mir_inst_create(mf, to_m8 ? M65_SEP : M65_REP, AM_IMM,
                                  to_m8 ? MW_SET_A8 : MW_SET_A16, mop_imm(0x20));

    mir_block_append(b, sw);
}

static int inst_is_width_switch(const MirInst *inst, int *out_to_m8)
{
    if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
        *out_to_m8 = 1;
        return 1;
    }

    if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
        *out_to_m8 = 0;
        return 1;
    }

    return 0;
}

// Compute width at each outgoing edge of block b given entry_m8[b->id]
static void accumulate_edge_widths(const MirFunc *mf, uint32_t orig_n, const uint8_t *entry_m8,
                                   uint32_t *m8_score, uint32_t *m16_score, uint32_t *m8_edges)
{
    uint32_t bi;

    for (bi = 0; bi < orig_n; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        const MirInst *inst;
        int cur = entry_m8[bi] ? 1 : 0;
        int falls_through = 1;
        uint32_t pw = 1u;
        uint32_t d;

        for (d = 0; d < b->loop_depth && d < 3u; ++d) {
            pw *= 10u;
        }

        for (inst = b->first; inst; inst = inst->next) {
            int sw_m8 = 0;

            if (inst_is_width_switch(inst, &sw_m8)) {
                cur = sw_m8;
                continue;
            }

            if (inst->width_req == MW_A8) {
                cur = 1;
            } else if (inst->width_req == MW_A16 || inst_needs_m16_abi(inst)) {
                cur = 0;
            }

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < orig_n) {
                uint32_t tid = inst->src.label_block;

                if (cur) {
                    m8_score[tid] += pw;
                    ++m8_edges[tid];
                } else {
                    m16_score[tid] += pw;
                }
            }

            if (mir_op_is_terminator(inst->op)) {
                falls_through = 0;
            }
        }

        if (falls_through && bi + 1u < orig_n) {
            if (cur) {
                m8_score[bi + 1u] += pw;
                ++m8_edges[bi + 1u];
            } else {
                m16_score[bi + 1u] += pw;
            }
        }
    }
}

// Check whether fallthrough after a conditional branch immediately switches to want_m8
static int fallthrough_wants_width(uint32_t bi, uint32_t orig_n,
                                   const MirInst *after, const uint8_t *entry_m8, int want_m8,
                                   MirInst **out_dup_switch)
{
    const MirInst *scan = after;

    *out_dup_switch = NULL;

    while (scan) {
        int sw_m8 = 0;

        if (inst_is_width_switch(scan, &sw_m8)) {
            if (sw_m8 == want_m8) {
                *out_dup_switch = (MirInst *)scan;
                return 1;
            }

            return 0;
        }

        if (scan->width_req == MW_A8) {
            return want_m8 == 1;
        }

        if (scan->width_req == MW_A16 || inst_needs_m16_abi(scan)) {
            return want_m8 == 0;
        }

        if (mir_op_is_branch(scan->op) && scan->src.kind == MOP_LABEL &&
            scan->src.label_block < orig_n) {
            if (entry_m8[scan->src.label_block] != (uint8_t)want_m8) {
                return 0;
            }

            if (mir_op_is_terminator(scan->op)) {
                return 1;
            }

            // A conditional jump also has a fallthrough path that needs the same width
            scan = scan->next;
            continue;
        }

        if (mir_op_is_terminator(scan->op)) {
            return 0;
        }

        scan = scan->next;
    }

    if (bi + 1u < orig_n) {
        return entry_m8[bi + 1u] == (uint8_t)want_m8;
    }

    return 0;
}

enum { WIDTH_BYTE_LOOP = 2 };

// A byte loop can enter byte mode once when no iteration needs word mode
static void prefer_byte_loop(const MirFunc *mf, uint32_t start, uint32_t end, const MirInst *backedge,
                             const uint8_t *pinned, int8_t *first_req)
{
    uint32_t bi;
    int has_byte = 0;

    if (!start || start > end || !mf->blocks[start]->loop_depth) {
        return;
    }

    for (bi = start; bi <= end; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        const MirInst *inst;

        if (pinned[bi] || b->loop_depth < mf->blocks[start]->loop_depth) {
            return;
        }

        for (inst = b->first; inst && inst != backedge; inst = inst->next) {
            int byte_mode;

            if (inst_is_width_switch(inst, &byte_mode) && !byte_mode) {
                return;
            }

            // A conditional call can switch to word mode only on the path that takes it
            if (inst->op == MP_CALL && inst->prev && mir_op_is_branch(inst->prev->op) &&
                !mir_op_is_terminator(inst->prev->op) && inst->prev->src.kind == MOP_LABEL &&
                inst->prev->src.label_block == bi + 1u && bi < end && !inst->next) {
                continue;
            }

            if (inst->width_req == MW_A16 || inst_needs_m16_abi(inst) || inst->op == MP_RAW) {
                return;
            }

            has_byte |= inst->width_req == MW_A8;
        }
    }

    if (has_byte) {
        for (bi = start; bi <= end; ++bi) {
            first_req[bi] = WIDTH_BYTE_LOOP;
        }
    }
}

void mir_width_place(MirFunc *mf)
{
    uint32_t orig_n;
    uint32_t bi;
    int8_t *first_req; // -1 = none/MW_ANY, 0 = M16, 1 = M8
    int8_t *last_req; // -1 = none/MW_ANY, 0 = M16, 1 = M8
    uint8_t *entry_m8;
    uint8_t *exit_m8;
    uint8_t *pea_pinned;
    uint32_t *m8_score;
    uint32_t *m16_score;
    uint32_t *m8_edges;
    int changed = 1;

    if (!mf || mf->block_count == 0) {
        if (mf) {
            mf->width_placed = 1;
        }

        return;
    }

    mir_func_rebuild_cfg(mf);
    orig_n = mf->block_count;
    first_req = calloc(orig_n, sizeof *first_req);
    last_req = calloc(orig_n, sizeof *last_req);
    entry_m8 = calloc(orig_n, sizeof *entry_m8);
    exit_m8 = calloc(orig_n, sizeof *exit_m8);
    pea_pinned = calloc(orig_n, sizeof *pea_pinned);
    m8_score = calloc(orig_n, sizeof *m8_score);
    m16_score = calloc(orig_n, sizeof *m16_score);
    m8_edges = calloc(orig_n, sizeof *m8_edges);

    if (!first_req || !last_req || !entry_m8 || !exit_m8 || !pea_pinned ||
        !m8_score || !m16_score || !m8_edges) {
        fputs("zicc: out of memory in mir_width_place\n", stderr);
        exit(EXIT_FAILURE);
    }

    pea_pinned[0] = 1;

    // Summarize each block's first (pre-branch) and last width requirement
    for (bi = 0; bi < orig_n; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        MirInst *inst;
        int seen_branch = 0;

        first_req[bi] = -1;
        last_req[bi] = -1;

        for (inst = b->first; inst; inst = inst->next) {
            int8_t req = -1;

            // XBA swaps both bytes and sets flags from the new low byte in either mode
            if (inst->op == M65_XBA || uses_fixed_index_width(inst->op)) {
                inst->width_req = MW_ANY;
            }

            if (inst->op == M65_PEA && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < orig_n) {
                pea_pinned[inst->src.label_block] = 1;
            }

            if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                req = 1;
            } else if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                req = 0;
            } else if (inst->width_req == MW_A8) {
                req = 1;
            } else if (inst->width_req == MW_A16 || inst_needs_m16_abi(inst)) {
                req = 0;
            }

            if (req != -1) {
                if (first_req[bi] == -1 && !seen_branch) {
                    first_req[bi] = req;
                }

                last_req[bi] = req;
            }

            if (mir_op_is_branch(inst->op)) {
                seen_branch = 1;
            }
        }

        exit_m8[bi] = (last_req[bi] == 1) ? 1u : 0u;
    }

    for (bi = 0; bi < orig_n; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block <= bi) {
                prefer_byte_loop(mf, inst->src.label_block, bi, inst, pea_pinned, first_req);
            }
        }
    }

    // Choose global block entry widths using exact per-edge width states
    while (changed) {
        changed = 0;

        for (bi = 0; bi < orig_n; ++bi) {
            m8_score[bi] = 0;
            m16_score[bi] = 0;
            m8_edges[bi] = 0;
        }

        accumulate_edge_widths(mf, orig_n, entry_m8, m8_score, m16_score, m8_edges);

        for (bi = 1; bi < orig_n; ++bi) {
            const MirBlock *b = mf->blocks[bi];
            uint8_t want = 0;
            uint8_t next_exit;

            if (pea_pinned[bi] || b->pred_count == 0) {
                continue;
            }

            if (first_req[bi] == WIDTH_BYTE_LOOP) {
                want = 1;
            } else if (first_req[bi] == 0) {
                const MirInst *first = b->first;
                const MirInst *second = first ? first->next : NULL;
                const MirInst *third = second ? second->next : NULL;
                // A counter step may clear carry before or after copying the index into A
                const MirInst *copy = first && first->op == M65_CLC ? second : first;
                const MirInst *carry = first && first->op == M65_CLC ? first : second;
                int clears_carry = copy && copy->width_req == MW_A16 &&
                                   (copy->op == M65_TXA || copy->op == M65_TYA) &&
                                   carry && carry->op == M65_CLC && third && third->op == M65_ADC;

                // Put the REP where it can serve several edges or clear carry for the first add
                want = m8_score[bi] > 0 && m16_score[bi] == 0 &&
                       (m8_edges[bi] > 1u || clears_carry);
            } else if (first_req[bi] == 1) {
                // Any M8 incoming edge benefits from entering M8 directly (M16 fallthrough pays sep either way)
                want = (m8_score[bi] > 0) ? 1u : 0u;
            } else {
                // A loop latch with no width requirement can favor its more frequent incoming mode
                want = m8_score[bi] > 0 &&
                       (m16_score[bi] == 0 || (b->loop_depth && last_req[bi] == -1 &&
                                               m8_score[bi] > m16_score[bi]));
            }

            next_exit = (last_req[bi] != -1) ? (uint8_t)last_req[bi] : want;

            if (want != entry_m8[bi] || next_exit != exit_m8[bi]) {
                entry_m8[bi] = want;
                exit_m8[bi] = next_exit;
                changed = 1;
            }
        }
    }

    // Phase 1: insert intra-block sep/rep transitions starting from entry_m8[bi]
    for (bi = 0; bi < orig_n; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;
        int cur_m8 = entry_m8[bi];

        b->entry_m8 = entry_m8[bi];

        while (inst) {
            MirInst *next = inst->next;

            if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                if (cur_m8) {
                    mir_block_remove(b, inst);
                } else {
                    cur_m8 = 1;
                }

                inst = next;
                continue;
            }

            if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                if (!cur_m8) {
                    mir_block_remove(b, inst);
                } else {
                    cur_m8 = 0;
                }

                inst = next;
                continue;
            }

            if (inst->width_req == MW_A8 && !cur_m8) {
                insert_width_switch_before(mf, b, inst, 1);
                cur_m8 = 1;
            } else if ((inst->width_req == MW_A16 || inst_needs_m16_abi(inst)) && cur_m8) {
                insert_width_switch_before(mf, b, inst, 0);
                cur_m8 = 0;
            }

            inst = next;
        }

        b->exit_m8 = (uint8_t)cur_m8;
    }

    // Phase 2: reconcile EVERY branch and fallthrough edge using exact cur_m8 at that instruction
    for (bi = 0; bi < orig_n; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;
        int cur_m8 = b->entry_m8 ? 1 : 0;
        int falls_through = 1;

        while (inst) {
            MirInst *next = inst->next;

            if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                if (cur_m8) {
                    mir_block_remove(b, inst);
                } else {
                    cur_m8 = 1;
                }

                inst = next;
                continue;
            }

            if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                if (!cur_m8) {
                    mir_block_remove(b, inst);
                } else {
                    cur_m8 = 0;
                }

                inst = next;
                continue;
            }

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < orig_n) {
                uint32_t target = inst->src.label_block;

                if (entry_m8[target] != cur_m8) {
                    MirInst *dup_sw = NULL;

                    if (inst->op == M65_BRA && next == NULL) {
                        insert_width_switch_before(mf, b, inst, entry_m8[target]);
                        cur_m8 = entry_m8[target];
                    } else if (inst->op != M65_BRA &&
                               fallthrough_wants_width(bi, orig_n, next, entry_m8,
                                                       entry_m8[target], &dup_sw)) {
                        // sep/rep #$20 preserve N, Z, C, V flags; hoist switch before cond branch
                        insert_width_switch_before(mf, b, inst, entry_m8[target]);
                        cur_m8 = entry_m8[target];

                        if (dup_sw) {
                            if (dup_sw == next) {
                                next = dup_sw->next;
                            }

                            mir_block_remove(b, dup_sw);
                        }
                    } else {
                        MirBlock *edge = mir_func_add_block(mf, "w_edge");

                        edge->entry_m8 = (uint8_t)cur_m8;
                        append_width_switch(mf, edge, entry_m8[target]);
                        edge->exit_m8 = entry_m8[target];
                        mir_emit(mf, edge, M65_BRA, AM_REL, MW_ANY, mop_label(target));
                        inst->src.label_block = edge->id;
                    }
                }
            }

            if (mir_op_is_terminator(inst->op)) {
                falls_through = 0;
            }

            inst = next;
        }

        if (falls_through && bi + 1u < orig_n && entry_m8[bi + 1u] != cur_m8) {
            append_width_switch(mf, b, entry_m8[bi + 1u]);
            cur_m8 = entry_m8[bi + 1u];
        }

        b->exit_m8 = (uint8_t)cur_m8;
    }

    free(first_req);
    free(last_req);
    free(entry_m8);
    free(exit_m8);
    free(pea_pinned);
    free(m8_score);
    free(m16_score);
    free(m8_edges);

    // Move each w_edge block immediately before its target so it falls through with zero jmp
    if (mf->block_count > orig_n) {
        uint32_t total = mf->block_count;
        MirBlock **placed = calloc(total, sizeof *placed);
        uint32_t *old_to_new = calloc(total, sizeof *old_to_new);
        uint8_t *emitted = calloc(total, sizeof *emitted);

        if (placed && old_to_new && emitted) {
            uint32_t out_n = 0;

            for (bi = 0; bi < orig_n; ++bi) {
                uint32_t ei;
                int has_edges = 0;

                // Place any w_edge targeting bi immediately before bi
                if (bi > 0) {
                    for (ei = orig_n; ei < total; ++ei) {
                        MirBlock *eb = mf->blocks[ei];

                        if (!emitted[ei] && eb->last && eb->last->op == M65_BRA &&
                            eb->last->src.kind == MOP_LABEL &&
                            eb->last->src.label_block == bi) {
                            has_edges = 1;
                            break;
                        }
                    }

                    // If previous placed block fell through into bi, make its fallthrough explicit
                    if (has_edges && out_n > 0) {
                        MirBlock *prev_b = placed[out_n - 1u];

                        if (!prev_b->last || !mir_op_is_terminator(prev_b->last->op)) {
                            mir_emit(mf, prev_b, M65_BRA, AM_REL, MW_ANY, mop_label(bi));
                        }
                    }

                    for (ei = orig_n; ei < total; ++ei) {
                        MirBlock *eb = mf->blocks[ei];

                        if (!emitted[ei] && eb->last && eb->last->op == M65_BRA &&
                            eb->last->src.kind == MOP_LABEL &&
                            eb->last->src.label_block == bi) {
                            placed[out_n] = eb;
                            old_to_new[ei] = out_n;
                            emitted[ei] = 1;
                            ++out_n;
                        }
                    }
                }

                placed[out_n] = mf->blocks[bi];
                old_to_new[bi] = out_n;
                emitted[bi] = 1;
                ++out_n;
            }

            for (bi = orig_n; bi < total; ++bi) {
                if (!emitted[bi]) {
                    placed[out_n] = mf->blocks[bi];
                    old_to_new[bi] = out_n;
                    ++out_n;
                }
            }

            for (bi = 0; bi < out_n; ++bi) {
                MirInst *inst;

                mf->blocks[bi] = placed[bi];
                mf->blocks[bi]->id = bi;

                for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                    if (inst->src.kind == MOP_LABEL && inst->src.label_block < total) {
                        inst->src.label_block = old_to_new[inst->src.label_block];
                    }
                }
            }
        }

        free(placed);
        free(old_to_new);
        free(emitted);
    }

    mir_func_rebuild_cfg(mf);
    mf->width_placed = 1;
}
