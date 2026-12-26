// Typed 65816 MIR peephole, CFG cleanup, block layout, DCE, and tail-call passes

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

static int opnd_equal(const MirOpnd *a, const MirOpnd *b)
{
    if (a->kind != b->kind) {
        return 0;
    }

    switch (a->kind) {
    case MOP_NONE:
        return 1;
    case MOP_PHYS:
        return a->phys == b->phys;
    case MOP_VREG:
        return a->vreg == b->vreg;
    case MOP_IMM:
        if (a->sym || b->sym) {
            return a->sym && b->sym && a->sym_mod == b->sym_mod &&
                   a->offset == b->offset && !strcmp(a->sym, b->sym);
        }

        return a->imm == b->imm;
    case MOP_DP_SLOT:
        return a->dp_addr == b->dp_addr;
    case MOP_STACK_SLOT:
        return a->slot_id == b->slot_id && a->offset == b->offset;
    case MOP_SYM:
        return a->is_zp == b->is_zp && a->is_far == b->is_far &&
               a->offset == b->offset && a->sym && b->sym && !strcmp(a->sym, b->sym);
    case MOP_LABEL:
        return a->label_block == b->label_block;
    default:
        return 0;
    }
}

static MirOp invert_cond_branch(MirOp op)
{
    switch (op) {
    case M65_BEQ:
        return M65_BNE;
    case M65_BNE:
        return M65_BEQ;
    case M65_BCC:
        return M65_BCS;
    case M65_BCS:
        return M65_BCC;
    case M65_BMI:
        return M65_BPL;
    case M65_BPL:
        return M65_BMI;
    case M65_BVC:
        return M65_BVS;
    case M65_BVS:
        return M65_BVC;
    default:
        return M65_NOP;
    }
}

static int is_cond_branch(MirOp op)
{
    return invert_cond_branch(op) != M65_NOP;
}

static int is_long_call_sym(const Parser *p, const char *name, int explicit_long)
{
    const char *list;
    int far_call;
    size_t n;

    if (explicit_long) {
        return 1;
    }

    if (!p || !name) {
        return 0;
    }

    list = p->long_calls;
    far_call = p->long_return || !strcmp(name, "main");
    n = strlen(name);

    if (p->source_lto) {
        const Function *f;

        for (f = p->functions; f; f = f->next) {
            if (!strcmp(f->symbol->asm_name, name) && !f->symbol->inline_omit &&
                (!f->symbol->inline_hint || f->symbol->internal || f->symbol->inline_external)) {
                list = NULL;
                break;
            }
        }
    }

    while (list && *list) {
        const char *end = strchr(list, ',');
        size_t len = end ? (size_t)(end - list) : strlen(list);

        if (len == n && !strncmp(list, name, n)) {
            far_call = 1;
            break;
        }

        list = end ? end + 1 : NULL;
    }

    return far_call;
}

static int block_is_trampoline(const MirBlock *b, uint32_t *out_target)
{
    MirInst *inst;
    MirInst *bra = NULL;

    for (inst = b->first; inst; inst = inst->next) {
        if (inst->op == MP_COMMENT) {
            continue;
        }

        if (inst->op == M65_BRA && inst->mode == AM_REL && inst->src.kind == MOP_LABEL && !bra) {
            bra = inst;
            continue;
        }

        return 0;
    }

    if (!bra) {
        return 0;
    }

    *out_target = bra->src.label_block;
    return 1;
}

static void mark_pinned_blocks(const MirFunc *mf, uint8_t *pinned)
{
    uint32_t bi;

    if (mf->block_count == 0) {
        return;
    }

    pinned[0] = 1;

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        const MirInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == M65_PEA && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                pinned[inst->src.label_block] = 1;
            }

            if (mf->is_interrupt && inst->op == M65_RTI) {
                pinned[bi] = 1;
            }
        }
    }
}

static void compact_unreachable_blocks(MirFunc *mf)
{
    uint32_t n = mf->block_count;
    uint8_t *reach;
    uint32_t *work;
    uint32_t *remap;
    uint32_t head = 0;
    uint32_t tail = 0;
    uint32_t bi;
    uint32_t new_count = 0;

    if (n <= 1u) {
        return;
    }

    mir_func_rebuild_cfg(mf);
    reach = calloc(n, sizeof *reach);
    work = calloc(n + 4u, sizeof *work);
    remap = calloc(n, sizeof *remap);

    if (!reach || !work || !remap) {
        fputs("zicc: out of memory in mir_peephole\n", stderr);
        exit(EXIT_FAILURE);
    }

    reach[0] = 1;
    work[tail++] = 0;

    while (head < tail) {
        uint32_t bid = work[head++];
        const MirBlock *b = mf->blocks[bid];
        const MirInst *inst;
        uint32_t s;

        for (s = 0; s < b->succ_count; ++s) {
            uint32_t sid = b->succs[s];

            if (!reach[sid]) {
                reach[sid] = 1;
                work[tail++] = sid;
            }
        }

        // Keep indirect-call return labels pushed by PEA reachable
        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == M65_PEA && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < n && !reach[inst->src.label_block]) {
                reach[inst->src.label_block] = 1;
                work[tail++] = inst->src.label_block;
            }
        }
    }

    for (bi = 0; bi < n; ++bi) {
        if (reach[bi]) {
            remap[bi] = new_count;
            mf->blocks[new_count] = mf->blocks[bi];
            mf->blocks[new_count]->id = new_count;
            ++new_count;
        }
    }

    if (new_count < n) {
        mf->block_count = new_count;

        for (bi = 0; bi < new_count; ++bi) {
            MirInst *inst;

            for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                if (inst->src.kind == MOP_LABEL) {
                    inst->src.label_block = remap[inst->src.label_block];
                }
            }
        }
    }

    free(reach);
    free(work);
    free(remap);
    mir_func_rebuild_cfg(mf);
}

// Depth-first walk with a heap stack, since a long if-goto chain makes the path
// thousands of blocks deep and recursion would overflow the C stack
static void layout_dfs_backedges(const MirFunc *mf, uint32_t root, uint8_t *state,
                                 uint32_t *non_back_preds)
{
    // A block is only on the stack while its state is 1, so block_count entries always fit
    struct {
        uint32_t block;
        uint32_t next_succ;
    } *stack = malloc(mf->block_count * sizeof *stack);
    uint32_t depth = 1;

    if (!stack) {
        fputs("zicc: out of memory in mir_layout_blocks\n", stderr);
        exit(EXIT_FAILURE);
    }

    stack[0].block = root;
    stack[0].next_succ = 0;
    state[root] = 1; // on the walk stack

    while (depth > 0) {
        uint32_t u = stack[depth - 1u].block;
        const MirBlock *b = mf->blocks[u];
        uint32_t v;

        if (stack[depth - 1u].next_succ == b->succ_count) {
            state[u] = 2; // finished
            --depth;
            continue;
        }

        v = b->succs[stack[depth - 1u].next_succ];
        ++stack[depth - 1u].next_succ;

        if (v >= mf->block_count) {
            continue;
        }

        if (state[v] == 1) {
            // Backedge: do not count toward topological readiness
            continue;
        }

        // The fast path can reach a join before the wrapping fallback is placed
        if (!b->cold || mf->blocks[v]->cold) {
            ++non_back_preds[v];
        }

        if (state[v] == 0) {
            state[v] = 1;
            stack[depth].block = v;
            stack[depth].next_succ = 0;
            ++depth;
        }
    }

    free(stack);
}

// Width changes and final branch relaxation run later, so use instruction lengths to estimate distance
static uint32_t layout_inst_bytes(const MirInst *inst)
{
    if (inst->op == MP_COMMENT || inst->op == MP_INLINE_MARK) {
        return 0;
    }

    if (inst->op == MP_CALL || inst->op == MP_TAILCALL || inst->op == MP_MVN) {
        return 3;
    }

    switch (inst->mode) {
    case AM_IMP:
    case AM_ACC:
        return 1;
    case AM_IMM:
        return inst->width_req == MW_A8 || inst->op == M65_SEP || inst->op == M65_REP ? 2u : 3u;
    case AM_ABS:
    case AM_ABS_X:
    case AM_ABS_Y:
    case AM_IND_ABS:
        return 3;
    case AM_LONG:
    case AM_LONG_X:
        return 4;
    default:
        return 2;
    }
}

static void place_distant_returns(MirFunc *mf, MirBlock **order, uint32_t *rank, uint32_t *offset,
                                  uint32_t *after, uint8_t *moved)
{
    uint32_t n = mf->block_count;
    uint32_t bytes = 0;
    uint32_t placed = 0;
    uint32_t anchor = IR_BLOCK_NONE;
    uint32_t first_end = 0;
    uint32_t return_bytes = 0;

    memset(moved, 0, n * sizeof *moved);

    for (uint32_t i = 0; i < n; ++i) {
        const MirBlock *b = order[i];

        rank[b->id] = i;
        offset[b->id] = bytes;
        after[b->id] = IR_BLOCK_NONE;

        for (const MirInst *inst = b->first; inst; inst = inst->next) {
            if (inst == b->last && inst->op == M65_BRA && i + 1u < n &&
                (inst->src.label_block == order[i + 1u]->id ||
                 (inst->prev && is_cond_branch(inst->prev->op) && inst->prev->src.label_block == order[i + 1u]->id))) {
                continue;
            }

            bytes += layout_inst_bytes(inst);
        }
    }

    if (bytes <= 127u) {
        return;
    }

    for (uint32_t i = 0; i + 1u < n; ++i) {
        const MirBlock *b = order[i];
        uint32_t next = order[i + 1u]->id;
        uint32_t exit_id;
        const MirBlock *exit;
        uint32_t size, earliest, group_start;
        int all_before = 1;

        if (b->loop_depth || b->succ_count != 2u || (b->succs[0] != next && b->succs[1] != next)) {
            continue;
        }

        exit_id = b->succs[b->succs[0] == next ? 1u : 0u];
        exit = mf->blocks[exit_id];

        if (rank[exit_id] <= i || !exit->last || (exit->last->op != M65_RTS && exit->last->op != M65_RTL) ||
            exit->inst_count > 4u) {
            continue;
        }

        size = (rank[exit_id] + 1u < n ? offset[order[rank[exit_id] + 1u]->id] : bytes) - offset[exit_id];

        earliest = offset[next];

        // A shared exit must still be reachable from every earlier comparison that uses it
        for (uint32_t k = 0; k < exit->pred_count; ++k) {
            uint32_t pred = exit->preds[k];

            if (rank[pred] > i) {
                all_before = 0;
                break;
            }

            if (pred != b->id && offset[pred] < earliest) {
                earliest = offset[pred];
            }
        }

        if (!all_before || offset[exit_id] - earliest <= 127u || offset[next] - earliest + size > 127u) {
            continue;
        }

        // Group nearby exits so most branches keep their hot fallthrough and register values
        group_start = earliest < first_end ? earliest : first_end;

        if (anchor != IR_BLOCK_NONE && offset[next] - group_start + return_bytes + size <= 127u) {
            first_end = group_start;
            after[exit_id] = after[anchor];
            after[anchor] = IR_BLOCK_NONE;
        } else {
            first_end = earliest;
            return_bytes = 0;
        }

        after[b->id] = exit_id;
        moved[exit_id] = 1;
        anchor = b->id;
        return_bytes += size;
    }

    if (anchor == IR_BLOCK_NONE) {
        return;
    }

    for (uint32_t i = 0; i < n; ++i) {
        MirBlock *b = order[i];

        if (!moved[b->id]) {
            mf->blocks[placed++] = b;

            for (uint32_t exit_id = after[b->id]; exit_id != IR_BLOCK_NONE; exit_id = after[exit_id]) {
                mf->blocks[placed++] = order[rank[exit_id]];
            }
        }
    }

    memcpy(order, mf->blocks, n * sizeof *order);
}

// Reorder blocks in merge-deferring RPO trace order to keep branches within 127-byte short range
static void mir_layout_blocks(MirFunc *mf)
{
    uint32_t n = mf->block_count;
    uint8_t *placed;
    uint8_t *dfs_state;
    uint32_t *non_back_preds;
    uint32_t *placed_preds;
    MirBlock **ordered;
    uint32_t *remap;
    uint32_t out_n = 0;
    uint32_t bi;

    if (n <= 2u) {
        return;
    }

    mir_func_rebuild_cfg(mf);
    placed = calloc(n, sizeof *placed);
    dfs_state = calloc(n, sizeof *dfs_state);
    non_back_preds = calloc(n, sizeof *non_back_preds);
    placed_preds = calloc(n, sizeof *placed_preds);
    ordered = calloc(n, sizeof *ordered);
    remap = calloc(n, sizeof *remap);

    if (!placed || !dfs_state || !non_back_preds || !placed_preds || !ordered || !remap) {
        fputs("zicc: out of memory in mir_layout_blocks\n", stderr);
        exit(EXIT_FAILURE);
    }

    // Ensure every fallthrough block ends with an explicit BRA before reordering
    for (bi = 0; bi < n; ++bi) {
        MirBlock *b = mf->blocks[bi];

        if ((!b->last || !mir_op_is_terminator(b->last->op)) && bi + 1u < n) {
            mir_emit(mf, b, M65_BRA, AM_REL, MW_ANY, mop_label(bi + 1u));
        }
    }

    layout_dfs_backedges(mf, 0u, dfs_state, non_back_preds);

    placed[0] = 1;
    ordered[out_n++] = mf->blocks[0];

    for (bi = 0; bi < mf->blocks[0]->succ_count; ++bi) {
        uint32_t s = mf->blocks[0]->succs[bi];

        if (s < n) {
            ++placed_preds[s];
        }
    }

    while (out_n < n) {
        MirBlock *cur = ordered[out_n - 1u];
        uint32_t pick = n;
        uint32_t fall = n;
        uint32_t s;

        if (cur->last && cur->last->op == M65_BRA && cur->last->src.kind == MOP_LABEL) {
            fall = cur->last->src.label_block;
        }

        // 1. Prefer a ready successor of cur (staying inside loops; placing smaller arm first)
        {
            uint32_t best_depth = 0;
            uint32_t best_score = 0xFFFFFFFFu;

            for (s = 0; s < cur->succ_count; ++s) {
                uint32_t sid = cur->succs[s];
                const MirBlock *sb;
                uint32_t score;

                if (sid >= n || placed[sid] || placed_preds[sid] < non_back_preds[sid]) {
                    continue;
                }

                sb = mf->blocks[sid];
                // Prefer non-return/smaller diamond arm first, or fallthrough on ties
                score = sb->inst_count * 4u + (sb->succ_count == 0u ? 1000u : 0u) +
                        (sid == fall ? 0u : 1u) + (sb->cold ? 10000u : 0u);

                if (pick == n || sb->loop_depth > best_depth ||
                    (sb->loop_depth == best_depth && score < best_score)) {
                    pick = sid;
                    best_depth = sb->loop_depth;
                    best_score = score;
                }
            }
        }

        // 2. Backtrack to most recently placed block with a ready unplaced successor
        if (pick == n) {
            uint32_t k;

            for (k = out_n; k-- > 0;) {
                const MirBlock *prev_b = ordered[k];
                uint32_t best_depth = 0;
                uint32_t best_size = 0xFFFFFFFFu;

                for (s = 0; s < prev_b->succ_count; ++s) {
                    uint32_t sid = prev_b->succs[s];
                    const MirBlock *sb;
                    uint32_t score;

                    if (sid >= n || placed[sid] || placed_preds[sid] < non_back_preds[sid]) {
                        continue;
                    }

                    sb = mf->blocks[sid];
                    score = sb->inst_count * 4u + (sb->succ_count == 0u ? 1000u : 0u);

                    if (pick == n || sb->loop_depth > best_depth ||
                        (sb->loop_depth == best_depth && score < best_size)) {
                        pick = sid;
                        best_depth = sb->loop_depth;
                        best_size = score;
                    }
                }

                if (pick != n) {
                    break;
                }
            }
        }

        // 3. Fallback for irreducible/cyclic CFGs: pick unplaced successor of most recent block
        if (pick == n) {
            uint32_t k;

            for (k = out_n; k-- > 0;) {
                const MirBlock *prev_b = ordered[k];

                for (s = 0; s < prev_b->succ_count; ++s) {
                    uint32_t sid = prev_b->succs[s];

                    if (sid < n && !placed[sid]) {
                        pick = sid;
                        break;
                    }
                }

                if (pick != n) {
                    break;
                }
            }
        }

        if (pick == n) {
            for (bi = 0; bi < n; ++bi) {
                if (!placed[bi]) {
                    pick = bi;
                    break;
                }
            }
        }

        placed[pick] = 1;
        ordered[out_n++] = mf->blocks[pick];

        for (s = 0; s < mf->blocks[pick]->succ_count; ++s) {
            uint32_t sid = mf->blocks[pick]->succs[s];

            if (sid < n && (!mf->blocks[pick]->cold || mf->blocks[sid]->cold)) {
                ++placed_preds[sid];
            }
        }
    }

    place_distant_returns(mf, ordered, remap, placed_preds, non_back_preds, placed);

    for (bi = 0; bi < n; ++bi) {
        remap[ordered[bi]->id] = bi;
    }

    for (bi = 0; bi < n; ++bi) {
        MirInst *inst;

        mf->blocks[bi] = ordered[bi];
        mf->blocks[bi]->id = bi;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->src.kind == MOP_LABEL) {
                inst->src.label_block = remap[inst->src.label_block];
            }
        }
    }

    free(placed);
    free(dfs_state);
    free(non_back_preds);
    free(placed_preds);
    free(ordered);
    free(remap);
    mir_func_rebuild_cfg(mf);
}

static int block_is_single_ret(const MirBlock *b, MirOp *out_ret_op)
{
    MirInst *inst;
    MirInst *ret = NULL;

    for (inst = b->first; inst; inst = inst->next) {
        if (inst->op == MP_COMMENT) {
            continue;
        }

        if ((inst->op == M65_RTS || inst->op == M65_RTL) && !ret) {
            ret = inst;
            continue;
        }

        return 0;
    }

    if (!ret) {
        return 0;
    }

    *out_ret_op = ret->op;
    return 1;
}

static int has_branch_before(const MirBlock *b, const MirInst *stop, uint32_t target)
{
    const MirInst *inst;

    for (inst = b->first; inst != stop; inst = inst->next) {
        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block == target) {
            return 1;
        }
    }

    return 0;
}

static int is_private_word(const MirInst *inst);

// A compiler scratch slot of one access width, which nothing outside this function reads
static int is_private_scratch(const MirInst *inst, MirWidthReq width)
{
    if (width == MW_A16) {
        return is_private_word(inst);
    }

    return inst && !inst->is_volatile && inst->mode == AM_DP && inst->width_req == MW_A8 &&
           inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr >= 2u && inst->src.dp_addr <= 33u;
}

// The tail of x = g++ ends at inst and prev: lda g; sta t; inc a; sta g; then lda t
static int post_step_copy(const MirInst *inst, const MirInst *prev)
{
    const MirInst *step = prev->prev;
    const MirInst *save = step ? step->prev : NULL;
    const MirInst *load = save ? save->prev : NULL;
    MirWidthReq width = prev->width_req;

    if (!load || (width != MW_A16 && width != MW_A8) || prev->op != M65_STA || prev->is_volatile) {
        return 0;
    }

    // A byte copy into X would change the index width, so only A reads a byte back
    if (width == MW_A8 && inst->op != M65_LDA) {
        return 0;
    }

    if ((step->op != M65_INC && step->op != M65_DEC) || step->mode != AM_ACC || step->width_req != width) {
        return 0;
    }

    // The read back names the same slot, and an X read carries the index width instead
    if (save->op != M65_STA || !is_private_scratch(save, width) || inst->mode != AM_DP || inst->is_volatile ||
        !opnd_equal(&save->src, &inst->src)) {
        return 0;
    }

    if (load->op != M65_LDA || load->width_req != width || load->is_volatile || load->mode != prev->mode ||
        !opnd_equal(&load->src, &prev->src) || !mir_op_mode_valid(M65_INC, prev->mode)) {
        return 0;
    }

    return inst->op == M65_LDA || prev->mode == AM_ABS || prev->mode == AM_DP;
}

static int hoist_loop_load(MirBlock *pre, MirBlock *loop)
{
    MirInst *load = loop->first;
    const MirInst *inst;
    const MirInst *backedge;
    uint32_t pending_nz = MR_NZ;
    uint32_t reg;

    // The only entry is the fallthrough. The other edge goes back to this same block
    if (!load || (load->op != M65_LDA && load->op != M65_LDY) ||
        (load->mode != AM_IMM && (load->op != M65_LDA || !is_private_word(load))) || load->is_volatile ||
        loop->pred_count != 2u || loop->preds[0] != pre->id || loop->preds[1] != loop->id ||
        has_branch_before(pre, NULL, loop->id)) {
        return 0;
    }

    reg = load->op == M65_LDY ? MR_Y : MR_A;

    for (backedge = loop->last; backedge; backedge = backedge->prev) {
        if (mir_op_is_branch(backedge->op) && backedge->src.kind == MOP_LABEL &&
            backedge->src.label_block == loop->id) {
            break;
        }
    }

    if (!backedge) {
        return 0;
    }

    if (load->mode != AM_IMM) {
        const MirInst *store = load->next;
        const MirInst *step = store ? store->next : NULL;
        const MirInst *compare = backedge->prev;
        const MirInst *second_step;
        int counts_in_y = step && step->op == M65_INY;

        if (counts_in_y) {
            step = step->next;
        }

        second_step = step ? step->next : NULL;

        // A simple word fill never writes compiler-owned DP scratch
        if (!store || store->op != M65_STA || store->mode != AM_ABS_X ||
            store->width_req != MW_A16 || store->is_volatile || !step ||
            step->op != M65_INX || !second_step ||
            second_step->op != M65_INX || second_step->next != compare ||
            !compare || compare->op != (counts_in_y ? M65_CPY : M65_CPX) || backedge->op != M65_BNE) {
            return 0;
        }
    }

    for (inst = load->next; inst != backedge->next; inst = inst->next) {
        uint32_t written = inst->defs | inst->clobbers;

        if ((written & reg) || (inst->uses & pending_nz) || inst->op == MP_RAW ||
            inst->op == MP_CALL || inst->op == M65_JSR || inst->op == M65_JSL) {
            return 0;
        }

        // Every path must replace the load's flags before saving them or leaving the block
        if (pending_nz && (mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) ||
                           inst->op == M65_PHP)) {
            return 0;
        }

        pending_nz &= ~written;
    }

    mir_block_remove(loop, load);
    mir_block_append(pre, load);
    return 1;
}

// Phi edges often end with the same loads and stores after register allocation
static int same_private_copy(const MirInst *left, const MirInst *right)
{
    if (left->op != right->op || left->mode != right->mode ||
        left->width_req != right->width_req || left->is_volatile || right->is_volatile ||
        left->is_frame_access != right->is_frame_access || left->stack_delta != right->stack_delta ||
        !opnd_equal(&left->src, &right->src)) {
        return 0;
    }

    if (left->mode == AM_IMM) {
        return left->op == M65_LDA || left->op == M65_LDX || left->op == M65_LDY;
    }

    return is_private_word(left) && (left->op == M65_LDA || left->op == M65_STA || left->op == M65_STZ);
}

// Let the unchanged value and its conditional negate share the store
static int share_guarded_negate_store(MirFunc *mf, MirBlock *block, const uint8_t *pinned)
{
    MirBlock *negative = mf->blocks[block->id + 1u];
    MirBlock *join = mf->blocks[block->id + 2u];
    MirInst *exit = block->last;
    MirInst *store = exit ? exit->prev : NULL;
    MirInst *guard = store ? store->prev : NULL;
    MirInst *flip = negative->first;
    MirInst *increment = flip ? flip->next : NULL;
    MirInst *other_store = increment ? increment->next : NULL;

    if (pinned[negative->id] || pinned[join->id] || negative->pred_count != 1u ||
        negative->preds[0] != block->id || join->pred_count != 2u ||
        !guard || guard->op != M65_BMI || guard->src.kind != MOP_LABEL ||
        guard->src.label_block != negative->id ||
        exit->op != M65_BRA || exit->src.kind != MOP_LABEL || exit->src.label_block != join->id ||
        has_branch_before(block, guard, negative->id) || has_branch_before(block, guard, join->id) ||
        !other_store || other_store != negative->last ||
        store->op != M65_STA || !same_private_copy(store, other_store)) {
        return 0;
    }

    if (flip->op != M65_EOR || flip->mode != AM_IMM || flip->src.kind != MOP_IMM ||
        flip->src.imm != 0xffff || flip->width_req != MW_A16 ||
        increment->op != M65_INC || increment->mode != AM_ACC || increment->width_req != MW_A16) {
        return 0;
    }

    guard->op = M65_BPL;
    guard->src = mop_label(join->id);
    mir_inst_compute_effects(guard);
    mir_block_remove(block, store);
    mir_block_remove(block, exit);
    mir_block_remove(negative, other_store);
    mir_block_insert_before(join, join->first, other_store);
    return 1;
}

static int share_final_copies(MirFunc *mf, MirBlock *block)
{
    MirInst *branch = block->last;
    const MirBlock *other;
    const MirInst *same;
    const MirInst *prefix;
    uint32_t join;

    if (!branch || branch->op != M65_BRA || branch->src.kind != MOP_LABEL) {
        return 0;
    }

    join = branch->src.label_block;

    if (join <= block->id + 1u || join >= mf->block_count) {
        return 0;
    }

    other = mf->blocks[join - 1u];
    same = other->last;

    if (same && same->op == M65_BRA && same->src.kind == MOP_LABEL && same->src.label_block == join) {
        same = same->prev;
    }

    if (!same) {
        return 0;
    }

    prefix = branch->prev;

    while (prefix && same && same_private_copy(prefix, same)) {
        prefix = prefix->prev;
        same = same->prev;
    }

    if (same) {
        return 0;
    }

    // The other edge executes each shared copy exactly once before the join
    while (branch->prev != prefix) {
        mir_block_remove(block, branch->prev);
    }

    if (other->id == block->id + 1u) {
        mir_block_remove(block, branch);
    } else {
        branch->src = mop_label(other->id);
    }

    return 1;
}

static int is_word_constant_return(const MirBlock *block)
{
    const MirInst *load = block->first;
    const MirInst *ret = block->last;

    return load && ret && load->next == ret && load->op == M65_LDA && load->mode == AM_IMM &&
           load->width_req == MW_A16 && !load->is_volatile && !load->src.sym &&
           (ret->op == M65_RTS || ret->op == M65_RTL);
}

static int share_constant_returns(MirFunc *mf, const uint8_t *pinned)
{
    uint32_t bytes = 0;
    int changed = 0;

    // Sharing distant returns can turn a short branch into a long jump
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            bytes += layout_inst_bytes(inst);

            if (inst->op == MP_RAW || bytes > 127u) {
                return 0;
            }
        }
    }

    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        const MirInst *previous = mf->blocks[bi - 1u]->last;

        if (pinned[bi] || !is_word_constant_return(block) || !previous || !mir_op_is_terminator(previous->op)) {
            continue;
        }

        for (uint32_t earlier = bi; earlier-- > 1u;) {
            const MirBlock *other = mf->blocks[earlier];

            if (!pinned[earlier] && is_word_constant_return(other) && other->first->src.imm == block->first->src.imm &&
                other->last->op == block->last->op && other->last->width_req == block->last->width_req) {
                MirInst *branch = block->first;

                mir_block_remove(block, block->last);
                branch->op = M65_BRA;
                branch->mode = AM_REL;
                branch->width_req = MW_ANY;
                branch->src = mop_label(earlier);
                mir_inst_compute_effects(branch);
                changed = 1;
                break;
            }
        }
    }

    return changed;
}


static void mir_cfg_cleanup(MirFunc *mf, int allow_layout)
{
    int changed = 1;
    uint32_t iter = 0;

    while (changed && iter < 8u) {
        uint32_t n = mf->block_count;
        uint8_t *pinned;
        uint32_t bi;
        int split_compare_result = 0;

        changed = 0;
        ++iter;

        if (n == 0) {
            return;
        }

        pinned = calloc(n, sizeof *pinned);

        if (!pinned) {
            fputs("zicc: out of memory in mir_cfg_cleanup\n", stderr);
            exit(EXIT_FAILURE);
        }

        mark_pinned_blocks(mf, pinned);

        for (bi = 0; bi + 2u < n; ++bi) {
            if (share_final_copies(mf, mf->blocks[bi])) {
                changed = 1;
            }
        }

        if (iter == 1u && allow_layout && share_constant_returns(mf, pinned)) {
            changed = 1;
        }

        // Tail-duplicate bra to a bare rts/rtl block so tail calls can fold
        for (bi = 0; bi < n; ++bi) {
            MirBlock *b = mf->blocks[bi];

            if (b->last && b->last->op == M65_BRA && b->last->src.kind == MOP_LABEL &&
                b->last->src.label_block < n && b->last->src.label_block != bi) {
                MirOp rop = M65_NOP;

                if (block_is_single_ret(mf->blocks[b->last->src.label_block], &rop)) {
                    b->last->op = rop;
                    b->last->mode = AM_IMP;
                    b->last->width_req = MW_A16;
                    b->last->src = mop_none();
                    mir_inst_compute_effects(b->last);
                    changed = 1;
                }
            }
        }

        // Thread jump-only trampoline blocks
        for (bi = 0; bi < n; ++bi) {
            MirInst *inst;

            for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
                    uint32_t dst = inst->src.label_block;
                    uint32_t next_dst = 0;
                    uint32_t hops = 0;

                    while (dst < n && !pinned[dst] && hops < n &&
                           block_is_trampoline(mf->blocks[dst], &next_dst) &&
                           next_dst != dst) {
                        dst = next_dst;
                        ++hops;
                    }

                    if (dst < n && !pinned[dst] && inst->prev &&
                        (inst->op == M65_BEQ || inst->op == M65_BNE)) {
                        const MirInst *prior = inst->prev;
                        const MirInst *compare = mf->blocks[dst]->first;
                        const MirInst *test = compare ? compare->next : NULL;

                        // The taken edge already knows the result of the repeated comparison
                        if (compare && prior->op == compare->op && !prior->is_volatile &&
                            !compare->is_volatile && prior->width_req == compare->width_req &&
                            ((prior->op == M65_CMP && prior->mode == AM_IND_LONG_Y &&
                              compare->mode == AM_IND_LONG_Y && prior->width_req == MW_A8 &&
                              opnd_equal(&prior->src, &compare->src)) ||
                             (prior->op == M65_TYA && prior->width_req == MW_A16)) && test &&
                            (test->op == M65_BEQ || test->op == M65_BNE) &&
                            test->src.kind == MOP_LABEL) {
                            const MirInst *fallthrough = test->next;
                            uint32_t outcome = n;

                            if (test->op == inst->op) {
                                outcome = test->src.label_block;
                            } else if (!fallthrough) {
                                outcome = dst + 1u;
                            } else if (fallthrough == mf->blocks[dst]->last &&
                                       fallthrough->op == M65_BRA && fallthrough->src.kind == MOP_LABEL) {
                                outcome = fallthrough->src.label_block;
                            } else if (fallthrough->op == M65_LDA &&
                                       fallthrough->mode == AM_IMM && fallthrough->next &&
                                       fallthrough->next == mf->blocks[dst]->last &&
                                       (fallthrough->next->op == M65_BRA ||
                                        fallthrough->next->op == M65_RTS || fallthrough->next->op == M65_RTL)) {
                                MirBlock *join = mf->blocks[dst];
                                MirBlock *result = mir_func_add_block(mf, "compare_result");

                                // Both comparisons can share the branch and its mode transition
                                while (compare->next) {
                                    MirInst *suffix = compare->next;

                                    mir_block_remove(join, suffix);
                                    mir_block_append(result, suffix);
                                }

                                mir_emit(mf, join, M65_BRA, AM_REL, MW_ANY, mop_label(result->id));
                                dst = result->id;
                                split_compare_result = 1;
                            }

                            if (outcome < n && outcome != dst) {
                                dst = outcome;
                            }
                        }
                    }

                    if (dst != inst->src.label_block) {
                        inst->src.label_block = dst;
                        changed = 1;
                    }
                }
            }
        }

        free(pinned);
        compact_unreachable_blocks(mf);

        if ((allow_layout && iter == 1u) || split_compare_result) {
            mir_layout_blocks(mf);
        }

        // Invert bXX next_block; bra other -> b!XX other, and drop fallthrough bra
        n = mf->block_count;

        for (bi = 0; bi < n; ++bi) {
            MirBlock *b = mf->blocks[bi];

            if (b->last && b->last->op == M65_BRA && b->last->src.kind == MOP_LABEL) {
                if (b->last->src.label_block == bi + 1u) {
                    mir_block_remove(b, b->last);
                    changed = 1;
                } else if (b->last->prev && is_cond_branch(b->last->prev->op) &&
                           b->last->prev->src.kind == MOP_LABEL &&
                           b->last->prev->src.label_block == bi + 1u) {
                    MirInst *cond = b->last->prev;
                    uint32_t other = b->last->src.label_block;

                    cond->op = invert_cond_branch(cond->op);
                    cond->src.label_block = other;
                    mir_inst_compute_effects(cond);
                    mir_block_remove(b, b->last);
                    changed = 1;
                }
            }
        }

        // Merge single-predecessor fallthrough block into its predecessor
        mir_func_rebuild_cfg(mf);
        n = mf->block_count;
        pinned = calloc(n, sizeof *pinned);
        mark_pinned_blocks(mf, pinned);

        for (bi = 0; bi + 2u < n; ++bi) {
            if (share_guarded_negate_store(mf, mf->blocks[bi], pinned)) {
                mir_func_rebuild_cfg(mf);
                changed = 1;
            }
        }

        // Inline 1-instruction phi-copy trampoline block reached only by a cond branch
        for (bi = 0; bi + 1u < n; ++bi) {
            MirBlock *b = mf->blocks[bi];

            if (b->last && is_cond_branch(b->last->op) && b->last->src.kind == MOP_LABEL) {
                uint32_t dst = b->last->src.label_block;

                // Two branches from this block can share a copy even with just one predecessor
                if (dst < n && dst != bi && dst != bi + 1u && !pinned[dst] &&
                    !has_branch_before(b, b->last, dst)) {
                    MirBlock *tb = mf->blocks[dst];

                    if (tb->pred_count == 1u && tb->preds[0] == bi && tb->first &&
                        tb->last && tb->first->next == tb->last &&
                        tb->last->op == M65_BRA && tb->last->src.kind == MOP_LABEL &&
                        !mir_op_is_branch(tb->first->op) && !mir_op_is_terminator(tb->first->op) &&
                        tb->first->op != MP_CALL && tb->first->op != M65_JSR &&
                        tb->first->op != M65_JSL) {
                        MirInst *cond = b->last;
                        MirInst *op1 = tb->first;
                        MirInst *op2 = tb->last;

                        cond->op = invert_cond_branch(cond->op);
                        cond->src.label_block = bi + 1u;
                        mir_inst_compute_effects(cond);
                        mir_block_remove(tb, op1);
                        mir_block_remove(tb, op2);
                        mir_block_append(b, op1);
                        mir_block_append(b, op2);
                        mir_func_rebuild_cfg(mf);
                        changed = 1;
                        break;
                    }
                }
            }
        }

        for (bi = 0; bi + 1u < n; ++bi) {
            MirBlock *b = mf->blocks[bi];
            MirBlock *next_b = mf->blocks[bi + 1u];
            int falls_to_next = (!b->last || !mir_op_is_terminator(b->last->op));

            if (falls_to_next && !pinned[bi + 1u] && hoist_loop_load(b, next_b)) {
                changed = 1;
            }

            if (falls_to_next && !pinned[bi + 1u] && next_b->pred_count == 1u &&
                next_b->preds[0] == bi) {
                if (!has_branch_before(b, NULL, bi + 1u)) {
                    while (next_b->first) {
                        MirInst *mv = next_b->first;

                        mir_block_remove(next_b, mv);
                        mir_block_append(b, mv);
                    }

                    // If b still falls through after absorbing next_b, jump past empty next_b
                    if ((!b->last || !mir_op_is_terminator(b->last->op)) && bi + 2u < n) {
                        mir_emit(mf, b, M65_BRA, AM_REL, MW_ANY, mop_label(bi + 2u));
                    }

                    changed = 1;
                    break;
                }
            }
        }

        free(pinned);

        if (changed) {
            compact_unreachable_blocks(mf);
        }
    }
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

static int inst_is_spill_store(const MirFunc *mf, const MirInst *inst, uint32_t *out_sid)
{
    if (inst->op == M65_STA && inst->mode == AM_STACK && inst->src.kind == MOP_STACK_SLOT &&
        inst->src.slot_id < mf->slot_count && mf->slots[inst->src.slot_id].is_spill &&
        !inst->is_volatile) {
        *out_sid = inst->src.slot_id;
        return 1;
    }

    return 0;
}

static int inst_is_spill_load(const MirFunc *mf, const MirInst *inst, uint32_t *out_sid)
{
    if (inst->op != M65_STA && inst->mode == AM_STACK && inst->src.kind == MOP_STACK_SLOT &&
        inst->src.slot_id < mf->slot_count && mf->slots[inst->src.slot_id].is_spill) {
        *out_sid = inst->src.slot_id;
        return 1;
    }

    return 0;
}

static uint32_t inst_extra_reg_uses(const MirFunc *mf, const MirInst *inst)
{
    if (inst->op == M65_RTS || inst->op == M65_RTL) {
        return mir_return_uses(mf);
    }

    if (inst->op == MP_CALL || inst->op == MP_TAILCALL) {
        if (inst->aux & 0x100u) {
            return inst->aux & (MR_A | MR_X);
        }

        if (mir_helper_dp_clobbers(inst->src.sym, NULL)) {
            return 0u;
        }

        return MR_A | MR_X;
    }

    if (inst->op == M65_JSR || inst->op == M65_JSL || inst->op == M65_JML) {
        return MR_A | MR_X | (0x00FFu << MR_DP_SHIFT);
    }

    return 0u;
}

#define MR_A_HI (1u << 26)
#define MR_A_ALL (MR_A | MR_A_HI)

static uint32_t inst_all_reg_defs(const MirInst *inst)
{
    return inst->defs | inst->clobbers;
}

// The index registers, stack pointer and direct-page register always use both bytes
static int uses_byte_accumulator(const MirInst *inst)
{
    return inst->width_req == MW_A8 && inst->op != M65_XBA &&
           inst->op != M65_TSC && inst->op != M65_TDC &&
           inst->op != M65_TCS && inst->op != M65_TCD &&
           inst->op != M65_TAX && inst->op != M65_TAY;
}

static void inst_liveness_du(const MirFunc *mf, const MirInst *inst,
                             uint32_t *out_d, uint32_t *out_u)
{
    uint32_t d = inst_all_reg_defs(inst) & ~MR_MEM & ~MR_S;
    uint32_t u = inst->uses | inst_extra_reg_uses(mf, inst);
    int byte_accumulator = uses_byte_accumulator(inst);

    if ((d & MR_A) && !byte_accumulator) {
        d |= MR_A_HI;
    }

    if (u & MR_A) {
        int low_byte_only = byte_accumulator ||
                            ((inst->op == M65_AND || inst->op == M65_BIT) &&
                             inst->mode == AM_IMM && !inst->src.sym &&
                             (inst->src.imm & 0xFF00) == 0);

        if (!low_byte_only) {
            u |= MR_A_HI;
        }
    }

    *out_d = d;
    *out_u = u;
}

static uint64_t both_dp_bytes(uint32_t bits)
{
    uint64_t words = bits & (MR_ALL_DP | MR_DP_CTR);

    return words | (words << 32);
}

static uint64_t dp_operand_bytes(const MirOpnd *operand, unsigned bytes)
{
    uint64_t mask = 0;
    unsigned i;

    for (i = 0; i < bytes; ++i) {
        unsigned address = operand->dp_addr + i;
        uint64_t word = address < 2u ? MR_DP_CTR : mir_dp_bit((address - 2u) / 2u);

        mask |= (address & 1u) ? word << 32 : word;
    }

    return mask;
}

// Only the low byte needs a preceding store when the step and its flags are masked
static int masked_scratch_step(const MirInst *load)
{
    const MirInst *step = load->next;
    const MirInst *mask = step ? step->next : NULL;

    return load->op == M65_LDA && is_private_word(load) && mask &&
           (step->op == M65_INC || step->op == M65_DEC) &&
           step->mode == AM_ACC && step->width_req == MW_A16 &&
           mask->op == M65_AND && mask->mode == AM_IMM && mask->width_req == MW_A16 &&
           !mask->src.sym && mask->src.imm == 0xFF;
}

static void dp_liveness_bytes(const MirInst *inst, uint32_t reg_defs, uint32_t reg_uses,
                              uint64_t *defs, uint64_t *uses)
{
    uint64_t touched;

    *defs = both_dp_bytes(reg_defs);
    *uses = both_dp_bytes(reg_uses);

    if (inst->op == MP_RAW || (inst->op == M65_JML && inst->mode == AM_IND_LONG)) {
        *uses |= both_dp_bytes(MR_ALL_DP | MR_DP_CTR);
    }

    if (inst->src.kind != MOP_DP_SLOT) {
        return;
    }

    switch (inst->mode) {
    case AM_IND_DP:
    case AM_IND_DP_Y:
        *uses = dp_operand_bytes(&inst->src, 2);
        break;
    case AM_IND_LONG:
    case AM_IND_LONG_Y:
        if (inst->op != M65_JML) {
            *uses = dp_operand_bytes(&inst->src, 3);
        }
        break;
    case AM_DP:
        touched = dp_operand_bytes(&inst->src, mir_dp_operand_width(inst));
        *defs &= touched;
        *uses &= touched;

        if (masked_scratch_step(inst)) {
            *uses &= dp_operand_bytes(&inst->src, 1u);
        }

        if (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) {
            *uses = 0;
        }

        break;
    case AM_DP_X:
    case AM_DP_Y:
        *uses |= both_dp_bytes(MR_ALL_DP | MR_DP_CTR);
        break;
    default:
        break;
    }
}

typedef struct {
    uint32_t nb;
    uint32_t spill_words;
    uint32_t *reg_in;
    uint32_t *reg_out;
    uint32_t *spill_in;
    uint32_t *spill_out;
    uint64_t *dp_in;
    uint64_t *dp_out;
} MirLiveInfo;

static void merge_jtab_liveness(const MirFunc *mf, const MirLiveInfo *li, const MirInst *inst,
                                uint32_t *live_r, uint64_t *live_dp, uint32_t *live_s)
{
    const MirJumpTable *jt;

    if (inst->op != M65_JMP || inst->mode != AM_IND_ABS_X || inst->src.kind != MOP_IMM ||
        (uint32_t)inst->src.imm >= mf->jump_table_count) {
        return;
    }

    jt = &mf->jump_tables[inst->src.imm];

    for (uint32_t ei = 0; ei < jt->count; ++ei) {
        uint32_t tid = jt->targets[ei]->id;

        if (live_r) {
            *live_r |= li->reg_in[tid];
        }

        if (live_dp) {
            *live_dp |= li->dp_in[tid];
        }

        if (live_s) {
            const uint32_t *t_in_s = li->spill_in + (size_t)tid * li->spill_words;

            for (uint32_t k = 0; k < li->spill_words; ++k) {
                live_s[k] |= t_in_s[k];
            }
        }
    }
}

static void compute_liveness(MirFunc *mf, MirLiveInfo *li)
{
    uint32_t nb = mf->block_count;
    uint32_t sw = (mf->slot_count + 31u) / 32u;
    uint32_t *cur_s;
    uint32_t *gen_r;
    uint32_t *kill_r;
    uint64_t *gen_dp;
    uint64_t *kill_dp;
    uint32_t *gen_s;
    uint32_t *kill_s;
    uint8_t *has_mid;
    uint32_t *last_tgt;
    uint32_t bi;
    int changed = 1;

    if (sw == 0) {
        sw = 1u;
    }

    mir_func_rebuild_cfg(mf);
    li->nb = nb;
    li->spill_words = sw;
    li->reg_in = calloc(nb ? nb : 1u, sizeof *li->reg_in);
    li->reg_out = calloc(nb ? nb : 1u, sizeof *li->reg_out);
    li->spill_in = calloc((size_t)(nb ? nb : 1u) * sw, sizeof *li->spill_in);
    li->spill_out = calloc((size_t)(nb ? nb : 1u) * sw, sizeof *li->spill_out);
    li->dp_in = calloc(nb ? nb : 1u, sizeof *li->dp_in);
    li->dp_out = calloc(nb ? nb : 1u, sizeof *li->dp_out);
    cur_s = calloc(sw, sizeof *cur_s);
    gen_r = calloc(nb ? nb : 1u, sizeof *gen_r);
    kill_r = calloc(nb ? nb : 1u, sizeof *kill_r);
    gen_dp = calloc(nb ? nb : 1u, sizeof *gen_dp);
    kill_dp = calloc(nb ? nb : 1u, sizeof *kill_dp);
    gen_s = calloc((size_t)(nb ? nb : 1u) * sw, sizeof *gen_s);
    kill_s = calloc((size_t)(nb ? nb : 1u) * sw, sizeof *kill_s);
    has_mid = calloc(nb ? nb : 1u, sizeof *has_mid);
    last_tgt = malloc((nb ? nb : 1u) * sizeof *last_tgt);

    if (!li->reg_in || !li->reg_out || !li->spill_in || !li->spill_out || !li->dp_in ||
        !li->dp_out || !cur_s || !gen_r || !kill_r || !gen_dp || !kill_dp ||
        !gen_s || !kill_s || !has_mid || !last_tgt) {
        fputs("zicc: out of memory in mir liveness\n", stderr);
        exit(EXIT_FAILURE);
    }

    // Precompute per-block gen/kill summaries once for blocks without mid-block branches
    for (bi = 0; bi < nb; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst;
        uint32_t gr = 0u;
        uint32_t kr = 0u;
        uint64_t gdp = 0;
        uint64_t kdp = 0;
        uint32_t *gs = gen_s + (size_t)bi * sw;
        uint32_t *ks = kill_s + (size_t)bi * sw;

        last_tgt[bi] = nb;

        if (b->last && mir_op_is_branch(b->last->op) && b->last->src.kind == MOP_LABEL &&
            b->last->src.label_block < nb) {
            last_tgt[bi] = b->last->src.label_block;
        } else if (b->last && b->last->op == M65_JMP && b->last->mode == AM_IND_ABS_X) {
            has_mid[bi] = 1;
        }

        for (inst = b->last; inst; inst = inst->prev) {
            uint32_t u = 0u;
            uint32_t d = 0u;
            uint32_t sid;
            uint64_t dp_defs;
            uint64_t dp_uses;

            if (inst != b->last && mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < nb) {
                has_mid[bi] = 1;
                break;
            }

            inst_liveness_du(mf, inst, &d, &u);
            dp_liveness_bytes(inst, d, u, &dp_defs, &dp_uses);
            gr = (gr & ~d) | u;
            kr |= d;
            gdp = (gdp & ~dp_defs) | dp_uses;
            kdp |= dp_defs;

            if (inst_is_spill_store(mf, inst, &sid) && inst->width_req != MW_A8) {
                bit_set(ks, sid);
                bit_clear(gs, sid);
            }

            if (inst_is_spill_load(mf, inst, &sid)) {
                bit_set(gs, sid);
            }
        }

        gen_r[bi] = gr;
        kill_r[bi] = kr;
        gen_dp[bi] = gdp;
        kill_dp[bi] = kdp;
    }

    // Exact backward dataflow using O(1) block summaries except on mid-block branches
    while (changed) {
        changed = 0;

        for (bi = nb; bi > 0; --bi) {
            uint32_t bid = bi - 1u;
            MirBlock *b = mf->blocks[bid];
            int falls_through = (!b->last || !mir_op_is_terminator(b->last->op));
            uint32_t cur_r = 0u;
            uint64_t cur_dp = 0;
            uint32_t k;

            if (falls_through && bid + 1u < nb) {
                cur_r = li->reg_in[bid + 1u];
                cur_dp = li->dp_in[bid + 1u];
                memcpy(cur_s, li->spill_in + (size_t)(bid + 1u) * sw, sw * sizeof *cur_s);
            } else {
                memset(cur_s, 0, sw * sizeof *cur_s);
            }

            li->reg_out[bid] = cur_r;
            li->dp_out[bid] = cur_dp;
            memcpy(li->spill_out + (size_t)bid * sw, cur_s, sw * sizeof *cur_s);

            if (!has_mid[bid]) {
                uint32_t tid = last_tgt[bid];
                uint32_t *gs = gen_s + (size_t)bid * sw;
                uint32_t *ks = kill_s + (size_t)bid * sw;

                if (tid < nb) {
                    uint32_t *t_in_s = li->spill_in + (size_t)tid * sw;

                    cur_r |= li->reg_in[tid];
                    cur_dp |= li->dp_in[tid];

                    for (k = 0; k < sw; ++k) {
                        cur_s[k] |= t_in_s[k];
                    }
                }

                cur_r = (cur_r & ~kill_r[bid]) | gen_r[bid];
                cur_dp = (cur_dp & ~kill_dp[bid]) | gen_dp[bid];

                for (k = 0; k < sw; ++k) {
                    cur_s[k] = (cur_s[k] & ~ks[k]) | gs[k];
                }
            } else {
                MirInst *inst;

                for (inst = b->last; inst; inst = inst->prev) {
                    uint32_t u = 0u;
                    uint32_t d = 0u;
                    uint32_t sid;
                    uint64_t dp_defs;
                    uint64_t dp_uses;

                    inst_liveness_du(mf, inst, &d, &u);
                    dp_liveness_bytes(inst, d, u, &dp_defs, &dp_uses);

                    if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                        inst->src.label_block < nb) {
                        uint32_t tid = inst->src.label_block;
                        uint32_t *t_in_s = li->spill_in + (size_t)tid * sw;

                        cur_r |= li->reg_in[tid];
                        cur_dp |= li->dp_in[tid];

                        for (k = 0; k < sw; ++k) {
                            cur_s[k] |= t_in_s[k];
                        }
                    } else {
                        merge_jtab_liveness(mf, li, inst, &cur_r, &cur_dp, cur_s);
                    }

                    cur_r = (cur_r & ~d) | u;
                    cur_dp = (cur_dp & ~dp_defs) | dp_uses;

                    if (inst_is_spill_store(mf, inst, &sid) && inst->width_req != MW_A8) {
                        bit_clear(cur_s, sid);
                    }

                    if (inst_is_spill_load(mf, inst, &sid)) {
                        bit_set(cur_s, sid);
                    }
                }
            }

            if (li->dp_in[bid] != cur_dp) {
                li->dp_in[bid] = cur_dp;
                changed = 1;
            }

            if (cur_r != li->reg_in[bid]) {
                li->reg_in[bid] = cur_r;
                changed = 1;
            }

            {
                uint32_t *in_s = li->spill_in + (size_t)bid * sw;

                for (k = 0; k < sw; ++k) {
                    if (cur_s[k] != in_s[k]) {
                        in_s[k] = cur_s[k];
                        changed = 1;
                    }
                }
            }
        }
    }

    free(cur_s);
    free(gen_r);
    free(kill_r);
    free(gen_dp);
    free(kill_dp);
    free(gen_s);
    free(kill_s);
    free(has_mid);
    free(last_tgt);
}

static void free_liveness(MirLiveInfo *li)
{
    free(li->reg_in);
    free(li->reg_out);
    free(li->spill_in);
    free(li->spill_out);
    free(li->dp_in);
    free(li->dp_out);
}

static int inst_can_delete_if_dead(const MirFunc *mf, const MirInst *inst)
{
    uint32_t sid;

    if (inst->is_volatile || inst->stack_delta != 0) {
        return 0;
    }

    if (inst_is_spill_store(mf, inst, &sid)) {
        return 1;
    }

    switch (inst->op) {
    case M65_LDA:
    case M65_LDX:
    case M65_LDY:
    case M65_TAX:
    case M65_TXA:
    case M65_TAY:
    case M65_TYA:
    case M65_TXY:
    case M65_TYX:
    case M65_TSC:
    case M65_TDC:
    case M65_XBA:
    case M65_ADC:
    case M65_SBC:
    case M65_AND:
    case M65_ORA:
    case M65_EOR:
    case M65_BIT:
    case M65_CMP:
    case M65_CPX:
    case M65_CPY:
    case M65_INX:
    case M65_DEX:
    case M65_INY:
    case M65_DEY:
    case M65_CLC:
    case M65_SEC:
        return (inst->defs & (MR_MEM | MR_S)) == 0u;
    case M65_INC:
    case M65_DEC:
    case M65_ASL:
    case M65_LSR:
    case M65_ROL:
    case M65_ROR:
        return (inst->defs & (MR_MEM | MR_S)) == 0u;
    case M65_STA:
    case M65_STX:
    case M65_STY:
    case M65_STZ:
        return inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
               inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u &&
               (inst->defs & (MR_MEM | MR_S)) == 0u;
    default:
        return 0;
    }
}

// In byte mode B can hold a saved byte while A transfers a different byte
static int fold_staged_byte(MirInst *reload, uint32_t live_regs, uint64_t live_bytes)
{
    MirInst *store = reload->prev;
    MirInst *read = store ? store->prev : NULL;
    MirInst *save;

    if (reload->op != M65_LDA || reload->width_req != MW_A8 || reload->mode != AM_DP ||
        reload->src.kind != MOP_DP_SLOT || reload->is_volatile || !(reload->uses & MR_ALL_DP) ||
        (live_regs & MR_A_HI) || (live_bytes & dp_operand_bytes(&reload->src, 1u))) {
        return 0;
    }

    while (read && read->width_req == MW_A8 &&
           ((read->mode == AM_ACC && (read->op == M65_INC || read->op == M65_DEC)) ||
            (read->mode == AM_IMM && (read->op == M65_EOR || read->op == M65_AND || read->op == M65_ORA)))) {
        read = read->prev;
    }

    save = read ? read->prev : NULL;

    if (!save || save->op != M65_STA || save->width_req != MW_A8 || save->mode != AM_DP ||
        save->is_volatile || !opnd_equal(&save->src, &reload->src) ||
        read->op != M65_LDA || read->width_req != MW_A8 || store->op != M65_STA ||
        store->width_req != MW_A8 || (read->mode != AM_ABS_X && read->mode != AM_ABS_Y) ||
        (store->mode != AM_ABS_X && store->mode != AM_ABS_Y)) {
        return 0;
    }

    save->op = M65_XBA;
    save->mode = AM_IMP;
    save->width_req = MW_ANY;
    save->src = mop_none();
    reload->op = M65_XBA;
    reload->mode = AM_IMP;
    reload->width_req = MW_ANY;
    reload->src = mop_none();
    mir_inst_compute_effects(save);
    mir_inst_compute_effects(reload);
    return 1;
}

// Shifts can keep the original word in memory until the XOR reads it
static int fold_staged_shift_xor(MirBlock *block, MirInst *mix, uint32_t live_regs, uint64_t live_bytes)
{
    MirInst *save = mix->prev;
    MirInst *start;

    if (mix->op != M65_EOR || !is_private_word(mix) || (live_regs & MR_X) ||
        !save || save->op != M65_STX || save->mode != AM_DP || save->is_volatile ||
        !opnd_equal(&mix->src, &save->src) || (live_bytes & dp_operand_bytes(&save->src, 2u))) {
        return 0;
    }

    for (start = save->prev; start; start = start->prev) {
        if (start->op != M65_XBA && !(start->width_req == MW_A16 &&
            (((start->op == M65_ASL || start->op == M65_LSR) && start->mode == AM_ACC) ||
             (start->op == M65_AND && start->mode == AM_IMM)))) {
            break;
        }
    }

    if (!start || start == save->prev || start->width_req != MW_A16) {
        return 0;
    }

    if (start->op == M65_TAX) {
        start->op = M65_STA;
        start->mode = AM_DP;
        start->src = save->src;
        mir_inst_compute_effects(start);
    } else if (start->op == M65_TXA) {
        MirInst *load = start->prev;

        if (!load || load->op != M65_LDX || load->is_volatile || load->aux ||
            (load->mode != AM_ABS && load->mode != AM_DP) || load->src.kind != MOP_SYM ||
            !mir_user_symbol(load->src.sym)) {
            return 0;
        }

        // No memory writes intervene, so the XOR can read the same global directly
        load->op = M65_LDA;
        load->width_req = MW_A16;
        mir_inst_compute_effects(load);
        mix->mode = load->mode;
        mix->src = load->src;
        mir_inst_compute_effects(mix);
        mir_block_remove(block, start);
    } else {
        return 0;
    }

    mir_block_remove(block, save);
    return 1;
}

static int fold_staged_compare(MirBlock *b, MirInst *cmp, uint64_t live_bytes)
{
    MirInst *left = cmp->prev;
    MirInst *keep = NULL;
    MirInst *save;
    MirInst *right;
    int named_reads;

    if (cmp->width_req == MW_A16 && left && left->op == M65_STA && is_private_word(left) &&
        !opnd_equal(&cmp->src, &left->src)) {
        keep = left;
        left = left->prev;
    }

    save = left ? left->prev : NULL;
    right = save ? save->prev : NULL;

    if (cmp->op != M65_CMP || cmp->mode != AM_DP || cmp->src.kind != MOP_DP_SLOT ||
        !right || right->op != M65_LDA || right->aux || save->op != M65_STA || save->mode != AM_DP ||
        !opnd_equal(&cmp->src, &save->src) || cmp->width_req != left->width_req ||
        cmp->width_req != right->width_req || cmp->width_req != save->width_req ||
        !(save->defs & MR_ALL_DP) || (save->src.dp_addr & 1u) ||
        (live_bytes & dp_operand_bytes(&save->src, mir_dp_operand_width(save))) || cmp->is_volatile || save->is_volatile ||
        left->is_volatile || right->is_volatile || !mir_op_mode_valid(M65_CMP, right->mode)) {
        return 0;
    }

    // Two named global reads can change order across a save to compiler scratch
    named_reads = left->op == M65_LDA && left->mode == AM_ABS && right->mode == AM_ABS &&
                  left->src.kind == MOP_SYM && right->src.kind == MOP_SYM &&
                  mir_user_symbol(left->src.sym) && mir_user_symbol(right->src.sym) && !left->aux;

    if (keep && !named_reads) {
        return 0;
    }

    if (left->op == M65_LDA && !named_reads) {
        if (left->mode != AM_DP || left->src.kind != MOP_DP_SLOT || (left->src.dp_addr & 1u) ||
            !(left->uses & MR_ALL_DP) || (save->defs & left->uses)) {
            return 0;
        }
    } else if (!named_reads && left->op != M65_TXA && left->op != M65_TYA) {
        return 0;
    }

    cmp->mode = right->mode;
    cmp->src = right->src;
    cmp->is_frame_access = right->is_frame_access;
    mir_inst_compute_effects(cmp);
    mir_block_remove(b, save);
    mir_block_remove(b, right);
    return 1;
}

// Scale the destination index before reading a byte whose address does not use that index
static int fold_indexed_byte_staging(MirBlock *block, MirInst *reload, uint64_t live_bytes)
{
    MirInst *transfer = reload->prev;
    MirInst *index;
    MirInst *save;
    MirInst *source;
    uint64_t saved_byte;

    if (!transfer || (transfer->op != M65_TAX && transfer->op != M65_TAY) ||
        reload->op != M65_LDA || reload->width_req != MW_A8 || reload->mode != AM_DP ||
        reload->src.kind != MOP_DP_SLOT || reload->is_volatile || !(reload->uses & MR_ALL_DP)) {
        return 0;
    }

    saved_byte = dp_operand_bytes(&reload->src, 1u);

    if (live_bytes & saved_byte) {
        return 0;
    }

    index = transfer->prev;

    while (index && index->op == M65_ASL && index->mode == AM_ACC && index->width_req == MW_A16) {
        index = index->prev;
    }

    if (!index || index->op != M65_LDA || index->mode != AM_DP || index->width_req != MW_A16 ||
        index->src.kind != MOP_DP_SLOT || index->is_volatile ||
        (dp_operand_bytes(&index->src, 2u) & saved_byte)) {
        return 0;
    }

    save = index->prev;
    source = save ? save->prev : NULL;

    if (!source || save->op != M65_STA || save->width_req != MW_A8 || save->mode != AM_DP ||
        save->is_volatile || !opnd_equal(&save->src, &reload->src) ||
        source->op != M65_LDA || source->width_req != MW_A8 || source->is_volatile || source->aux ||
        (source->uses & transfer->defs & (MR_X | MR_Y))) {
        return 0;
    }

    reload->mode = source->mode;
    reload->src = source->src;
    reload->is_frame_access = source->is_frame_access;
    mir_inst_compute_effects(reload);
    mir_block_remove(block, source);
    mir_block_remove(block, save);
    return 1;
}

static int private_byte_source(const MirInst *inst)
{
    return inst && inst->width_req == MW_A16 && !inst->is_volatile && !inst->aux &&
           (inst->op == M65_TXA || inst->op == M65_TYA ||
            (inst->op == M65_LDA && inst->mode == AM_STACK && inst->src.kind == MOP_STACK_SLOT) ||
            (inst->op == M65_LDA && inst->mode == AM_DP &&
             inst->src.kind == MOP_DP_SLOT && (inst->uses & MR_ALL_DP)));
}

// XBA keeps the high field in B while a byte load fills the low field
static int fold_packed_word(MirBlock *block, MirInst *combine, uint32_t live, uint64_t live_bytes)
{
    MirInst *high_mask;
    MirInst *exchange;
    MirInst *high;
    MirInst *save;
    MirInst *low_mask;
    MirInst *low;

    if (combine->op != M65_ORA || combine->width_req != MW_A16 || combine->mode != AM_DP ||
        combine->src.kind != MOP_DP_SLOT || combine->is_volatile || (live & MR_NZ)) {
        return 0;
    }

    high_mask = combine->prev;
    exchange = high_mask ? high_mask->prev : NULL;
    high = exchange ? exchange->prev : NULL;
    save = high ? high->prev : NULL;
    low_mask = save ? save->prev : NULL;
    low = low_mask ? low_mask->prev : NULL;

    if (!private_byte_source(low) || !private_byte_source(high) || save->op != M65_STA ||
        save->width_req != MW_A16 || save->mode != AM_DP || !opnd_equal(&save->src, &combine->src) ||
        !(save->defs & MR_ALL_DP) || (save->defs & high->uses) || save->is_volatile ||
        (live_bytes & dp_operand_bytes(&save->src, 2u))) {
        return 0;
    }

    if (exchange->op != M65_XBA || low_mask->op != M65_AND || high_mask->op != M65_AND ||
        low_mask->mode != AM_IMM || high_mask->mode != AM_IMM ||
        low_mask->width_req != MW_A16 || high_mask->width_req != MW_A16 ||
        low_mask->src.sym || high_mask->src.sym ||
        low_mask->src.imm != 0x00FF || high_mask->src.imm != 0xFF00) {
        return 0;
    }

    high->width_req = MW_A8;
    exchange->width_req = MW_ANY;
    combine->op = low->op;
    combine->mode = low->mode;
    combine->src = low->src;
    combine->width_req = MW_A8;
    combine->is_frame_access = low->is_frame_access;
    mir_inst_compute_effects(high);
    mir_inst_compute_effects(exchange);
    mir_inst_compute_effects(combine);
    mir_block_remove(block, low);
    mir_block_remove(block, low_mask);
    mir_block_remove(block, save);
    mir_block_remove(block, high_mask);
    return 1;
}

static int fold_masked_byte_step(MirBlock *block, MirInst *store,
                                 uint32_t live_regs, uint64_t live_bytes)
{
    MirInst *mask = store->prev;
    MirInst *step = mask ? mask->prev : NULL;
    MirInst *load = step ? step->prev : NULL;
    MirOpnd high;

    if (store->op != M65_STA || !is_private_word(store) || !is_private_word(load) ||
        load->op != M65_LDA || !opnd_equal(&load->src, &store->src) ||
        (step->op != M65_INC && step->op != M65_DEC) || step->mode != AM_ACC ||
        step->width_req != MW_A16 || mask->op != M65_AND || mask->mode != AM_IMM ||
        mask->width_req != MW_A16 || mask->src.sym || mask->src.imm != 0xFF ||
        (live_regs & (MR_A_ALL | MR_NZ))) {
        return 0;
    }

    high = store->src;
    ++high.dp_addr;

    if (live_bytes & dp_operand_bytes(&high, 1u)) {
        return 0;
    }

    // The low byte wraps on its own and nothing observes the cleared high byte
    store->op = step->op;
    store->width_req = MW_A8;
    mir_inst_compute_effects(store);
    mir_block_remove(block, load);
    mir_block_remove(block, step);
    mir_block_remove(block, mask);
    return 1;
}

static int guarded_high_byte_is_zero(const MirInst *load);

// Once the guarded load leaves X alone, save the incoming X only on the path that uses it
static void sink_guarded_index_save(MirBlock *pred, MirBlock *arm, MirInst *load, const MirLiveInfo *live)
{
    MirInst *guard = load->prev;
    MirInst *tested = guard ? guard->prev : NULL;
    MirInst *save = tested ? tested->prev : NULL;

    if (!save || save != pred->first || save->op != M65_STX || save->is_volatile ||
        save->mode != AM_DP || save->src.kind != MOP_DP_SLOT || save->src.dp_addr < 2u ||
        save->src.dp_addr > 32u || (save->src.dp_addr & 1u) || !guarded_high_byte_is_zero(load) ||
        guard->src.label_block >= live->nb ||
        (live->dp_in[guard->src.label_block] & dp_operand_bytes(&save->src, 2u))) {
        return;
    }

    mir_block_remove(pred, save);
    mir_block_insert_before(arm, arm->first, save);
}

// The last value-producing instruction on every path from this predecessor to the join
static MirInst *join_value_producer(const MirFunc *mf, uint32_t pred_id, uint32_t join_id, int only_guard)
{
    const MirBlock *pred = mf->blocks[pred_id];
    MirInst *last = pred->last;

    if (!last) {
        return NULL;
    }

    if (only_guard) {
        MirInst *guard = last->prev;

        // The other path returns without using either register
        if (!mf->ir_func || mf->ir_func->ret_type != IR_VOID || last->op != M65_RTS ||
            !guard || guard->op != M65_BNE || guard->src.kind != MOP_LABEL ||
            guard->src.label_block != join_id) {
            return NULL;
        }

        last = guard;
    }

    // Only the path through the block's final instructions may reach the join
    for (const MirInst *inst = pred->first; inst != last; inst = inst->next) {
        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block == join_id) {
            return NULL;
        }
    }

    if (only_guard ||
        (last->op == M65_BRA && last->src.kind == MOP_LABEL && last->src.label_block == join_id)) {
        last = last->prev;
    } else if (mir_op_is_terminator(last->op) || mir_op_is_branch(last->op) || pred_id + 1u != join_id) {
        return NULL;
    }

    if (last && mir_op_is_branch(last->op)) {
        return NULL;
    }

    if (!last || last->is_volatile) {
        return NULL;
    }

    return last;
}

// Keep values in A across the join when it would immediately copy them into A
static int carry_join_value_in_a(MirFunc *mf)
{
    MirLiveInfo li;
    uint8_t *pinned = calloc(mf->block_count ? mf->block_count : 1u, 1);
    int changed = 0;

    if (!pinned) {
        fputs("zicc: out of memory in carry_join_value_in_a\n", stderr);
        exit(EXIT_FAILURE);
    }

    // The entry and blocks reached through pushed addresses have callers the CFG does not list
    mark_pinned_blocks(mf, pinned);
    compute_liveness(mf, &li);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *join = mf->blocks[bi];
        MirInst *first = join->first;
        MirInst *producers[8];
        uint32_t live;
        uint64_t live_dp;
        int only_guard = join->pred_count == 1u;
        int store;
        int scratch;
        int from_y;
        int usable = 1;

        if (pinned[bi] || !first || !join->pred_count || join->pred_count > 8u ||
            (li.reg_in[bi] & MR_A_ALL)) {
            continue;
        }

        // Loading a destination into X leaves a result in A ready for its store
        if (!only_guard && first->op == M65_LDX &&
            (first->mode == AM_IMM || first->mode == AM_DP || first->mode == AM_ABS) &&
            first->next && first->next->op == M65_TYA) {
            first = first->next;
        }

        from_y = !only_guard && first->op == M65_TYA;
        store = !only_guard && first->op == M65_STX && !first->is_volatile &&
                (first->mode == AM_DP || first->mode == AM_ABS);
        scratch = !only_guard && first->op == M65_LDA && is_private_word(first);

        if (!store && !scratch && !((first->op == M65_TXA || from_y) &&
                        (first->width_req == MW_A16 || (only_guard && first->width_req == MW_A8)))) {
            continue;
        }

        // Registers live right after the first instruction
        live = li.reg_out[bi];
        live_dp = li.dp_out[bi];

        for (MirInst *inst = join->last; inst && inst != first; inst = inst->prev) {
            uint32_t defs;
            uint32_t uses;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= li.reg_in[inst->src.label_block];
                live_dp |= li.dp_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &li, inst, &live, &live_dp, NULL);
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            live = (live & ~defs) | uses;

            if (scratch) {
                uint64_t dp_defs;
                uint64_t dp_uses;

                dp_liveness_bytes(inst, defs, uses, &dp_defs, &dp_uses);
                live_dp = (live_dp & ~dp_defs) | dp_uses;
            }
        }

        // The old register or scratch copy must be dead after the join uses the value
        if ((!scratch && (live & (from_y ? MR_Y : MR_X))) ||
            (scratch && (live_dp & dp_operand_bytes(&first->src, 2u))) ||
            (store ? (li.reg_in[bi] & MR_NZ) : (live & MR_NZ))) {
            continue;
        }

        for (uint32_t p = 0; p < join->pred_count && usable; ++p) {
            MirInst *producer = join_value_producer(mf, join->preds[p], bi, only_guard);

            producers[p] = producer;

            if (!producer) {
                usable = 0;
            } else if (scratch) {
                usable = producer->mode == AM_DP && opnd_equal(&producer->src, &first->src) &&
                         ((producer->op == M65_STA && producer->width_req == MW_A16) ||
                          producer->op == M65_STX || producer->op == M65_STY);
            } else {
                usable = (!only_guard && producer->op == (from_y ? M65_TAY : M65_TAX) &&
                          producer->width_req == MW_A16) ||
                         (producer->op == (from_y ? M65_LDY : M65_LDX) &&
                          (producer->mode == AM_IMM || producer->mode == AM_DP || producer->mode == AM_ABS));
            }

            for (uint32_t q = 0; q < p && usable; ++q) {
                usable = producers[q] != producers[p];
            }
        }

        if (!usable) {
            continue;
        }

        for (uint32_t p = 0; p < join->pred_count; ++p) {
            MirBlock *pred = mf->blocks[join->preds[p]];
            MirInst *producer = producers[p];

            if (producer->op == M65_TAX || producer->op == M65_TAY ||
                (scratch && producer->op == M65_STA)) {
                mir_block_remove(pred, producer);
            } else if (scratch) {
                producer->op = producer->op == M65_STX ? M65_TXA : M65_TYA;
                producer->mode = AM_IMP;
                producer->width_req = MW_A16;
                producer->src = mop_none();
                mir_inst_compute_effects(producer);
            } else {
                producer->op = M65_LDA;
                producer->width_req = MW_A16;
                mir_inst_compute_effects(producer);

                if (only_guard) {
                    sink_guarded_index_save(pred, join, producer, &li);
                }
            }
        }

        if (store) {
            first->op = M65_STA;
            first->width_req = MW_A16;
            mir_inst_compute_effects(first);
        } else {
            mir_block_remove(join, first);
        }

        changed = 1;
        free_liveness(&li);
        compute_liveness(mf, &li);
    }

    free_liveness(&li);
    free(pinned);
    return changed;
}

// XOR one byte of a register word without building a second word in scratch
static int fold_high_byte_xor(MirBlock *block, MirInst *combine, uint32_t live, uint64_t live_bytes)
{
    MirInst *save = combine->prev;
    MirInst *swap = save ? save->prev : NULL;
    MirInst *mask = swap ? swap->prev : NULL;
    MirInst *read = mask ? mask->prev : NULL;

    if (combine->op != M65_EOR || !is_private_word(combine) || (live & MR_NZ) ||
        (live_bytes & dp_operand_bytes(&combine->src, 2u)) ||
        !save || save->op != M65_STY || !is_private_word(save) ||
        !opnd_equal(&save->src, &combine->src) || !swap || swap->op != M65_XBA ||
        !mask || mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
        mask->src.sym || mask->src.imm != 0x00FF ||
        !read || read->op != M65_LDA || read->mode == AM_IMM || read->width_req != MW_A8 ||
        read->is_volatile || !mir_op_mode_valid(M65_EOR, read->mode)) {
        return 0;
    }

    mask->op = M65_TYA;
    mask->mode = AM_IMP;
    mask->src = mop_none();
    swap->width_req = MW_ANY;
    read->op = M65_EOR;
    combine->op = M65_XBA;
    combine->mode = AM_IMP;
    combine->width_req = MW_ANY;
    combine->src = mop_none();

    mir_inst_compute_effects(read);
    mir_inst_compute_effects(mask);
    mir_inst_compute_effects(swap);
    mir_inst_compute_effects(combine);
    mir_block_remove(block, save);
    mir_block_remove(block, read);
    mir_block_insert_after(block, swap, read);
    return 1;
}

static int fold_dp_byte_staging(MirFunc *mf, const MirLiveInfo *li)
{
    uint32_t bi;
    int changed = 0;

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirInst *inst = block->last;
        uint64_t live = li->dp_out[bi];
        uint32_t live_regs = li->reg_out[bi];

        while (inst) {
            MirInst *prev;
            uint64_t defs;
            uint64_t uses;
            uint32_t d;
            uint32_t u;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= li->dp_in[inst->src.label_block];
                live_regs |= li->reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, li, inst, &live_regs, &live, NULL);
            }

            if (fold_high_byte_xor(block, inst, live_regs, live) ||
                fold_masked_byte_step(block, inst, live_regs, live) ||
                fold_staged_shift_xor(block, inst, live_regs, live) ||
                fold_staged_compare(block, inst, live) || fold_staged_byte(inst, live_regs, live) ||
                fold_indexed_byte_staging(block, inst, live) || fold_packed_word(block, inst, live_regs, live)) {
                changed = 1;
            }

            prev = inst->prev;
            inst_liveness_du(mf, inst, &d, &u);
            dp_liveness_bytes(inst, d, u, &defs, &uses);

            if (inst->mode == AM_DP && defs && !(defs & live) &&
                (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) &&
                inst_can_delete_if_dead(mf, inst)) {
                mir_block_remove(block, inst);
                changed = 1;
            } else {
                live = (live & ~defs) | uses;
                live_regs = (live_regs & ~d) | u;
            }

            inst = prev;
        }
    }

    return changed;
}

static int prev_sets_nz_from_a(const MirInst *inst, MirWidthReq wreq)
{
    if (inst->width_req != wreq) {
        return 0;
    }

    switch (inst->op) {
    case M65_LDA:
    case M65_AND:
    case M65_ORA:
    case M65_EOR:
    case M65_ADC:
    case M65_SBC:
    case M65_TXA:
    case M65_TYA:
    case M65_PLA:
    case M65_TSC:
    case M65_TDC:
        return 1;
    case M65_TAX:
    case M65_TAY:
        return wreq == MW_A16;
    case M65_INC:
    case M65_DEC:
    case M65_ASL:
    case M65_LSR:
    case M65_ROL:
    case M65_ROR:
        return inst->mode == AM_ACC;
    default:
        return 0;
    }
}

static int predecessor_sets_load_flags(const MirBlock *pred, uint32_t target, const MirInst *load)
{
    const MirInst *write = pred->last;

    if (!write || has_branch_before(pred, write, target)) {
        return 0;
    }

    if (write->op == M65_BRA && write->src.kind == MOP_LABEL && write->src.label_block == target) {
        write = write->prev;
    } else if (pred->id + 1u != target || mir_op_is_branch(write->op) ||
               mir_op_is_terminator(write->op)) {
        return 0;
    }

    if (!write || write->mode != load->mode || write->width_req != load->width_req ||
        write->is_volatile || !opnd_equal(&write->src, &load->src)) {
        return 0;
    }

    return write->op == M65_INC || write->op == M65_DEC ||
           (write->op == M65_STA && write->prev && prev_sets_nz_from_a(write->prev, load->width_req));
}

// Does this compare read the register that holds the sum
static int compares_register(const MirInst *compare, MirOp copy)
{
    if (copy == M65_TAX) {
        return compare->op == M65_CPX;
    }

    if (copy == M65_TAY) {
        return compare->op == M65_CPY;
    }

    return compare->op == M65_CMP && compare->width_req == MW_A16;
}

// A word sum is below one of its addends exactly when the add carried out
static int is_addend_operand(const MirInst *compare, const MirInst *add, const MirInst *known)
{
    if (compare->is_volatile || compare->mode != add->mode || !opnd_equal(&compare->src, &add->src)) {
        return known && !compare->is_volatile && compare->mode == known->mode &&
               opnd_equal(&compare->src, &known->src);
    }

    return compare->mode == AM_IMM || compare->mode == AM_DP || compare->mode == AM_ABS;
}

// clc; adc m; [tax]; cmp addend; bcs/bcc  ->  clc; adc m; [tax]; bcc/bcs
static int test_sum_with_add_carry(MirFunc *mf)
{
    MirLiveInfo li = {0};
    int have_liveness = 0;
    int changed = 0;

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *add = block->first; add; add = add->next) {
            MirInst *clear = add->prev;
            MirInst *before = clear ? clear->prev : NULL;
            MirInst *copy = add->next;
            MirInst *compare;
            MirInst *branch;
            const MirInst *known = NULL;
            MirOp copy_op = M65_NOP;
            uint32_t live;

            if (add->op != M65_ADC || add->width_req != MW_A16 || add->is_volatile ||
                !clear || clear->op != M65_CLC || !copy) {
                continue;
            }

            // A location that held the accumulator's addend before the add
            if (before && before->op == M65_TXA && before->width_req == MW_A16 &&
                before->prev && before->prev->op == M65_STX && !before->prev->is_volatile &&
                (before->prev->mode == AM_DP || before->prev->mode == AM_ABS)) {
                known = before->prev;
            } else if (before && (before->op == M65_LDA || before->op == M65_STA) &&
                       before->width_req == MW_A16 && !before->is_volatile &&
                       (before->mode == AM_DP || before->mode == AM_ABS)) {
                known = before;
            }

            if ((copy->op == M65_TAX || copy->op == M65_TAY) && copy->width_req == MW_A16) {
                copy_op = copy->op;
                compare = copy->next;
            } else {
                compare = copy;
            }

            branch = compare ? compare->next : NULL;

            if (!compare || !branch || (branch->op != M65_BCS && branch->op != M65_BCC) ||
                branch->src.kind != MOP_LABEL || branch->src.label_block >= mf->block_count ||
                !compares_register(compare, copy_op) || !is_addend_operand(compare, add, known)) {
                continue;
            }

            if (!have_liveness) {
                compute_liveness(mf, &li);
                have_liveness = 1;
            }

            live = li.reg_out[bi] | li.reg_in[branch->src.label_block];

            for (const MirInst *inst = block->last; inst != branch; inst = inst->prev) {
                uint32_t defs, uses;

                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                    inst->src.label_block < mf->block_count) {
                    live |= li.reg_in[inst->src.label_block];
                } else {
                    merge_jtab_liveness(mf, &li, inst, &live, NULL, NULL);
                }

                inst_liveness_du(mf, inst, &defs, &uses);
                live = (live & ~defs) | uses;
            }

            // Later code must not read the compare's flags, whose carry has the opposite sense
            if (live & (MR_NZ | MR_C)) {
                continue;
            }

            branch->op = branch->op == M65_BCS ? M65_BCC : M65_BCS;
            mir_inst_compute_effects(branch);
            mir_block_remove(block, compare);
            free_liveness(&li);
            have_liveness = 0;
            changed = 1;
        }
    }

    if (have_liveness) {
        free_liveness(&li);
    }

    return changed;
}

static void reuse_memory_update_flags(MirFunc *mf)
{
    MirLiveInfo li = {0};
    uint8_t *pinned = NULL;

    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirInst *load = block->first;
        uint32_t pred;
        uint32_t live;

        if (!load || load->op != M65_LDA || load->mode != AM_ABS ||
            load->src.kind != MOP_SYM || load->is_volatile ||
            (load->width_req != MW_A8 && load->width_req != MW_A16) ||
            !load->next || (load->next->op != M65_BEQ && load->next->op != M65_BNE)) {
            continue;
        }

        if (!pinned) {
            pinned = calloc(mf->block_count, sizeof *pinned);

            if (!pinned) {
                fputs("zicc: out of memory checking memory update flags\n", stderr);
                exit(EXIT_FAILURE);
            }

            mark_pinned_blocks(mf, pinned);
            compute_liveness(mf, &li);
        }

        if (pinned[bi] || !block->pred_count) {
            continue;
        }

        for (pred = 0; pred < block->pred_count; ++pred) {
            if (!predecessor_sets_load_flags(mf->blocks[block->preds[pred]], bi, load)) {
                break;
            }
        }

        if (pred != block->pred_count) {
            continue;
        }

        live = li.reg_out[bi];

        for (const MirInst *inst = block->last; inst != load; inst = inst->prev) {
            uint32_t defs, uses;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= li.reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &li, inst, &live, NULL, NULL);
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            live = (live & ~defs) | uses;
        }

        // Every entry path already set N and Z for the word or byte just written
        if (!(live & MR_A_ALL)) {
            mir_block_remove(block, load);
        }
    }

    if (pinned) {
        free_liveness(&li);
        free(pinned);
    }
}

static int prev_sets_nz_from_x(const MirInst *inst)
{
    return inst->op == M65_LDX || inst->op == M65_TAX || inst->op == M65_TYX ||
           inst->op == M65_INX || inst->op == M65_DEX || inst->op == M65_PLX;
}

static int prev_sets_nz_from_y(const MirInst *inst)
{
    return inst->op == M65_LDY || inst->op == M65_TAY || inst->op == M65_TXY ||
           inst->op == M65_INY || inst->op == M65_DEY || inst->op == M65_PLY;
}

static int inst_preserves_nz_and_reg(const MirInst *inst, uint32_t reg_mask)
{
    if (inst->op == MP_COMMENT || inst->op == M65_CLC || inst->op == M65_SEC) {
        return 1;
    }

    if ((inst->defs | inst->clobbers) & (reg_mask | MR_NZ)) {
        return 0;
    }

    return inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY ||
           inst->op == M65_STZ || inst->op == M65_PHA || inst->op == M65_PHX ||
           inst->op == M65_PHY;
}

static int loads_same_named_object(const MirInst *first, const MirInst *second)
{
    return first && second && first->op == M65_LDA && second->op == M65_LDA &&
           first->mode == AM_ABS && second->mode == AM_ABS &&
           !first->is_volatile && !second->is_volatile && first->src.kind == MOP_SYM &&
           second->src.kind == MOP_SYM && first->src.sym && second->src.sym &&
           mir_user_symbol(first->src.sym) &&
           strcmp(first->src.sym, second->src.sym) == 0;
}

// Two adjacent ordinary bytes are both zero exactly when their word is zero
static int fold_adjacent_byte_guards(MirBlock *block, MirInst *branch, uint32_t live_after)
{
    MirInst *second = branch->prev;
    MirInst *first_branch = second ? second->prev : NULL;
    MirInst *first = first_branch ? first_branch->prev : NULL;
    int64_t distance;

    if (branch->op != M65_BNE || branch->src.kind != MOP_LABEL ||
        (live_after & (MR_A_ALL | MR_NZ)) || !first || first_branch->op != M65_BNE ||
        !opnd_equal(&first_branch->src, &branch->src) ||
        first->width_req != MW_A8 || second->width_req != MW_A8 ||
        !loads_same_named_object(first, second)) {
        return 0;
    }

    distance = (int64_t)first->src.offset - second->src.offset;

    if (distance != 1 && distance != -1) {
        return 0;
    }

    if (distance < 0) {
        second->src = first->src;
    }

    second->width_req = MW_A16;
    mir_inst_compute_effects(second);
    mir_block_remove(block, first);
    mir_block_remove(block, first_branch);
    return 1;
}

// The previous zero check already tested the high byte of this overlapping word
static int guarded_high_byte_is_zero(const MirInst *load)
{
    const MirInst *guard = load ? load->prev : NULL;
    const MirInst *tested = guard ? guard->prev : NULL;

    return tested && guard->op == M65_BNE && guard->src.kind == MOP_LABEL &&
           load->width_req == MW_A16 && tested->width_req == MW_A16 &&
           loads_same_named_object(tested, load) &&
           (int64_t)tested->src.offset - load->src.offset == 1;
}

// A load or ALU result already puts its high bit in N
static int fold_sign_mask_branch(MirBlock *block, MirInst *branch, uint32_t live_after)
{
    MirInst *mask = branch->prev;
    MirInst *producer;
    MirWidthReq sign_width;

    if ((branch->op != M65_BEQ && branch->op != M65_BNE) || !mask ||
        (mask->op != M65_AND && mask->op != M65_BIT) ||
        mask->mode != AM_IMM || mask->src.sym || (live_after & MR_Z)) {
        return 0;
    }

    if (mask->op == M65_AND && (live_after & (MR_A_ALL | MR_N))) {
        return 0;
    }

    if (mask->src.imm == 0x0080) {
        sign_width = MW_A8;
    } else if (mask->src.imm == 0x8000 && mask->width_req == MW_A16) {
        sign_width = MW_A16;
    } else {
        return 0;
    }

    producer = mask->prev;

    while (producer && inst_preserves_nz_and_reg(producer, MR_A)) {
        producer = producer->prev;
    }

    if (!producer || !prev_sets_nz_from_a(producer, sign_width)) {
        return 0;
    }

    branch->op = branch->op == M65_BEQ ? M65_BPL : M65_BMI;
    mir_inst_compute_effects(branch);
    mir_block_remove(block, mask);
    return 1;
}

typedef struct {
    int valid;
    MirMode mode;
    MirOpnd opnd;
    MirWidthReq wreq;
    int nz_valid;
} RegTrack;

static int may_write_private_word(const MirInst *inst)
{
    if (inst->mode == AM_STACK) {
        return 0;
    }

    if ((inst->mode == AM_ABS || inst->mode == AM_LONG || inst->mode == AM_DP) &&
        inst->src.kind == MOP_SYM && inst->src.sym && mir_user_symbol(inst->src.sym) &&
        inst->src.offset == 0) {
        return 0;
    }

    // An in-bounds element store of a user array never reaches the compiler's scratch words
    if ((inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y || inst->mode == AM_LONG_X) &&
        inst->src.kind == MOP_SYM && inst->src.sym && mir_user_symbol(inst->src.sym) &&
        inst->src.offset >= 0) {
        return 0;
    }

    return inst->mode != AM_IMP || inst->op == MP_MVN || inst->op == MP_RAW;
}

typedef struct {
    RegTrack a;
    RegTrack x;
    RegTrack y;
    MirWidthReq a_nz_wreq;
    int a_eq_x;
    int a_eq_y;
    int seen;
} IncomingRegisters;

static void merge_edge_register(RegTrack *incoming, const RegTrack *value, int seen)
{
    if (!seen) {
        *incoming = *value;
    } else if (!value->valid || value->mode != incoming->mode || value->wreq != incoming->wreq ||
               !opnd_equal(&value->opnd, &incoming->opnd)) {
        incoming->valid = 0;
        incoming->nz_valid = 0;
    } else {
        incoming->nz_valid &= value->nz_valid;
    }
}

static void record_register_edge(const MirFunc *mf, IncomingRegisters *incoming, const uint8_t *unknown_entry,
                                 uint32_t target, const RegTrack *a, const RegTrack *x, const RegTrack *y,
                                 int a_eq_x, int a_eq_y, MirWidthReq a_nz_wreq)
{
    IncomingRegisters *edge;

    if (target >= mf->block_count || unknown_entry[target]) {
        return;
    }

    edge = &incoming[target];

    merge_edge_register(&edge->a, a, edge->seen);
    merge_edge_register(&edge->x, x, edge->seen);
    merge_edge_register(&edge->y, y, edge->seen);
    edge->a_eq_x = a_eq_x && (!edge->seen || edge->a_eq_x);
    edge->a_eq_y = a_eq_y && (!edge->seen || edge->a_eq_y);
    edge->a_nz_wreq = !edge->seen || edge->a_nz_wreq == a_nz_wreq ? a_nz_wreq : MW_ANY;
    edge->seen = 1;
}

static int next_overwrites_nz(const MirInst *inst)
{
    unsigned remaining = 4;

    for (; inst && remaining; inst = inst->next, --remaining) {
        if ((inst->uses & MR_NZ) || inst->op == MP_RAW || mir_op_is_branch(inst->op)) {
            return 0;
        }

        if ((inst->defs & MR_NZ) == MR_NZ) {
            return 1;
        }

        if (mir_op_is_terminator(inst->op)) {
            return inst->op == M65_RTS || inst->op == M65_RTL;
        }
    }

    return 0;
}

static int tracks_dp_word(const RegTrack *value, const MirOpnd *operand)
{
    return value->valid && value->mode == AM_DP && opnd_equal(&value->opnd, operand);
}

static void track_invalidate_on_inst(RegTrack *rt, const MirInst *inst, uint32_t reg_bit)
{
    uint32_t all_defs = inst->defs | inst->clobbers;

    if (!rt->valid) {
        rt->nz_valid = 0;
        return;
    }

    if (all_defs & MR_NZ) {
        rt->nz_valid = 0;
    }

    if (all_defs & reg_bit) {
        rt->valid = 0;
        rt->nz_valid = 0;
        return;
    }

    // Invalidate tracked operand if memory or its DP/index register was modified
    if (rt->mode == AM_DP && rt->opnd.kind == MOP_DP_SLOT) {
        uint32_t mask = mir_dp_access_mask(&rt->opnd, rt->wreq == MW_A8 ? 1u : 2u);

        if ((all_defs & mask) || ((all_defs & MR_MEM) && may_write_private_word(inst))) {
            rt->valid = 0;
            rt->nz_valid = 0;
        }
    } else if (rt->mode == AM_IMM) {
        // Immediates are never invalidated by memory writes
    } else {
        if (all_defs & MR_MEM) {
            rt->valid = 0;
            rt->nz_valid = 0;
        }

        if ((rt->mode == AM_STACK || rt->mode == AM_IND_STACK_Y) &&
            (inst->stack_delta != 0 || (all_defs & MR_S))) {
            rt->valid = 0;
            rt->nz_valid = 0;
        }

        if ((rt->mode == AM_ABS_X || rt->mode == AM_DP_X || rt->mode == AM_LONG_X) &&
            (all_defs & MR_X)) {
            rt->valid = 0;
            rt->nz_valid = 0;
        }

        if ((rt->mode == AM_ABS_Y || rt->mode == AM_DP_Y ||
             rt->mode == AM_IND_DP_Y || rt->mode == AM_IND_LONG_Y ||
             rt->mode == AM_IND_STACK_Y) &&
            (all_defs & MR_Y)) {
            rt->valid = 0;
            rt->nz_valid = 0;
        }
    }
}

static void track_accumulator_store(RegTrack *value, const MirInst *store)
{
    // An aliasing byte store still writes the same low byte that we remember
    if (value->valid && value->mode == AM_DP && value->opnd.kind == MOP_DP_SLOT &&
        value->wreq == MW_A8 && store->width_req == MW_A8) {
        return;
    }

    track_invalidate_on_inst(value, store, MR_A);
}

static int fold_swapped_byte_mask(MirBlock *block, MirInst *mask, uint32_t live_after)
{
    const MirInst *scan = mask->prev;
    unsigned before;

    if (mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
        mask->src.sym || mask->is_volatile || (live_after & MR_NZ) ||
        (mask->src.imm != 0xFF && mask->src.imm != 0xFF00) || !scan || scan->op != M65_XBA) {
        return 0;
    }

    before = (unsigned)mask->src.imm ^ 0xFFFFu;

    // XBA exchanges the two bytes, so a cleared byte stays cleared on the other side
    for (scan = scan->prev; scan; scan = scan->prev) {
        if (scan->width_req == MW_A16 && (scan->op == M65_AND || scan->op == M65_LDA) &&
            scan->mode == AM_IMM && !scan->src.sym && ((unsigned)scan->src.imm & ~before & 0xFFFFu) == 0u) {
            mir_block_remove(block, mask);
            return 1;
        }

        if (((scan->defs | scan->clobbers) & MR_A) || scan->op == MP_RAW ||
            mir_op_is_terminator(scan->op)) {
            return 0;
        }
    }

    return 0;
}

static int discard_mask_before_shift(MirBlock *block, const MirInst *mask, uint32_t live_after)
{
    const MirInst *shift = mask->prev;
    MirInst *first = shift ? shift->prev : NULL;
    unsigned needed;
    unsigned top;

    if (mask->op != M65_AND || mask->mode != AM_IMM || mask->src.kind != MOP_IMM ||
        (mask->width_req != MW_A8 && mask->width_req != MW_A16) ||
        !first || shift->mode != AM_ACC || shift->width_req != mask->width_req ||
        (shift->op != M65_ASL && shift->op != M65_LSR) ||
        first->op != M65_AND || first->mode != AM_IMM || first->src.kind != MOP_IMM ||
        first->width_req != mask->width_req || first->is_volatile) {
        return 0;
    }

    top = mask->width_req == MW_A8 ? 0x80u : 0x8000u;
    needed = (unsigned)mask->src.imm & ((top << 1u) - 1u);

    // Trace the last mask's visible bits and the shift's carry back to their sources
    if (shift->op == M65_ASL) {
        needed >>= 1u;
        needed |= (live_after & MR_C) ? top : 0u;
    } else {
        needed = (needed & (top - 1u)) << 1u;
        needed |= (live_after & MR_C) ? 1u : 0u;
    }

    if (needed & ~(unsigned)first->src.imm) {
        return 0;
    }

    mir_block_remove(block, first);
    return 1;
}

static int discard_mask_before_add(MirBlock *block, const MirInst *mask, uint32_t live_after)
{
    const MirInst *add = mask->prev;
    const MirInst *carry = add ? add->prev : NULL;
    MirInst *first = carry ? carry->prev : NULL;
    unsigned needed;

    if (mask->op != M65_AND || mask->mode != AM_IMM || mask->src.kind != MOP_IMM ||
        mask->width_req != MW_A16 || (live_after & (MR_C | MR_V)) ||
        !first || (add->op != M65_ADC && add->op != M65_SBC) || add->width_req != MW_A16 ||
        carry->op != (add->op == M65_ADC ? M65_CLC : M65_SEC) ||
        first->op != M65_AND || first->mode != AM_IMM || first->src.kind != MOP_IMM ||
        first->width_req != MW_A16 || first->is_volatile) {
        return 0;
    }

    // A lower bit can carry into the result, but a higher bit cannot carry back down
    needed = (unsigned)mask->src.imm & 0xffffu;
    needed |= needed >> 1u;
    needed |= needed >> 2u;
    needed |= needed >> 4u;
    needed |= needed >> 8u;

    if (needed & ~(unsigned)first->src.imm) {
        return 0;
    }

    mir_block_remove(block, first);
    return 1;
}


// Use the original memory operand when a scratch store only stages it for a comparison
static int swap_saved_equality_operands(MirBlock *block, MirInst *cmp, uint32_t live_after)
{
    MirInst *load = cmp->prev;
    MirInst *save = load ? load->prev : NULL;

    if (cmp->op != M65_CMP || cmp->mode != AM_DP || cmp->src.kind != MOP_DP_SLOT ||
        cmp->is_volatile || !save || save->op != M65_STA || save->mode != AM_DP ||
        !(save->defs & MR_ALL_DP) || !opnd_equal(&save->src, &cmp->src) ||
        load->op != M65_LDA || load->aux || !mir_op_mode_valid(M65_CMP, load->mode) || load->is_volatile ||
        save->width_req != cmp->width_req || load->width_req != cmp->width_req ||
        (live_after & (MR_A_ALL | MR_N | MR_C))) {
        return 0;
    }

    // The saved value is still in A and equality is symmetric
    cmp->mode = load->mode;
    cmp->src = load->src;
    cmp->is_frame_access = load->is_frame_access;
    mir_inst_compute_effects(cmp);
    mir_block_remove(block, load);
    return 1;
}

static MirInst *scaled_index_source(MirInst *index)
{
    MirInst *scale = index->prev;
    MirInst *src = scale ? scale->prev : NULL;

    if (index->op != M65_TAX || index->width_req != MW_A16 || index->is_volatile ||
        !scale || scale->op != M65_ASL || scale->mode != AM_ACC || scale->width_req != MW_A16 ||
        scale->is_volatile || !src || src->op != M65_TYA || src->width_req != MW_A16 || src->is_volatile) {
        return NULL;
    }

    return src;
}

// Keep the earlier X or Y value when the intervening instructions preserve both
static MirInst *repeated_index_setup(MirInst *inst, uint32_t live)
{
    MirInst *first = inst;
    unsigned distance = 0;

    if (inst->is_volatile || (live & MR_NZ)) {
        return NULL;
    }

    if (inst->op == M65_TAX) {
        first = scaled_index_source(inst);

        if (!first || (live & (MR_A_ALL | MR_C))) {
            return NULL;
        }
    } else if (inst->op != M65_TYX && inst->op != M65_TXY) {
        return NULL;
    }

    for (MirInst *past = first->prev; past && distance < 48u; past = past->prev, ++distance) {
        if (first == inst && (past->op == M65_TYX || past->op == M65_TXY)) {
            return first;
        }

        if (inst->op == M65_TAX && past->op == M65_TAX && scaled_index_source(past)) {
            return first;
        }

        if (past->op >= M65_BRA || past->op == M65_SEP || past->op == M65_REP ||
            past->op == M65_PLP || ((past->defs | past->clobbers) & (MR_X | MR_Y))) {
            break;
        }
    }

    return NULL;
}


// The low-word compare and branch leave both index registers intact
static int test_unchanged_index(MirInst *inst, uint32_t live)
{
    MirInst *branch = inst->prev;
    MirInst *cmp = branch ? branch->prev : NULL;
    MirInst *save = cmp ? cmp->prev : NULL;
    int from_x;
    MirOp replacement;

    if (!cmp || cmp->op != M65_CMP || (branch->op != M65_BNE && branch->op != M65_BEQ)) {
        return 0;
    }

    if (save && ((inst->op == M65_TYX && save->op == M65_TXY) ||
                 (inst->op == M65_TXY && save->op == M65_TYX))) {
        from_x = save->op == M65_TXY;
        replacement = save->op;

        if (cmp->width_req == MW_A16 && !(live & (MR_A_ALL | (from_x ? MR_Y : MR_X)))) {
            replacement = from_x ? M65_TXA : M65_TYA;
        }
    } else {
        if (cmp->width_req != MW_A16 || (live & MR_A_ALL)) {
            return 0;
        }

        if (save && ((inst->op == M65_LDX && save->op == M65_STX) ||
                     (inst->op == M65_LDY && save->op == M65_STY)) &&
            inst->mode == AM_DP && save->mode == AM_DP && (inst->uses & MR_ALL_DP) &&
            !inst->is_volatile && opnd_equal(&inst->src, &save->src)) {
            from_x = inst->op == M65_LDX;
        } else if ((inst->op == M65_CPX || inst->op == M65_CPY) && inst->mode == AM_IMM &&
                   !inst->src.sym && inst->src.imm == 0 && !(live & MR_C)) {
            from_x = inst->op == M65_CPX;
        } else {
            return 0;
        }

        replacement = from_x ? M65_TXA : M65_TYA;
    }

    inst->op = replacement;
    inst->mode = AM_IMP;
    inst->src = mop_none();
    inst->width_req = (replacement == M65_TXA || replacement == M65_TYA) ? MW_A16 : MW_ANY;
    mir_inst_compute_effects(inst);
    return 1;
}

static MirInst *repeated_y_index_start(MirFunc *mf, MirBlock *block, MirInst *last, uint32_t live_after,
                                       int allow_predecessor)
{
    MirInst *first = last->prev;
    MirInst *old;
    MirInst *current;

    if (!first || (live_after & MR_NZ)) {
        return NULL;
    }

    if (last->op == M65_INX || last->op == M65_DEX) {
        if (first->op != M65_TYX) {
            return NULL;
        }
    } else if (last->op == M65_TAX) {
        if ((live_after & (MR_A_ALL | MR_C | MR_V)) || first->op != M65_ADC ||
            first->width_req != MW_A16 || first->mode != AM_IMM || !first->prev ||
            first->prev->op != M65_CLC || !first->prev->prev) {
            return NULL;
        }

        first = first->prev->prev;

        if (first->op != M65_TYA || first->width_req != MW_A16) {
            return NULL;
        }
    } else {
        return NULL;
    }

    // A conditional branch can leave the block but cannot enter its middle
    old = first->prev;

    if (!old && allow_predecessor && block->pred_count == 1u && block->preds[0] < block->id) {
        const MirBlock *pre = mf->blocks[block->preds[0]];
        const MirInst *end = pre->last;

        // Only the last jump or fallthrough may deliver the predecessor's X value
        if (end && !has_branch_before(pre, end, block->id)) {
            if (end->op == M65_BRA && end->src.kind == MOP_LABEL && end->src.label_block == block->id) {
                old = end->prev;
            } else if (!mir_op_is_terminator(end->op) && pre->id + 1u == block->id) {
                old = pre->last;
            }
        }
    }

    for (; old; old = old->prev) {
        uint32_t defs = old->defs | old->clobbers;

        if (mir_op_is_terminator(old->op) || old->op == M65_JML || old->op == M65_JSR ||
            old->op == M65_JSL || old->op == MP_CALL || old->op == MP_RAW || old->op == M65_PLP ||
            old->op == M65_SEP || old->op == M65_REP || old->op == M65_SED ||
            old->op == M65_CLD || (defs & MR_Y)) {
            return NULL;
        }

        if (defs & MR_X) {
            break;
        }
    }

    // Equal word calculations from the same unchanged Y leave the same value in X
    for (current = last; current != first->prev; current = current->prev) {
        if (!old || current->is_volatile || old->is_volatile ||
            current->op != old->op || current->mode != old->mode ||
            current->width_req != old->width_req || !opnd_equal(&current->src, &old->src)) {
            return NULL;
        }

        old = old->prev;
    }

    return first;
}

static MirInst *relocated_index_source(MirInst *transfer)
{
    MirInst *add = transfer->prev;
    MirInst *carry = add ? add->prev : NULL;
    MirInst *source;

    if (transfer->op != M65_TAX || !add || add->op != M65_ADC || add->width_req != MW_A16 ||
        add->mode != AM_IMM || !add->src.sym || add->src.sym_mod != SYM_MOD_LOWORD ||
        !carry || carry->op != M65_CLC || !carry->prev) {
        return NULL;
    }

    source = carry->prev;

    if (source->width_req != MW_A16 || source->is_volatile) {
        return NULL;
    }

    if (source->op == M65_TYA || (source->op == M65_LDA && source->mode == AM_DP &&
        source->src.kind == MOP_DP_SLOT && (source->uses & MR_ALL_DP) && !(source->src.dp_addr & 1u))) {
        return source;
    }

    return NULL;
}

static int reuse_previous_wrapped_address(MirFunc *mf, MirBlock *block, MirInst *transfer,
                                          uint32_t live_after)
{
    MirInst *source = relocated_index_source(transfer);
    MirInst *older;
    MirInst *old_source;
    uint32_t source_mask;
    int delta;

    if (!source || (live_after & (MR_A_ALL | MR_C | MR_V))) {
        return 0;
    }

    // X already holds the same index plus the earlier low-word relocation
    source_mask = source->op == M65_TYA ? MR_Y : source->uses & MR_ALL_DP;

    for (older = source->prev; older; older = older->prev) {
        uint32_t defs = older->defs | older->clobbers;

        // A conditional exit leaves X and the saved index unchanged on the fallthrough path
        if (is_cond_branch(older->op)) {
            continue;
        }

        if (mir_op_is_branch(older->op) || mir_op_is_terminator(older->op) ||
            older->op == MP_CALL || older->op == M65_JSR || older->op == M65_JSL || older->op == MP_RAW ||
            (defs & source_mask)) {
            return 0;
        }

        if (defs & MR_X) {
            break;
        }

        if (source_mask != MR_Y && ((defs & MR_MEM) || (older->src.kind == MOP_DP_SLOT &&
            (older->src.dp_addr & 1u) && (defs & (MR_ALL_DP | MR_DP_CTR))))) {
            return 0;
        }
    }

    old_source = older ? relocated_index_source(older) : NULL;

    if (!old_source || old_source->op != source->op || !opnd_equal(&old_source->src, &source->src) ||
        strcmp(older->prev->src.sym, transfer->prev->src.sym)) {
        return 0;
    }

    delta = (int16_t)(uint16_t)((uint32_t)transfer->prev->src.offset - (uint32_t)older->prev->src.offset);

    if (!delta || delta < -4 || delta > 4) {
        return 0;
    }

    mir_block_remove(block, transfer->prev);
    mir_block_remove(block, transfer->prev);
    mir_block_remove(block, source);
    transfer->op = delta > 0 ? M65_INX : M65_DEX;
    transfer->mode = AM_IMP;
    transfer->width_req = MW_ANY;
    mir_inst_compute_effects(transfer);

    while (delta < -1 || delta > 1) {
        mir_block_insert_before(block, transfer, mir_inst_create(mf, transfer->op, AM_IMP, MW_ANY, mop_none()));
        delta += delta > 0 ? -1 : 1;
    }

    return 1;
}

// An index register holds the same starting value on both sides of the carry clear
static MirInst *word_add_index(const MirInst *add, MirInst **before)
{
    MirInst *last;
    MirInst *first;
    MirInst *transfer;

    if (!add || add->op != M65_ADC || add->width_req != MW_A16 || add->mode != AM_IMM ||
        add->src.kind != MOP_IMM || add->src.sym) {
        return NULL;
    }

    last = add->prev;
    first = last ? last->prev : NULL;

    if (!first || (first->op != M65_CLC && last->op != M65_CLC)) {
        return NULL;
    }

    transfer = first->op == M65_CLC ? last : first;

    if (transfer->width_req != MW_A16 ||
        (transfer->op != M65_TXA && transfer->op != M65_TYA &&
         transfer->op != M65_TAX && transfer->op != M65_TAY)) {
        return NULL;
    }

    if (before) {
        *before = first->prev;
    }

    return transfer;
}

static int reuse_previous_sum(MirBlock *b, MirInst *add, uint32_t live_after)
{
    MirInst *prior;
    MirInst *transfer;
    MirInst *base;

    if (live_after & (MR_C | MR_V)) {
        return 0;
    }

    transfer = word_add_index(add, &prior);

    if (!transfer || (transfer->op != M65_TXA && transfer->op != M65_TYA)) {
        return 0;
    }

    while (prior && prior->op == M65_STA) {
        prior = prior->prev;
    }

    base = word_add_index(prior, NULL);

    if (!base || (base->op != transfer->op &&
        base->op != (transfer->op == M65_TXA ? M65_TAX : M65_TAY))) {
        return 0;
    }

    // A still holds the previous sum, so only add the distance to the next one
    add->src.imm = (uint16_t)((uint32_t)add->src.imm - (uint32_t)prior->src.imm);
    mir_block_remove(b, transfer);
    return 1;
}

static int fold_relocated_add(MirBlock *b, MirInst *inst, uint32_t live_after)
{
    MirInst *carry = inst->prev;
    MirInst *first = carry ? carry->prev : NULL;
    const MirOpnd *sym;
    const MirOpnd *imm;

    if (inst->op != M65_ADC || inst->width_req != MW_A16 || inst->mode != AM_IMM ||
        !carry || carry->op != M65_CLC || !first || first->width_req != MW_A16 ||
        (live_after & (MR_C | MR_V))) {
        return 0;
    }

    if ((first->op == M65_INC || first->op == M65_DEC) && first->mode == AM_ACC &&
        inst->src.sym && inst->src.sym_mod == SYM_MOD_LOWORD) {
        int step = first->op == M65_INC ? 1 : -1;

        inst->src.offset = (int16_t)((uint32_t)inst->src.offset + (uint32_t)step);
        mir_block_remove(b, first);
        return 1;
    }

    if (first->op != M65_ADC || first->mode != AM_IMM) {
        return 0;
    }

    sym = first->src.sym ? &first->src : &inst->src;
    imm = first->src.sym ? &inst->src : &first->src;

    if (!sym->sym || sym->sym_mod != SYM_MOD_LOWORD || imm->sym ||
        imm->kind != MOP_IMM) {
        return 0;
    }

    // The data-bank address wraps at 16 bits before it is used as an index
    {
        const uint16_t combined = (uint16_t)((uint32_t)sym->offset + (uint32_t)imm->imm);

        inst->src = *sym;
        inst->src.offset = (int16_t)combined;
    }

    mir_block_remove(b, carry);
    mir_block_remove(b, first);
    mir_inst_compute_effects(inst);
    return 1;
}

// Keep X on a frequently reused base when the intervening accesses can use Y
static int keep_index_across_accesses(MirBlock *block, MirInst *reload, uint32_t live)
{
    MirInst *access;
    MirInst *other = NULL;
    uint32_t source_slot = reload->uses & MR_ALL_DP;

    if (reload->op != M65_LDX || reload->mode != AM_DP || reload->src.kind != MOP_DP_SLOT ||
        reload->is_volatile || !source_slot || (reload->src.dp_addr & 1u) ||
        (live & (MR_NZ | MR_Y))) {
        return 0;
    }

    for (access = reload->prev; access; access = access->prev) {
        uint32_t writes = access->defs | access->clobbers;

        if (access->op == MP_RAW || access->op == MP_CALL || access->op == M65_JSR ||
            access->op == M65_JSL || mir_op_is_branch(access->op) ||
            mir_op_is_terminator(access->op) || (writes & source_slot)) {
            return 0;
        }

        if (writes & MR_X) {
            if (access->op != M65_LDX || access->mode != AM_DP || access->is_volatile) {
                return 0;
            }

            if (other) {
                break;
            }

            other = access;
        } else if (!other &&
                   (((access->uses | writes) & MR_Y) ||
                    ((access->uses & MR_X) && (access->mode != AM_ABS_X ||
                                               !mir_op_mode_valid(access->op, AM_ABS_Y))))) {
            return 0;
        }
    }

    if (!access || !opnd_equal(&access->src, &reload->src) ||
        opnd_equal(&other->src, &reload->src)) {
        return 0;
    }

    // A second access to this base covers saving and restoring Y for the function
    for (access = block->first; access; access = access->next) {
        if (access != other && (access->op == M65_LDX || access->op == M65_LDY) &&
            access->mode == other->mode && opnd_equal(&access->src, &other->src)) {
            break;
        }
    }

    if (!access) {
        return 0;
    }

    other->op = M65_LDY;
    mir_inst_compute_effects(other);

    for (access = other->next; access != reload; access = access->next) {
        if (access->mode == AM_ABS_X) {
            access->mode = AM_ABS_Y;
            mir_inst_compute_effects(access);
        }
    }

    mir_block_remove(block, reload);
    return 1;
}

static int indexed_word_access(const MirInst *inst, MirOp op)
{
    return inst && inst->op == op && !inst->is_volatile && inst->width_req == MW_A16 &&
           (inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y);
}

static uint32_t staged_word_slot(const MirInst *save, const MirInst *reload)
{
    if (!save || save->op != M65_STA || save->mode != AM_DP || save->width_req != MW_A16 ||
        save->src.kind != MOP_DP_SLOT || (save->src.dp_addr & 1u) || save->is_volatile ||
        !reload || reload->op != M65_LDA || reload->mode != AM_DP || reload->is_volatile ||
        reload->width_req != MW_A16 || !opnd_equal(&save->src, &reload->src)) {
        return 0;
    }

    return save->defs & MR_ALL_DP;
}

// Capture both source words before either store, even when the two ranges overlap
static int fold_staged_word_pair(MirBlock *block, MirInst *store_high, uint32_t live)
{
    MirInst *load_low, *save_low, *load_high, *save_high;
    MirInst *get_low, *store_low, *get_high;
    uint32_t low_slot, high_slot;

    if (!indexed_word_access(store_high, M65_STA)) {
        return 0;
    }

    get_high = store_high->prev;
    store_low = get_high ? get_high->prev : NULL;

    if (!indexed_word_access(store_low, M65_STA)) {
        return 0;
    }

    get_low = store_low->prev;
    save_high = get_low ? get_low->prev : NULL;

    if (save_high && (save_high->op == M65_LDX || save_high->op == M65_LDY)) {
        if (save_high->is_volatile ||
            (save_high->mode != AM_DP && save_high->mode != AM_IMM &&
             !(save_high->mode == AM_ABS && !may_write_private_word(save_high)))) {
            return 0;
        }

        live |= save_high->uses;
        save_high = save_high->prev;
    }

    load_high = save_high ? save_high->prev : NULL;
    save_low = load_high ? load_high->prev : NULL;
    load_low = save_low ? save_low->prev : NULL;
    low_slot = staged_word_slot(save_low, get_low);
    high_slot = staged_word_slot(save_high, get_high);

    if (!indexed_word_access(load_low, M65_LDA) || !indexed_word_access(load_high, M65_LDA) ||
        !low_slot || !high_slot || low_slot == high_slot || ((low_slot | high_slot) & live)) {
        return 0;
    }

    // Save the second word on the stack so the output stores retain their original order
    mir_block_remove(block, load_high);
    mir_block_insert_before(block, load_low, load_high);
    save_low->op = M65_PHA;
    save_low->mode = AM_IMP;
    save_low->src = mop_none();
    mir_inst_compute_effects(save_low);
    mir_block_remove(block, save_low);
    mir_block_insert_before(block, load_low, save_low);
    mir_block_remove(block, save_high);
    mir_block_remove(block, get_low);
    get_high->op = M65_PLA;
    get_high->mode = AM_IMP;
    get_high->src = mop_none();
    mir_inst_compute_effects(get_high);
    return 1;
}

// Undo a small adjustment in A when the old value would otherwise need a scratch slot
static int restore_before_update(MirFunc *mf, MirBlock *block, MirInst *reload, uint32_t live)
{
    MirInst *store = reload->prev;
    MirInst *step = store ? store->prev : NULL;
    MirInst *save;
    MirOp undo;
    uint32_t slot;
    int twice;

    if (reload->op != M65_LDA || reload->mode != AM_DP || reload->src.kind != MOP_DP_SLOT ||
        reload->is_volatile || reload->width_req != MW_A16 || (reload->src.dp_addr & 1u) ||
        !step || store->op != M65_STA || store->width_req != MW_A16 ||
        step->mode != AM_ACC || step->width_req != MW_A16 ||
        (step->op != M65_INC && step->op != M65_DEC)) {
        return 0;
    }

    slot = reload->uses & MR_ALL_DP;

    if (!slot || (slot & (live | store->uses | store->defs))) {
        return 0;
    }

    twice = step->prev && step->prev->op == step->op && step->prev->mode == AM_ACC &&
            step->prev->width_req == MW_A16;
    save = twice ? step->prev->prev : step->prev;

    if (!save || save->op != M65_STA || save->mode != AM_DP || save->width_req != MW_A16 ||
        save->is_volatile || !opnd_equal(&save->src, &reload->src)) {
        return 0;
    }

    undo = step->op == M65_INC ? M65_DEC : M65_INC;
    reload->op = undo;
    reload->mode = AM_ACC;
    reload->src = mop_none();
    mir_inst_compute_effects(reload);

    if (twice) {
        MirInst *second = mir_inst_create(mf, undo, AM_ACC, MW_A16, mop_none());

        mir_block_insert_before(block, reload, second);
    }

    mir_block_remove(block, save);
    return 1;
}

// A saved word still in another register can satisfy an index load without rereading direct page
static int transfer_saved_index(MirInst *load)
{
    uint32_t registers = MR_A | MR_X | MR_Y;
    uint32_t slot;
    const MirInst *inst;

    if ((load->op != M65_LDX && load->op != M65_LDY) || load->mode != AM_DP ||
        load->src.kind != MOP_DP_SLOT || (load->src.dp_addr & 1u) || load->is_volatile) {
        return 0;
    }

    slot = load->uses & MR_ALL_DP;

    for (inst = load->prev; inst && registers && slot; inst = inst->prev) {
        uint32_t writes = inst_all_reg_defs(inst);
        MirOp op;

        if (inst->is_volatile || inst->op > M65_TYX ||
            !(inst->mode == AM_IMM || inst->mode == AM_IMP ||
              (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT && !(inst->src.dp_addr & 1u)))) {
            return 0;
        }

        if (writes & slot) {
            if (!opnd_equal(&inst->src, &load->src)) {
                return 0;
            }

            if (inst->op == M65_STA && inst->width_req == MW_A16 && (registers & MR_A)) {
                op = load->op == M65_LDX ? M65_TAX : M65_TAY;
            } else if (inst->op == M65_STX && load->op == M65_LDY && (registers & MR_X)) {
                op = M65_TXY;
            } else if (inst->op == M65_STY && load->op == M65_LDX && (registers & MR_Y)) {
                op = M65_TYX;
            } else {
                return 0;
            }

            load->op = op;
            load->mode = AM_IMP;
            load->width_req = (op == M65_TAX || op == M65_TAY) ? MW_A16 : MW_ANY;
            load->src = mop_none();
            mir_inst_compute_effects(load);
            return 1;
        }

        registers &= ~writes;
    }

    return 0;
}

static int carry_on_fallthrough(const MirInst *inst, int previous)
{
    if (inst->op == M65_BCC || inst->op == M65_SEC) {
        return 1;
    }

    if (inst->op == M65_BCS || inst->op == M65_CLC) {
        return 0;
    }

    if (inst->mode == AM_ACC && (inst->width_req == MW_A8 || inst->width_req == MW_A16) &&
        (inst->op == M65_ASL || inst->op == M65_LSR || inst->op == M65_ROL || inst->op == M65_ROR)) {
        const MirInst *mask = inst->prev;
        int left = inst->op == M65_ASL || inst->op == M65_ROL;
        unsigned bit = left ? (inst->width_req == MW_A8 ? 0x80u : 0x8000u) : 1u;
        unsigned top = inst->width_req == MW_A8 ? 0x80u : 0x8000u;

        // Trace the outgoing bit back through shifts in the same direction
        while (mask && bit && bit <= top && mask->mode == AM_ACC &&
               mask->width_req == inst->width_req &&
               (left ? (mask->op == M65_ASL || mask->op == M65_ROL)
                     : (mask->op == M65_LSR || mask->op == M65_ROR))) {
            bit = left ? bit >> 1 : bit << 1;
            mask = mask->prev;
        }

        // A masked-out bit cannot be shifted into carry
        if (bit && bit <= top && mask && mask->op == M65_AND && mask->mode == AM_IMM &&
            mask->width_req == inst->width_req && !mask->src.sym &&
            !((unsigned)mask->src.imm & bit)) {
            return 0;
        }
    }

    if (((inst->defs | inst->clobbers) & MR_C) || inst->op == MP_RAW || inst->op == MP_CALL ||
        inst->op == M65_JSR || inst->op == M65_JSL || inst->op == M65_PLP ||
        inst->op == M65_REP || inst->op == M65_SEP) {
        return -1;
    }

    return previous;
}

// How a predecessor reaches a join with respect to carry. Branches into the join must arrive
// with carry clear, or be the final jump so a clear can go right before it. The fall-through
// edge can always take a clear at the end of the block
typedef struct {
    int usable;
    int some_clear;   // at least one edge already arrives with carry clear
    int clear_jump;   // the final jump needs a clear before it
    int clear_fall;   // the fall-through edge needs a clear at the end
} JoinCarryEdges;

static JoinCarryEdges join_carry_edges(const MirBlock *pred, uint32_t target)
{
    JoinCarryEdges edges = {1, 0, 0, 0};
    int path_c = -1;

    for (const MirInst *ps = pred->first; ps; ps = ps->next) {
        if (mir_op_is_branch(ps->op) && ps->src.kind == MOP_LABEL && ps->src.label_block == target) {
            int c_here = ps->op == M65_BCS ? 1 : ps->op == M65_BCC ? 0 : path_c;

            if (c_here == 0) {
                edges.some_clear = 1;
            } else if (ps == pred->last && (ps->op == M65_BRA || ps->op == M65_JMP || ps->op == M65_BRL)) {
                edges.clear_jump = 1;
            } else {
                edges.usable = 0;
            }
        }

        path_c = carry_on_fallthrough(ps, path_c);
    }

    if (pred->id + 1u == target && (!pred->last || !mir_op_is_terminator(pred->last->op))) {
        if (path_c == 0) {
            edges.some_clear = 1;
        } else {
            edges.clear_fall = 1;
        }
    }

    return edges;
}

// A join that clears carry when some arms already arrive with it clear only needs the clear
// in the other arms, which usually run less often
static void sink_join_clc_into_arms(MirFunc *mf)
{
    uint8_t *pinned = calloc(mf->block_count ? mf->block_count : 1u, sizeof *pinned);

    if (!pinned) {
        return;
    }

    mark_pinned_blocks(mf, pinned);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *join = mf->blocks[bi];
        MirInst *clear = NULL;
        int some_clear = 0;
        int usable = 1;

        // One predecessor can still reach the join twice, by a branch and by falling through
        if (pinned[bi] || join->pred_count == 0u) {
            continue;
        }

        // The clear must come before anything that reads or changes carry
        for (MirInst *mi = join->first; mi; mi = mi->next) {
            if (mi->op == M65_CLC) {
                clear = mi;
                break;
            }

            if ((mi->uses & MR_C) || mir_op_is_branch(mi->op) || mir_op_is_terminator(mi->op) ||
                carry_on_fallthrough(mi, 2) != 2) {
                break;
            }
        }

        if (!clear) {
            continue;
        }

        for (uint32_t pi = 0; pi < join->pred_count && usable; ++pi) {
            const MirBlock *pred = mf->blocks[join->preds[pi]];
            JoinCarryEdges edges = join_carry_edges(pred, bi);

            usable = edges.usable && pred->id != bi;
            some_clear |= edges.some_clear;
        }

        if (!usable || !some_clear) {
            continue;
        }

        for (uint32_t pi = 0; pi < join->pred_count; ++pi) {
            MirBlock *pred = mf->blocks[join->preds[pi]];
            JoinCarryEdges edges = join_carry_edges(pred, bi);

            if (edges.clear_jump) {
                mir_block_insert_before(pred, pred->last,
                                        mir_inst_create(mf, M65_CLC, AM_IMP, MW_ANY, mop_none()));
            }

            if (edges.clear_fall) {
                mir_block_append(pred, mir_inst_create(mf, M65_CLC, AM_IMP, MW_ANY, mop_none()));
            }
        }

        mir_block_remove(join, clear);
    }

    free(pinned);
}

// Four index steps cost more than a word add when a preceding branch supplies carry
// The two instructions before an index add are the transfer and the carry setup, in either order
static int index_step_setup(const MirInst *alu, MirOp transfer)
{
    MirOp flag = alu->op == M65_ADC ? M65_CLC : M65_SEC;
    const MirInst *near = alu->prev;
    const MirInst *far = near->prev;

    return (near->op == flag && far->op == transfer) || (near->op == transfer && far->op == flag);
}

static int keep_four_step_add(const MirInst *add)
{
    const int unchanged = 2;

    if (add->src.imm != 4 || add->op != M65_ADC) {
        return 0;
    }

    const MirInst *start = add->prev->prev;

    // Skip past the transfer and the carry setup, whichever order they come in
    if (start && (start->op == M65_CLC || start->op == M65_TXA || start->op == M65_TYA)) {
        start = start->prev;
    }

    for (const MirInst *scan = start; scan; scan = scan->prev) {
        int carry = carry_on_fallthrough(scan, unchanged);

        if (carry != unchanged) {
            return carry >= 0;
        }
    }

    return 0;
}

static int is_private_word(const MirInst *inst)
{
    return inst && !inst->is_volatile && inst->mode == AM_DP &&
           inst->width_req == MW_A16 && inst->src.kind == MOP_DP_SLOT &&
           inst->src.dp_addr >= 2u && inst->src.dp_addr <= 32u && !(inst->src.dp_addr & 1u);
}

static int preserved_private_word_copy(const MirInst *store, const MirInst *load, uint32_t live)
{
    uint32_t pending;
    uint32_t pair;
    unsigned remaining = 24;

    if (store->op != M65_STA || !is_private_word(store) ||
        !is_private_word(load) || load->op != M65_LDA || (live & (MR_A_ALL | MR_NZ))) {
        return 0;
    }

    pair = mir_dp_access_mask(&store->src, 2u) | mir_dp_access_mask(&load->src, 2u);
    pending = pair;

    for (const MirInst *scan = load->prev; scan && remaining; scan = scan->prev, --remaining) {
        uint32_t writes = scan->defs | scan->clobbers;
        uint32_t saved = writes & pending;

        if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) ||
            scan->op == M65_JSR || scan->op == M65_JSL || scan->op == MP_RAW || scan->op == M65_PLD || scan->op == M65_TCD) {
            return 0;
        }

        if (scan->op == MP_CALL) {
            if (!mir_helper_dp_clobbers(scan->src.sym, NULL) || saved || pending != pair) {
                return 0;
            }
        } else if ((writes & MR_MEM) && may_write_private_word(scan)) {
            return 0;
        }

        if (saved) {
            if (scan->op != M65_STA || !is_private_word(scan)) {
                return 0;
            }

            pending &= ~saved;

            if (!pending) {
                return 1;
            }
        }

        // The original stores must get the same value from A
        if (pending != pair && (writes & MR_A_ALL)) {
            return 0;
        }
    }

    return 0;
}

// Store to the final words while the original value is still in A
static int forward_private_word_copies(MirBlock *b, MirInst *last, uint32_t live_after,
                                       MirInst **previous)
{
    MirInst *load = last;
    MirInst *producer;
    MirInst *first;
    uint32_t destinations = 0;
    uint32_t source;

    if (live_after & (MR_A_ALL | MR_NZ)) {
        return 0;
    }

    while (is_private_word(load) && load->op == M65_STA) {
        destinations |= load->defs & MR_ALL_DP;
        load = load->prev;
    }

    if (!destinations || !is_private_word(load) || load->op != M65_LDA) {
        return 0;
    }

    source = load->uses & MR_ALL_DP;

    if (source & destinations) {
        return 0;
    }

    for (producer = load->prev; producer; producer = producer->prev) {
        if (producer->op == M65_STA && is_private_word(producer) && opnd_equal(&producer->src, &load->src)) {
            break;
        }

        // Only cross plain register operations and loads or saves of known private words
        if (producer->is_volatile || producer->op > M65_TYX ||
            !(producer->mode == AM_IMM || producer->mode == AM_IMP ||
              ((producer->mode == AM_DP || producer->mode == AM_IND_LONG_Y) &&
               producer->src.kind == MOP_DP_SLOT && !(producer->src.dp_addr & 1u))) ||
            ((producer->uses | producer->defs) & destinations) || (producer->defs & source) ||
            (producer->defs & MR_MEM)) {
            return 0;
        }
    }

    if (!producer || producer == load->prev) {
        return 0;
    }

    first = load->next;
    *previous = load->prev;
    mir_block_remove(b, load);

    for (;;) {
        MirInst *next = first->next;

        mir_block_remove(b, first);
        mir_block_insert_after(b, producer, first);

        if (first == last) {
            break;
        }

        producer = first;
        first = next;
    }

    return 1;
}

// Write the low word directly while the accumulator still holds it
static int store_before_index_transfer(MirBlock *b, MirInst *store, uint32_t live)
{
    uint32_t reg = store->op == M65_STX ? MR_X : MR_Y;
    MirOp transfer = reg == MR_X ? M65_TAX : M65_TAY;
    int scratch = store->mode == AM_DP && store->src.kind == MOP_DP_SLOT &&
                  store->src.dp_addr >= 2u && store->src.dp_addr <= 32u && !(store->src.dp_addr & 1u);
    int global = store->mode == AM_ABS && !may_write_private_word(store);
    MirInst *scan;

    if ((store->op != M65_STX && store->op != M65_STY) || (live & reg) ||
        (!scratch && !global) || store->is_volatile) {
        return 0;
    }

    for (scan = store->prev; scan && scan->op != transfer; scan = scan->prev) {
        uint32_t touches = scan->uses | scan->defs | scan->clobbers;

        if (scan->is_volatile || (touches & (reg | (store->defs & MR_ALL_DP))) ||
            mir_op_is_branch(scan->op) || scan->stack_delta ||
            (scan->mode != AM_IMM && scan->mode != AM_ACC && scan->mode != AM_STACK &&
             !(scan->mode == AM_IMP && (scan->op == M65_CLC || scan->op == M65_SEC)) &&
             !is_private_word(scan))) {
            return 0;
        }
    }

    // The next load replaces the transfer's flags before they can be observed
    if (!scan || scan->width_req != MW_A16 || !scan->next || scan->next->op != M65_LDA) {
        return 0;
    }

    scan->op = M65_STA;
    scan->mode = store->mode;
    scan->src = store->src;
    mir_inst_compute_effects(scan);
    mir_block_remove(b, store);
    return 1;
}

// A word parked in scratch only to be loaded into X later can move there at once while X is free
static int transfer_parked_index(MirBlock *b, MirInst *load, uint32_t live)
{
    uint32_t word;
    MirInst *scan;
    int a_changed = 0;

    if (load->op != M65_LDX || load->mode != AM_DP || load->is_volatile ||
        load->src.kind != MOP_DP_SLOT || load->src.dp_addr < 2u || load->src.dp_addr > 32u ||
        (load->src.dp_addr & 1u) || (live & MR_NZ)) {
        return 0;
    }

    word = load->uses & MR_ALL_DP;

    if (!word || (live & word)) {
        return 0;
    }

    for (scan = load->prev; scan; scan = scan->prev) {
        uint32_t touches = scan->uses | scan->defs | scan->clobbers;

        if (scan->op == M65_STA && is_private_word(scan) && opnd_equal(&scan->src, &load->src)) {
            break;
        }

        // The transfer changes N and Z, so nothing in between may read them
        if (scan->is_volatile || scan->op == MP_CALL || mir_op_is_branch(scan->op) ||
            (touches & (MR_X | word)) || (scan->uses & MR_NZ)) {
            return 0;
        }

        a_changed |= (scan->defs & MR_A) != 0u;
    }

    // While A still holds the word, the load itself becomes the transfer instead
    if (!scan || !a_changed) {
        return 0;
    }

    scan->op = M65_TAX;
    scan->mode = AM_IMP;
    scan->src = mop_none();
    mir_inst_compute_effects(scan);
    mir_block_remove(b, load);
    return 1;
}

// Pushes, plain loads and scratch stores that only stage other values, like call arguments
static int stages_other_values(const MirInst *inst)
{
    if (inst->is_volatile) {
        return 0;
    }

    switch (inst->op) {
    case M65_PHA:
    case M65_PEA:
    case M65_PHX:
    case M65_PHY:
    case M65_TXY:
    case M65_TYX:
    case M65_CLC:
    case M65_SEC:
        return 1;
    case M65_TAX:
    case M65_TAY:
    case M65_TXA:
    case M65_TYA:
        return inst->width_req == MW_A16;
    case M65_ASL:
        return inst->mode == AM_ACC && inst->width_req == MW_A16;
    case M65_AND:
        return inst->mode == AM_IMM && inst->width_req == MW_A16;
    case M65_STA:
        return is_private_word(inst);
    case M65_LDA:
    case M65_LDX:
    case M65_LDY:
        return inst->mode != AM_STACK || inst->src.kind == MOP_STACK_SLOT;
    default:
        return 0;
    }
}

// One step of a word computation that only reads registers, constants and memory nothing writes
static int movable_word_step(const MirInst *inst, int first)
{
    if (inst->is_volatile || inst->stack_delta) {
        return 0;
    }

    if (inst->op == M65_CLC || inst->op == M65_SEC) {
        return !first;
    }

    if (inst->width_req != MW_A16) {
        return 0;
    }

    if (inst->op != M65_LDA && first) {
        return 0;
    }

    if (inst->op != M65_LDA && inst->op != M65_ADC && inst->op != M65_SBC &&
        inst->op != M65_AND && inst->op != M65_ORA && inst->op != M65_EOR) {
        return 0;
    }

    // Stack slots resolve against the current push depth, so they still name the same word
    if (inst->mode == AM_STACK) {
        return inst->src.kind == MOP_STACK_SLOT;
    }

    return inst->mode == AM_IMM || inst->mode == AM_DP || inst->mode == AM_ABS ||
           inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y;
}

static uint32_t live_after_inst(MirFunc *mf, const MirLiveInfo *li, const MirBlock *block, const MirInst *stop);
static uint64_t dp_live_after(const MirFunc *mf, const MirBlock *block, const MirInst *at,
                              const MirLiveInfo *info);

// A word computed, parked in scratch while other values are pushed, and loaded back:
// compute it where it is loaded instead and skip the scratch word
static int sink_parked_word(MirFunc *late_mf, MirBlock *b, MirInst *load, uint32_t live)
{
    enum { STEP_MAX = 6 };
    MirInst *steps[STEP_MAX];
    uint32_t step_count = 0;
    uint32_t step_uses = 0;
    uint32_t staged_defs = 0;
    uint32_t staged_flag_uses = 0;
    uint32_t step_defs = 0;
    uint32_t word;
    MirInst *park;
    MirInst *scan;
    int a_redefined = 0;

    if (load->op != M65_LDA || !is_private_word(load)) {
        return 0;
    }

    word = load->uses & MR_ALL_DP;

    if (!word || (live & word)) {
        return 0;
    }

    for (park = load->prev; park; park = park->prev) {
        if (park->op == M65_STA && is_private_word(park) && opnd_equal(&park->src, &load->src)) {
            break;
        }

        if (!stages_other_values(park) || ((park->uses | park->defs) & word)) {
            return 0;
        }
    }

    if (!park || park->next == load) {
        return 0;
    }

    // The staging must replace A before reading it
    for (scan = park->next; scan != load; scan = scan->next) {
        if (!a_redefined && (scan->uses & MR_A_ALL)) {
            return 0;
        }

        if (scan->defs & MR_A) {
            a_redefined = 1;
        }

        staged_flag_uses |= scan->uses & MR_FLAGS;
        staged_defs |= scan->defs | scan->clobbers;
    }

    if (!a_redefined) {
        return 0;
    }

    for (scan = park->prev; scan && step_count < STEP_MAX; scan = scan->prev) {
        int first = scan->op == M65_LDA;

        if (!movable_word_step(scan, first)) {
            return 0;
        }

        steps[step_count++] = scan;
        step_uses |= scan->uses;
        step_defs |= scan->defs;

        if (first) {
            break;
        }
    }

    if (!step_count || steps[step_count - 1u]->op != M65_LDA) {
        return 0;
    }

    // What the steps read must still hold the same values where they move to, and the parked
    // word itself is no longer written
    if ((step_uses & word) ||
        (step_uses & (staged_defs & ~(MR_A_ALL | MR_NZ)) & (MR_X | MR_Y | MR_ALL_DP | MR_MEM))) {
        return 0;
    }

    // The staging must not read the steps' flags, and the load must still see the same carry
    if ((staged_flag_uses & step_defs) || (staged_defs & step_defs & (MR_C | MR_V))) {
        return 0;
    }

    if (late_mf) {
        MirLiveInfo li;

        compute_liveness(late_mf, &li);
        live = live_after_inst(late_mf, &li, b, load);
        free_liveness(&li);

        if (live & word) {
            return 0;
        }
    }

    for (uint32_t k = step_count; k > 0; --k) {
        MirInst *step = steps[k - 1u];

        mir_block_remove(b, step);
        mir_block_insert_before(b, load, step);
    }

    mir_block_remove(b, park);
    mir_block_remove(b, load);
    return 1;
}

// Step once to test a low-bit field against one or its maximum value
static int fold_masked_equality(MirInst *compare, uint32_t live)
{
    MirInst *mask = compare->prev;
    uint32_t bits;
    MirOp step;

    if (compare->op != M65_CMP || compare->mode != AM_IMM || compare->width_req != MW_A16 ||
        compare->src.kind != MOP_IMM || compare->src.sym ||
        !mask || mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
        mask->src.kind != MOP_IMM || mask->src.sym ||
        (live & (MR_A_ALL | MR_N | MR_C | MR_V))) {
        return 0;
    }

    bits = (uint32_t)mask->src.imm;

    // Carry or borrow from higher bits cannot enter a contiguous low-bit field
    if (!bits || bits >= UINT16_MAX || (bits & (bits + 1u))) {
        return 0;
    }

    if (compare->src.imm == 1) {
        step = M65_DEC;
    } else if (compare->src.imm == (int32_t)bits) {
        step = M65_INC;
    } else {
        return 0;
    }

    mask->op = step;
    mask->mode = AM_ACC;
    compare->op = M65_BIT;
    compare->src = mask->src;
    mask->src = mop_none();
    mir_inst_compute_effects(mask);
    mir_inst_compute_effects(compare);
    return 1;
}

// Discard small argument areas without spilling a returned word just to adjust S
static int pop_call_arguments(MirFunc *mf, MirBlock *b, MirInst *reload, uint32_t live,
                              int frame_lowered)
{
    MirInst *tcs = reload->prev;
    MirInst *add = tcs ? tcs->prev : NULL;
    MirInst *carry = add ? add->prev : NULL;
    MirInst *tsc = carry ? carry->prev : NULL;
    MirInst *save = tsc ? tsc->prev : NULL;
    MirOp pop;
    int to_index = reload->op == M65_LDX || reload->op == M65_LDY;
    int count;

    if (reload->mode != AM_DP || reload->is_volatile || (live & (MR_C | MR_V)) ||
        (to_index ? (live & MR_A_ALL) : (reload->width_req != MW_A16 || (live & MR_NZ))) ||
        !is_private_word(save) || save->op != M65_STA || !opnd_equal(&save->src, &reload->src) ||
        !save->prev || save->prev->op != MP_CALL || tsc->op != M65_TSC || carry->op != M65_CLC ||
        add->op != M65_ADC || add->mode != AM_IMM || add->width_req != MW_A16 || add->src.sym ||
        tcs->op != M65_TCS || tcs->stack_delta != add->src.imm ||
        tcs->stack_delta < 2 || tcs->stack_delta > 6 || (tcs->stack_delta & 1) ||
        (tcs->stack_delta == 6 && (live & save->defs & MR_ALL_DP))) {
        return 0;
    }

    if (frame_lowered && (live & save->defs & MR_ALL_DP)) {
        return 0;
    }

    if (to_index) {
        if (reload->op == M65_LDY && mf->force_y_frame) {
            return 0;
        }

        pop = reload->op == M65_LDY ? M65_PLY : M65_PLX;
    } else if (!(live & MR_X)) {
        pop = M65_PLX;
    } else if (!(live & MR_Y) && mf->saves_y && (!mf->force_y_frame || frame_lowered)) {
        pop = M65_PLY;
    } else {
        return 0;
    }

    count = tcs->stack_delta / 2 - !to_index;

    for (int i = 0; i < count; ++i) {
        mir_block_insert_before(b, reload, mir_inst_create(mf, pop, AM_IMP, MW_ANY, mop_none()));
    }

    mir_block_remove(b, tsc);
    mir_block_remove(b, carry);
    mir_block_remove(b, add);
    mir_block_remove(b, tcs);

    if (frame_lowered) {
        mir_block_remove(b, save);
    }

    reload->op = to_index ? (pop == M65_PLY ? M65_TAY : M65_TAX) : pop;
    reload->mode = AM_IMP;
    reload->width_req = to_index ? MW_A16 : MW_ANY;
    reload->src = mop_none();
    mir_inst_compute_effects(reload);
    return 1;
}

// The other index can step between a load and its transfer without using A
static int load_accumulator_directly(MirBlock *block, MirInst *transfer, uint32_t live)
{
    MirInst *load = transfer->prev;
    int from_x = transfer->op == M65_TXA;
    unsigned steps = 0;

    if ((!from_x && transfer->op != M65_TYA) || (live & (from_x ? MR_X : MR_Y))) {
        return 0;
    }

    if (load && (load->op == M65_SEC || load->op == M65_CLC)) {
        load = load->prev;
    }

    while (load && steps < 4u &&
           (from_x ? (load->op == M65_INY || load->op == M65_DEY)
                   : (load->op == M65_INX || load->op == M65_DEX))) {
        ++steps;
        load = load->prev;
    }

    if (steps && (transfer->width_req != MW_A16 || (live & MR_NZ))) {
        return 0;
    }

    if (!load || load->op != (from_x ? M65_LDX : M65_LDY) ||
        !mir_op_mode_valid(M65_LDA, load->mode)) {
        return 0;
    }

    // A direct volatile word load can change registers without changing its bus reads
    if (load->is_volatile && (load != transfer->prev || load->mode != AM_ABS ||
                             load->src.kind != MOP_SYM || transfer->width_req != MW_A16)) {
        return 0;
    }

    if (transfer->width_req != MW_A16 &&
        !(transfer->width_req == MW_A8 && load->mode == AM_IMM &&
          (!load->src.sym || load->src.sym_mod == SYM_MOD_BANKBYTE))) {
        return 0;
    }

    load->op = M65_LDA;
    load->width_req = transfer->width_req;

    if (load->width_req == MW_A8 && !load->src.sym) {
        load->src.imm &= 0xFF;
    }

    mir_inst_compute_effects(load);
    mir_block_remove(block, transfer);
    return 1;
}

// The subtraction sets the same borrow as CMP and already produces the value used on success
static int subtract_before_borrow(MirBlock *block, MirInst *compare, const MirLiveInfo *info)
{
    MirInst *branch = compare->next;
    MirInst *subtract = branch ? branch->next : NULL;

    if (compare->op != M65_CMP || compare->mode != AM_IMM || compare->width_req != MW_A16 ||
        !branch || branch->op != M65_BCC || branch->src.kind != MOP_LABEL ||
        branch->src.label_block >= info->nb || (info->reg_in[branch->src.label_block] & (MR_A_ALL | MR_V)) ||
        !subtract || subtract->op != M65_SBC || subtract->mode != AM_IMM ||
        subtract->width_req != MW_A16 || !opnd_equal(&compare->src, &subtract->src)) {
        return 0;
    }

    compare->op = M65_SEC;
    compare->src = mop_none();
    compare->mode = AM_IMP;
    compare->width_req = MW_ANY;
    mir_inst_compute_effects(compare);
    mir_block_remove(block, subtract);
    mir_block_insert_before(block, branch, subtract);
    return 1;
}

static int compare_loaded_index(MirBlock *block, MirInst *compare, uint32_t live)
{
    MirInst *load = compare->prev;
    unsigned candidates = MR_X | MR_Y;

    if (compare->op != M65_CMP || compare->width_req != MW_A16 || (live & MR_A_ALL) ||
        !load || load->op != M65_LDA || load->mode != AM_IMM || load->width_req != MW_A16) {
        return 0;
    }

    for (const MirInst *inst = load->prev; inst && candidates; inst = inst->prev) {
        if (inst->op == MP_RAW) {
            break;
        }

        if (inst->mode == AM_IMM && opnd_equal(&load->src, &inst->src) &&
            ((inst->op == M65_LDX && (candidates & MR_X)) || (inst->op == M65_LDY && (candidates & MR_Y)))) {
            MirOp op = inst->op == M65_LDX ? M65_CPX : M65_CPY;

            if (mir_op_mode_valid(op, compare->mode)) {
                compare->op = op;
                compare->width_req = MW_ANY;
                mir_inst_compute_effects(compare);
                mir_block_remove(block, load);
                return 1;
            }
        }

        candidates &= ~inst_all_reg_defs(inst);
    }

    return 0;
}

// Byte operations preserve the upper half of the accumulator between two word masks
static int has_zero_high_byte(const MirInst *inst)
{
    for (; inst; inst = inst->prev) {
        if (inst->op == MP_RAW) {
            return 0;
        }

        if ((inst_all_reg_defs(inst) & MR_A) && !uses_byte_accumulator(inst)) {
            return inst->op == M65_AND && inst->mode == AM_IMM && inst->width_req == MW_A16 &&
                   !inst->src.sym && (uint32_t)inst->src.imm <= 255u;
        }
    }

    return 0;
}

// A word literal also supplies its low byte while the accumulator is narrow
static int tracks_load(const RegTrack *reg, const MirInst *load)
{
    if (!reg->valid || reg->mode != load->mode ||
        (reg->wreq != load->width_req && !(reg->wreq == MW_A16 && load->width_req == MW_A8))) {
        return 0;
    }

    if (load->mode == AM_IMM && load->width_req == MW_A8 &&
        !reg->opnd.sym && !load->src.sym && reg->opnd.kind == MOP_IMM && load->src.kind == MOP_IMM) {
        return (uint8_t)reg->opnd.imm == (uint8_t)load->src.imm;
    }

    return opnd_equal(&reg->opnd, &load->src);
}

static int load_flags_unused(const MirFunc *mf, const MirLiveInfo *li, const MirBlock *block, const MirInst *next)
{
    uint32_t pending = MR_NZ;

    for (const MirInst *inst = next; inst && pending; inst = inst->next) {
        if (inst->uses & pending || inst->op == MP_RAW || inst->op == M65_PHP) {
            return 0;
        }

        pending &= ~(inst->defs | inst->clobbers);

        if (mir_op_is_branch(inst->op) &&
            (inst->src.kind != MOP_LABEL || inst->src.label_block >= mf->block_count ||
             (li->reg_in[inst->src.label_block] & pending))) {
            return 0;
        }
    }

    return (li->reg_out[block->id] & pending) == 0u;
}

static int is_staged_compare_word(const MirFunc *mf, const MirInst *inst)
{
    if (is_private_word(inst)) {
        return 1;
    }

    return inst && !inst->is_volatile && inst->mode == AM_STACK &&
           inst->width_req == MW_A16 && inst->src.kind == MOP_STACK_SLOT &&
           inst->src.offset == 0 && inst->src.slot_id < mf->slot_count &&
           mf->slots[inst->src.slot_id].is_spill &&
           mf->slots[inst->src.slot_id].size == 2u;
}

static int avoid_staged_compare_reload(MirFunc *mf)
{
    int changed = 0;

    for (uint32_t i = 0; i < mf->block_count; ++i) {
        MirBlock *block = mf->blocks[i];

        for (MirInst *cmp = block->first; cmp; cmp = cmp->next) {
            MirInst *reload = cmp->prev;
            MirInst *save_right = reload ? reload->prev : NULL;
            MirInst *right = save_right ? save_right->prev : NULL;
            MirInst *save_left = right ? right->prev : NULL;
            MirInst *left = save_left ? save_left->prev : NULL;

            if (cmp->op != M65_CMP || !is_staged_compare_word(mf, cmp) ||
                !is_staged_compare_word(mf, reload) || reload->op != M65_LDA ||
                !is_staged_compare_word(mf, save_right) || save_right->op != M65_STA ||
                !is_staged_compare_word(mf, save_left) || save_left->op != M65_STA ||
                !opnd_equal(&cmp->src, &save_right->src) ||
                !opnd_equal(&reload->src, &save_left->src) ||
                opnd_equal(&save_left->src, &save_right->src) ||
                !left || left->op != M65_LDA || left->mode != AM_ABS ||
                left->src.kind != MOP_SYM || left->width_req != MW_A16 || left->is_volatile ||
                right->op != M65_LDA || right->mode != AM_ABS ||
                right->src.kind != MOP_SYM || right->width_req != MW_A16 || right->is_volatile) {
                continue;
            }

            // Read the left operand last so it is still in A at the compare
            mir_block_remove(block, right);
            mir_block_remove(block, save_right);
            mir_block_insert_before(block, left, right);
            mir_block_insert_before(block, left, save_right);
            mir_block_remove(block, reload);
            changed = 1;
        }
    }

    return changed;
}

// The saved addend is still in A, so fold the other load into the add
static int add_to_saved_word(MirBlock *block, MirInst *add)
{
    MirInst *clear = add->prev;
    MirInst *load = clear ? clear->prev : NULL;
    MirInst *save = load ? load->prev : NULL;

    if (add->op != M65_ADC || !is_private_word(add) || !clear || clear->op != M65_CLC ||
        !load || load->op != M65_LDA || load->width_req != MW_A16 || load->is_volatile ||
        (load->mode != AM_ABS && load->mode != AM_DP) ||
        !is_private_word(save) || save->op != M65_STA || !opnd_equal(&save->src, &add->src)) {
        return 0;
    }

    add->mode = load->mode;
    add->src = load->src;
    mir_inst_compute_effects(add);
    mir_block_remove(block, load);
    return 1;
}

// An immediate add or subtract with its own carry setup and plain numeric operand
static int is_carry_immediate(const MirInst *alu, const MirInst *flag)
{
    return alu && flag && (alu->op == M65_ADC || alu->op == M65_SBC) &&
           alu->mode == AM_IMM && alu->src.kind == MOP_IMM && !alu->src.sym &&
           (alu->width_req == MW_A8 || alu->width_req == MW_A16) &&
           flag->op == (alu->op == M65_ADC ? M65_CLC : M65_SEC);
}

// clc; adc #a; clc; adc #b (or any sec/sbc mix) -> one add or subtract of the combined amount
static int merge_immediate_chain(MirBlock *block, MirInst *second, uint32_t live_after)
{
    MirInst *second_flag = second->prev;
    MirInst *first = second_flag ? second_flag->prev : NULL;
    MirInst *first_flag = first ? first->prev : NULL;
    uint32_t mask;
    int32_t amount;

    if (!is_carry_immediate(second, second_flag) || !is_carry_immediate(first, first_flag) ||
        first->width_req != second->width_req || (live_after & (MR_C | MR_V))) {
        return 0;
    }

    mask = second->width_req == MW_A8 ? 0xFFu : 0xFFFFu;

    // Same direction adds the amounts, opposite direction subtracts the first from the second
    if (first->op == second->op) {
        amount = (int32_t)(((uint32_t)second->src.imm + (uint32_t)first->src.imm) & mask);
    } else {
        amount = (int32_t)(((uint32_t)second->src.imm - (uint32_t)first->src.imm) & mask);
    }

    second->src.imm = amount;
    mir_block_remove(block, first);
    mir_block_remove(block, first_flag);
    return 1;
}

// Put the store whose value is needed next last, leaving that value in A
static int order_stores_for_accumulator(MirBlock *block)
{
    int changed = 0;

    for (MirInst *first = block->first; first;) {
        MirInst *save_first = first->next;
        MirInst *second = save_first ? save_first->next : NULL;
        MirInst *save_second = second ? second->next : NULL;
        MirInst *reload = save_second ? save_second->next : NULL;
        uint16_t distance;

        if (!reload || first->op != M65_LDA || !is_private_word(first) ||
            first->width_req != MW_A16 || second->op != M65_LDA ||
            !is_private_word(second) || second->width_req != MW_A16 ||
            reload->op != M65_LDA || !is_private_word(reload) ||
            !opnd_equal(&reload->src, &first->src) || reload->width_req != MW_A16 ||
            save_first->op != M65_STA || save_second->op != M65_STA ||
            save_first->width_req != MW_A16 || save_second->width_req != MW_A16 ||
            save_first->is_volatile || save_second->is_volatile ||
            first->is_volatile || second->is_volatile || reload->is_volatile ||
            save_first->mode != save_second->mode ||
            (save_first->mode != AM_ABS && save_first->mode != AM_ABS_X) ||
            save_first->src.kind != MOP_SYM || save_second->src.kind != MOP_SYM ||
            save_first->src.sym_mod != save_second->src.sym_mod ||
            save_first->src.is_far != save_second->src.is_far ||
            !save_first->src.sym || !save_second->src.sym || !mir_user_symbol(save_first->src.sym) ||
            strcmp(save_first->src.sym, save_second->src.sym)) {
            first = first->next;
            continue;
        }

        distance = (uint16_t)(save_second->src.offset - save_first->src.offset);

        // Both word stores use the same base and index; their two bytes must not overlap
        if (distance < 2u || distance > UINT16_MAX - 1u) {
            first = first->next;
            continue;
        }

        mir_block_remove(block, first);
        mir_block_remove(block, save_first);
        mir_block_insert_before(block, reload, first);
        mir_block_insert_before(block, reload, save_first);
        mir_block_remove(block, reload);
        first = save_first->next;
        changed = 1;
    }

    return changed;
}

static int redundant_index_transfer(const RegTrack *acc, const RegTrack *index, const MirInst *next)
{
    if (!acc->valid || !index->valid || acc->wreq != MW_A16 ||
        acc->mode != index->mode || !opnd_equal(&acc->opnd, &index->opnd)) {
        return 0;
    }

    // TAX and TAY also set N and Z. A store can sit between the transfer
    // and the instruction that overwrites those flags
    if (index->nz_valid)
        return 1;

    if (!next || (next->uses & MR_NZ))
        return 0;

    if (next->defs & MR_NZ)
        return 1;

    return next->op == M65_STA && next->next &&
           !(next->next->uses & MR_NZ) && (next->next->defs & MR_NZ);
}

static int peephole_pass(MirFunc *mf, const Parser *parser, int *pending_pushes)
{
    MirLiveInfo li;
    uint32_t bi;
    uint32_t *live_sp;
    uint8_t *unknown_entry;
    int changed = 0;

    changed = avoid_staged_compare_reload(mf);
    changed |= carry_join_value_in_a(mf);

    for (bi = 0; bi < mf->block_count; ++bi) {
        changed |= order_stores_for_accumulator(mf->blocks[bi]);
    }

    compute_liveness(mf, &li);
    changed |= fold_dp_byte_staging(mf, &li);
    live_sp = calloc(li.spill_words, sizeof *live_sp);

    unknown_entry = calloc(mf->block_count, sizeof *unknown_entry);

    if (!live_sp || !unknown_entry) {
        fputs("zicc: out of memory in peephole_pass\n", stderr);
        exit(EXIT_FAILURE);
    }

    mark_pinned_blocks(mf, unknown_entry);

    // A later loop predecessor has not supplied its register values in this forward pass
    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *block = mf->blocks[bi];
        uint32_t pred;

        for (pred = 0; pred < block->pred_count; ++pred) {
            if (block->preds[pred] >= bi) {
                unknown_entry[bi] = 1;
                break;
            }
        }
    }

    // Backward pass per block: DCE + live-after-aware local rewrites
    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->last;
        uint32_t live_r = li.reg_out[bi];

        memcpy(live_sp, li.spill_out + (size_t)bi * li.spill_words,
               li.spill_words * sizeof *live_sp);

        while (inst) {
            MirInst *prev = inst->prev;
            MirInst *repeat;
            uint32_t sid = 0;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                uint32_t tid = inst->src.label_block;
                uint32_t *t_in_s = li.spill_in + (size_t)tid * li.spill_words;
                uint32_t k;

                live_r |= li.reg_in[tid];

                for (k = 0; k < li.spill_words; ++k) {
                    live_sp[k] |= t_in_s[k];
                }
            } else {
                merge_jtab_liveness(mf, &li, inst, &live_r, NULL, live_sp);
            }

            // x = g++ keeps the old value in scratch while A steps and stores the new one:
            // lda g; sta t; inc a; sta g; lda t -> lda g; (sta t;) inc g, when the flags are dead
            if ((inst->op == M65_LDA || inst->op == M65_LDX) && prev && post_step_copy(inst, prev) &&
                !(live_r & MR_NZ) && (inst->op == M65_LDA || !(live_r & MR_A_ALL))) {
                MirInst *step = prev->prev;
                MirInst *save = step->prev;
                MirInst *load = save->prev;
                int keep_save = (live_r & mir_dp_access_mask(&inst->src, inst->width_req == MW_A8 ? 1u : 2u)) != 0u;

                // The old value is read into the register the copy fed, then memory steps in place
                load->op = keep_save ? M65_LDA : inst->op;
                mir_inst_compute_effects(load);
                step->mode = prev->mode;
                step->src = prev->src;
                mir_inst_compute_effects(step);
                mir_block_remove(b, prev);

                // A later read of the scratch copy still needs it, and a copy into X still reads it
                if (!keep_save) {
                    mir_block_remove(b, save);
                    mir_block_remove(b, inst);
                } else if (inst->op == M65_LDA) {
                    mir_block_remove(b, inst);
                }

                inst = step;
                changed = 1;
                continue;
            }

            if (preserved_private_word_copy(inst, prev, live_r)) {
                MirInst *before = prev->prev;

                mir_block_remove(b, inst);
                mir_block_remove(b, prev);
                inst = before;
                changed = 1;
                continue;
            }

            if (inst->op == M65_BIT && inst->mode == AM_IMM && !inst->src.sym &&
                prev && prev->op == M65_AND && prev->mode == AM_IMM && !prev->src.sym &&
                prev->width_req == inst->width_req && !(live_r & (MR_A_ALL | MR_N))) {
                inst->src.imm &= prev->src.imm;
                mir_block_remove(b, prev);
                changed = 1;
                continue;
            }

            // A byte store of a word load only needs the low byte, so load it in byte mode too
            if (inst->op == M65_STA && inst->width_req == MW_A8 && !inst->is_volatile && prev &&
                prev->op == M65_LDA && prev->width_req == MW_A16 && !prev->is_volatile &&
                prev->mode != AM_IMM && !(live_r & (MR_A_ALL | MR_NZ))) {
                prev->width_req = MW_A8;
                mir_inst_compute_effects(prev);
                changed = 1;
            }

            // A word-sized branch test can leave the accumulator in byte mode
            if (b->loop_depth && (!parser || !parser->no_register_loops) &&
                prev && prev->op == M65_STA && prev->width_req == MW_A8 &&
                !(live_r & (MR_A_ALL | MR_X)) && inst->op == M65_LDA && is_private_word(inst) &&
                inst->next && (inst->next->op == M65_BEQ || inst->next->op == M65_BNE)) {
                inst->op = M65_LDX;
                inst->width_req = MW_ANY;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            if ((inst->op == M65_TYX || inst->op == M65_TXY || inst->op == M65_TAX) &&
                (repeat = repeated_index_setup(inst, live_r)) != NULL) {
                MirInst *resume = repeat->prev;

                do {
                    MirInst *drop = inst;

                    inst = inst->prev;
                    mir_block_remove(b, drop);
                } while (inst != resume);

                changed = 1;
                continue;
            }


            // Push the original word directly when loading A only served the push
            if (inst->op == M65_PHA && !inst->is_volatile && inst->width_req == MW_A16 && prev &&
                prev->width_req == MW_A16 && !prev->is_volatile && !(live_r & (MR_A_ALL | MR_NZ))) {
                MirOp push = M65_NOP;

                if (prev->op == M65_TXA || prev->op == M65_TYA) {
                    push = prev->op == M65_TXA ? M65_PHX : M65_PHY;
                } else if (prev->op == M65_LDA && prev->mode == AM_IMM) {
                    push = M65_PEA;
                } else if (prev->op == M65_LDA && is_private_word(prev)) {
                    push = M65_PEI;
                }

                if (push != M65_NOP && pending_pushes) {
                    *pending_pushes = 1;
                } else if (push != M65_NOP) {
                    inst->op = push;
                    inst->mode = push == M65_PEI ? AM_IND_DP : prev->mode;
                    inst->src = prev->src;
                    inst->width_req = MW_ANY;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, prev);
                    prev = inst->prev;
                    changed = 1;
                }
            }

            if ((inst->op == M65_LDA || inst->op == M65_LDX || inst->op == M65_LDY) &&
                pop_call_arguments(mf, b, inst, live_r, 0)) {
                prev = inst->prev;
                changed = 1;
            }

            if (inst->op == M65_STA && forward_private_word_copies(b, inst, live_r, &prev)) {
                changed = 1;
                inst = prev;
                continue;
            }

            // For an unsigned word, comparing against one for carry checks whether it is nonzero
            if ((inst->op == M65_BCS || inst->op == M65_BCC) && !(live_r & (MR_NZ | MR_C)) &&
                prev && prev->mode == AM_IMM && !prev->src.sym && prev->src.imm == 1 && prev->prev) {
                MirInst *producer = prev->prev;

                if ((prev->op == M65_CMP && prev_sets_nz_from_a(producer, prev->width_req)) ||
                    (prev->op == M65_CPX && prev_sets_nz_from_x(producer)) ||
                    (prev->op == M65_CPY && prev_sets_nz_from_y(producer))) {
                    inst->op = inst->op == M65_BCS ? M65_BNE : M65_BEQ;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, prev);
                    prev = producer;
                    changed = 1;
                }
            }

            repeat = repeated_y_index_start(mf, b, inst, live_r, !unknown_entry[bi]);

            if (repeat) {
                prev = repeat->prev;

                while (inst != prev) {
                    MirInst *earlier = inst->prev;

                    mir_block_remove(b, inst);
                    inst = earlier;
                }

                changed = 1;
                continue;
            }

            if (reuse_previous_wrapped_address(mf, b, inst, live_r) ||
                fold_relocated_add(b, inst, live_r) || reuse_previous_sum(b, inst, live_r) ||
                fold_adjacent_byte_guards(b, inst, live_r) ||
                fold_sign_mask_branch(b, inst, live_r)) {
                prev = inst->prev;
                changed = 1;
            }

            if (store_before_index_transfer(b, inst, live_r)) {
                changed = 1;
                inst = prev;
                continue;
            }

            // The moved steps now read below this point, so the liveness kept for the
            // instructions above is stale until the next pass
            if (sink_parked_word(NULL, b, inst, live_r)) {
                changed = 1;
                break;
            }

            if (transfer_parked_index(b, inst, live_r)) {
                changed = 1;
                inst = prev;
                continue;
            }

            // Store the index operand so the other side of the operation can stay in A
            if (is_private_word(inst) && !(live_r & (inst->uses & MR_ALL_DP)) &&
                (inst->op == M65_ADC || inst->op == M65_AND || inst->op == M65_ORA || inst->op == M65_EOR) &&
                prev && (prev->op == M65_TXA || prev->op == M65_TYA) && prev->width_req == MW_A16) {
                MirInst *store = prev->prev;

                if (store && (store->op == M65_CLC || store->op == M65_SEC)) {
                    store = store->prev;
                }

                if (is_private_word(store) && store->op == M65_STA && opnd_equal(&store->src, &inst->src)) {
                    store->op = prev->op == M65_TXA ? M65_STX : M65_STY;
                    mir_inst_compute_effects(store);
                    mir_block_remove(b, prev);
                    prev = inst->prev;
                    changed = 1;
                }
            }

            if (keep_index_across_accesses(b, inst, live_r)) {
                changed = 1;
                inst = prev;
                continue;
            }

            // The saved index is still in the same register
            if (prev && inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT && !inst->is_volatile &&
                !(live_r & MR_NZ) && prev->mode == AM_DP && !prev->is_volatile &&
                ((prev->op == M65_STX && inst->op == M65_LDX) ||
                 (prev->op == M65_STY && inst->op == M65_LDY)) && opnd_equal(&prev->src, &inst->src)) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            if (transfer_saved_index(inst) || fold_staged_word_pair(b, inst, live_r)) {
                changed = 1;
            }

            if (swap_saved_equality_operands(b, inst, live_r)) {
                prev = inst->prev;
                changed = 1;
            }

            if (test_unchanged_index(inst, live_r)) {
                changed = 1;
            }

            // A word transfer just for its flags can reuse the full-width index flags
            if ((inst->op == M65_TXA || inst->op == M65_TYA) && inst->width_req == MW_A16 &&
                (live_r & MR_A_ALL) == 0u && prev &&
                (inst->op == M65_TXA ? prev_sets_nz_from_x(prev) : prev_sets_nz_from_y(prev))) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // 1. Dead instruction elimination
            if (inst_can_delete_if_dead(mf, inst)) {
                int dead = 0;

                if (inst_is_spill_store(mf, inst, &sid)) {
                    dead = !bit_test(live_sp, sid);
                } else {
                    uint32_t d_check = inst->defs;

                    if ((d_check & MR_A) && !uses_byte_accumulator(inst)) {
                        d_check |= MR_A_HI;
                    }

                    dead = ((d_check & live_r) == 0u);
                }

                if (dead) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // A byte operation can consume an immediate directly when its high byte and word flags are dead
            if (inst->op == M65_LDA && inst->mode == AM_IMM && inst->width_req == MW_A16 &&
                (!inst->src.sym || inst->src.sym_mod == SYM_MOD_BANKBYTE) &&
                inst->next && inst->next->width_req == MW_A8 && !(live_r & (MR_A_HI | MR_NZ))) {
                inst->width_req = MW_A8;

                if (!inst->src.sym) {
                    inst->src.imm &= 0xFF;
                }

                mir_inst_compute_effects(inst);
                changed = 1;
            }

            if (inst->op == M65_LSR && inst->mode == AM_ACC && inst->width_req == MW_A16 &&
                !(live_r & (MR_A_HI | MR_N)) &&
                (!inst->next || inst->next->op != M65_LSR || inst->next->mode != AM_ACC)) {
                MirInst *mask = prev;

                while (mask && mask->op == M65_LSR && mask->mode == AM_ACC &&
                       mask->width_req == MW_A16) {
                    mask = mask->prev;
                }

                if (mask && mask->op == M65_AND && mask->mode == AM_IMM &&
                    mask->width_req == MW_A16 && !mask->src.sym && mask->src.imm == 255) {
                    // Zero-extension makes every shift produce the same low byte and carry
                    MirInst *shift;

                    for (shift = mask->next; shift != inst->next; shift = shift->next) {
                        shift->width_req = MW_A8;
                        mir_inst_compute_effects(shift);
                    }

                    mir_block_remove(b, mask);
                    prev = inst->prev;
                    changed = 1;
                }
            }

            // A low-byte mask can stay in byte mode when nobody observes the word's upper bits
            if (inst->op == M65_AND && inst->mode == AM_IMM && !inst->src.sym &&
                inst->width_req == MW_A16 && (uint32_t)inst->src.imm < 0xFFu &&
                !(live_r & MR_A_HI) && (!(live_r & MR_N) || inst->src.imm < 0x80) &&
                prev && prev_sets_nz_from_a(prev, MW_A8)) {
                inst->width_req = MW_A8;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // A byte transfer restores the same low byte that the index just received
            if (inst->width_req == MW_A8 && prev && !(live_r & MR_NZ) &&
                ((inst->op == M65_TXA && prev->op == M65_TAX) ||
                 (inst->op == M65_TYA && prev->op == M65_TAY))) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // Masking off the high byte leaves the low byte alone
            if (inst->op == M65_AND && inst->width_req == MW_A16 && inst->mode == AM_IMM &&
                !inst->src.sym && inst->src.imm == 255 && !(live_r & MR_NZ) &&
                (!(live_r & MR_A_HI) || has_zero_high_byte(prev))) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // Load both index bytes once when a byte store separates two copies of the same index
            if ((inst->op == M65_TXA || inst->op == M65_TYA) && inst->width_req == MW_A16 &&
                prev && prev->op == M65_STA && prev->width_req == MW_A8) {
                MirInst *first = prev->prev;

                if (first && first->op == inst->op && first->width_req == MW_A8 &&
                    first->prev && first->prev->width_req == MW_A16) {
                    first->width_req = MW_A16;
                    mir_inst_compute_effects(first);
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // 1b. A byte result or a transfer of a zero-extended byte already supplies Z
            if (inst->op == M65_AND && inst->mode == AM_IMM && !inst->src.sym &&
                inst->width_req == MW_A16 && (inst->src.imm & 0xFFFF) == 0x00FF &&
                !(live_r & MR_N)) {
                MirInst *scan = inst->prev;

                while (scan && inst_preserves_nz_and_reg(scan, MR_A)) {
                    scan = scan->prev;
                }

                if (scan && (guarded_high_byte_is_zero(scan) ||
                             (!(live_r & MR_A_ALL) && prev_sets_nz_from_a(scan, MW_A8)) ||
                             ((scan->op == M65_TAX || scan->op == M65_TAY) &&
                              scan->width_req == MW_A16 && has_zero_high_byte(scan)))) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // 2. Redundant cmp #0 / cpx #0 / cpy #0 when flags already match and carry is dead
            if ((inst->op == M65_ORA || (inst->op == M65_CMP && !(live_r & MR_C))) &&
                inst->mode == AM_IMM && !inst->src.sym && inst->src.imm == 0) {
                MirInst *scan = inst->prev;

                while (scan && inst_preserves_nz_and_reg(scan, MR_A)) {
                    scan = scan->prev;
                }

                if (!(live_r & MR_NZ) || (scan && prev_sets_nz_from_a(scan, inst->width_req))) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }

                // A word transfer sets the same N/Z flags without an immediate operand
                if (inst->width_req == MW_A16 && !(live_r & MR_X)) {
                    inst->op = M65_TAX;
                    inst->mode = AM_IMP;
                    inst->src = mop_none();
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            } else if (inst->op == M65_CPX && inst->mode == AM_IMM && !inst->src.sym &&
                       inst->src.imm == 0 && (live_r & MR_C) == 0u) {
                MirInst *scan = inst->prev;

                while (scan && inst_preserves_nz_and_reg(scan, MR_X)) {
                    scan = scan->prev;
                }

                if (scan && prev_sets_nz_from_x(scan)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            } else if (inst->op == M65_CPY && inst->mode == AM_IMM && !inst->src.sym &&
                       inst->src.imm == 0 && (live_r & MR_C) == 0u) {
                MirInst *scan = inst->prev;

                while (scan && inst_preserves_nz_and_reg(scan, MR_Y)) {
                    scan = scan->prev;
                }

                if (scan && prev_sets_nz_from_y(scan)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            if (restore_before_update(mf, b, inst, live_r)) {
                prev = inst->prev;
                changed = 1;
            }

            if (fold_masked_equality(inst, live_r)) {
                changed = 1;
            }

            if (merge_immediate_chain(b, inst, live_r)) {
                prev = inst->prev;
                changed = 1;
            }

            // 3. clc; [lda ...] adc #1/#2/-1/-2 and sec; [lda ...] sbc #1/#2 -> inc a / dec a
            if ((inst->op == M65_ADC || inst->op == M65_SBC) &&
                inst->mode == AM_IMM && !inst->src.sym &&
                (live_r & (MR_C | MR_V)) == 0u) {
                MirOp want_flag = (inst->op == M65_ADC) ? M65_CLC : M65_SEC;
                MirInst *flag_inst = NULL;

                if (inst->prev && inst->prev->op == want_flag) {
                    flag_inst = inst->prev;
                } else if (inst->prev &&
                           (inst->prev->op == M65_LDA || inst->prev->op == M65_TXA ||
                            inst->prev->op == M65_TYA) &&
                           inst->prev->prev && inst->prev->prev->op == want_flag) {
                    flag_inst = inst->prev->prev;
                }

                if (flag_inst) {
                    int32_t imm = (inst->width_req == MW_A8) ? (inst->src.imm & 0xFF)
                                                             : (inst->src.imm & 0xFFFF);
                    MirOp rep_op = M65_NOP;
                    int count = 0;

                    if (inst->op == M65_ADC) {
                        if (imm == 1) {
                            rep_op = M65_INC;
                            count = 1;
                        } else if (imm == 2 && inst->width_req == MW_A16) {
                            rep_op = M65_INC;
                            count = 2;
                        } else if ((inst->width_req == MW_A16 && imm == 0xFFFF) ||
                                   (inst->width_req == MW_A8 && imm == 0xFF)) {
                            rep_op = M65_DEC;
                            count = 1;
                        } else if (inst->width_req == MW_A16 && imm == 0xFFFE) {
                            rep_op = M65_DEC;
                            count = 2;
                        }
                    } else {
                        if (imm == 1) {
                            rep_op = M65_DEC;
                            count = 1;
                        } else if (imm == 2 && inst->width_req == MW_A16) {
                            rep_op = M65_DEC;
                            count = 2;
                        }
                    }

                    if (rep_op != M65_NOP) {
                        if (flag_inst == inst->prev) {
                            prev = flag_inst->prev;
                        }

                        mir_block_remove(b, flag_inst);
                        inst->op = rep_op;
                        inst->mode = AM_ACC;
                        inst->src = mop_none();
                        mir_inst_compute_effects(inst);

                        if (count == 2) {
                            MirInst *second = mir_inst_create(mf, rep_op, AM_ACC,
                                                              inst->width_req, mop_none());

                            mir_block_insert_after(b, inst, second);
                        }

                        changed = 1;
                        live_r = (live_r & ~(inst->defs & ~MR_MEM & ~MR_S)) | inst->uses;
                        inst = prev;
                        continue;
                    }
                }
            }

            // Copy an index directly when A only carried it to the other index
            if (prev && inst->width_req == MW_A16 && prev->width_req == MW_A16 &&
                !(live_r & MR_A_ALL) && ((inst->op == M65_TAY && prev->op == M65_TXA) ||
                                        (inst->op == M65_TAX && prev->op == M65_TYA))) {
                inst->op = inst->op == M65_TAY ? M65_TXY : M65_TYX;
                inst->width_req = MW_ANY;
                mir_block_remove(b, prev);
                prev = inst->prev;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            if ((inst->op == M65_LDX || inst->op == M65_LDY) && !inst->is_volatile) {
                MirInst *store = inst->prev;
                uint32_t slot = inst->uses & MR_ALL_DP;

                // Saving another incoming register leaves the accumulator and its home alone
                if (slot && inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                    store && (store->op == M65_STX || store->op == M65_STY) &&
                    store->mode == AM_DP && store->src.kind == MOP_DP_SLOT &&
                    (store->defs & MR_ALL_DP) && !(store->defs & slot) &&
                    !((inst->src.dp_addr | store->src.dp_addr) & 1u)) {
                    store = store->prev;
                }

                if (store && store->op == M65_STA && !store->is_volatile &&
                    store->width_req == MW_A16 && store->mode == inst->mode &&
                    opnd_equal(&store->src, &inst->src)) {
                    inst->op = inst->op == M65_LDX ? M65_TAX : M65_TAY;
                    inst->mode = AM_IMP;
                    inst->width_req = MW_A16;
                    inst->src = mop_none();
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }

            // X/Y still holds the stored word when the only intervening change is to carry
            if (inst->op == M65_LDA && inst->width_req == MW_A16 && !inst->is_volatile) {
                MirInst *store = inst->prev;

                if (store && (store->op == M65_CLC || store->op == M65_SEC)) {
                    store = store->prev;
                }

                if (store && (store->op == M65_STX || store->op == M65_STY) &&
                    !store->is_volatile && store->mode == inst->mode && opnd_equal(&store->src, &inst->src)) {
                    inst->op = store->op == M65_STX ? M65_TXA : M65_TYA;
                    inst->mode = AM_IMP;
                    inst->src = mop_none();
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }

            // 3c. sta loc; lda loc -> delete lda loc when NZ is dead or already matches A
            //     Also covers 16-bit sta loc followed by 8-bit lda loc (low byte still in A)
            if (inst->op == M65_LDA && !inst->is_volatile) {
                MirInst *store = prev;
                int nz_ok = ((live_r & MR_NZ) == 0u);

                // Loading an index from a constant or scratch leaves the saved accumulator alone
                if (store && !store->is_volatile &&
                    (store->mode == AM_IMM || (store->mode == AM_DP && store->src.kind == MOP_DP_SLOT)) &&
                    inst->mode == AM_DP &&
                    inst->src.kind == MOP_DP_SLOT && (store->op == M65_LDX || store->op == M65_LDY)) {
                    store = store->prev;
                }

                if (store && store->op == M65_STA && !store->is_volatile && store->mode == inst->mode &&
                    (store->width_req == inst->width_req ||
                     (store->width_req == MW_A16 && inst->width_req == MW_A8)) &&
                    opnd_equal(&store->src, &inst->src)) {
                    if (store == prev && store->width_req == inst->width_req && store->prev &&
                        prev_sets_nz_from_a(store->prev, inst->width_req)) {
                        nz_ok = 1;
                    }

                    if (nz_ok) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = prev;
                        continue;
                    } else if ((store->defs & MR_ALL_DP) && !(live_r & store->defs & MR_ALL_DP)) {
                        // Restore N/Z from A and let the dead scratch store disappear
                        inst->op = M65_ORA;
                        inst->mode = AM_IMM;
                        inst->src = mop_imm(0);
                        mir_inst_compute_effects(inst);
                        changed = 1;
                    }
                }
            }

            // Set up the other index before the value steps through its register
            if ((inst->op == M65_TXA || inst->op == M65_TYA) && inst->width_req == MW_A16 && prev &&
                prev->op == (inst->op == M65_TXA ? M65_LDY : M65_LDX) && !prev->is_volatile &&
                (prev->mode == AM_DP || prev->mode == AM_ABS || prev->mode == AM_IMM)) {
                MirInst *step = prev->prev;
                MirInst *save = step ? step->prev : NULL;
                int x = inst->op == M65_TXA;

                if (save && save->op == (x ? M65_TAX : M65_TAY) && save->width_req == MW_A16 &&
                    (step->op == (x ? M65_INX : M65_INY) || step->op == (x ? M65_DEX : M65_DEY))) {
                    mir_block_remove(b, prev);
                    mir_block_insert_before(b, save, prev);
                    prev = step;
                    changed = 1;
                }
            }


            // A word can step in A directly when an index only carries it through INC or DEC,
            // once or a few times in a row
            if ((inst->op == M65_TXA || inst->op == M65_TYA) && inst->width_req == MW_A16 && prev &&
                (prev->op == (inst->op == M65_TXA ? M65_INX : M65_INY) ||
                 prev->op == (inst->op == M65_TXA ? M65_DEX : M65_DEY))) {
                MirOp inc = inst->op == M65_TXA ? M65_INX : M65_INY;
                uint32_t index = inst->op == M65_TXA ? MR_X : MR_Y;
                MirInst *save = prev;
                int steps = 0;

                while (save && save->op == prev->op && steps < 4) {
                    save = save->prev;
                    ++steps;
                }

                if (save && save->op == (inst->op == M65_TXA ? M65_TAX : M65_TAY) &&
                    save->width_req == MW_A16) {
                    MirOp step = prev->op == inc ? M65_INC : M65_DEC;

                    // Each index step becomes the same step on A, and the save goes away
                    for (MirInst *at = save->next; at != inst; at = at->next) {
                        at->op = step;
                        at->mode = AM_ACC;
                        at->width_req = MW_A16;
                        mir_inst_compute_effects(at);
                    }

                    mir_block_remove(b, save);

                    if (live_r & index) {
                        inst->op = index == MR_X ? M65_TAX : M65_TAY;
                        mir_inst_compute_effects(inst);
                    } else {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = prev;
                        continue;
                    }

                    changed = 1;
                }
            }

            // 3d. txa/tya; inc/dec a [; inc/dec a]; tax/tay -> [txy/tyx;] inx/dex/iny/dey
            if ((inst->op == M65_TAX || inst->op == M65_TAY) && (live_r & MR_A_ALL) == 0u) {
                MirInst *scan = inst->prev;
                MirOp step_op = M65_NOP;
                int steps = 0;

                while (scan && scan->mode == AM_ACC &&
                       (scan->op == M65_INC || scan->op == M65_DEC) &&
                       scan->width_req == MW_A16 && steps < 2) {
                    if (step_op == M65_NOP) {
                        step_op = scan->op;
                    } else if (scan->op != step_op) {
                        step_op = M65_NOP;
                        break;
                    }

                    ++steps;
                    scan = scan->prev;
                }

                if (steps > 0 && step_op != M65_NOP && scan &&
                    (scan->op == M65_TXA || scan->op == M65_TYA)) {
                    int same_reg = (inst->op == M65_TAX && scan->op == M65_TXA) ||
                                   (inst->op == M65_TAY && scan->op == M65_TYA);
                    MirOp xfer_op = (inst->op == M65_TAX) ? M65_TYX : M65_TXY;
                    MirOp idx_op = (inst->op == M65_TAX)
                                       ? (step_op == M65_INC ? M65_INX : M65_DEX)
                                       : (step_op == M65_INC ? M65_INY : M65_DEY);
                    MirInst *rm = scan;
                    MirInst *tr = NULL;

                    prev = scan->prev;

                    while (rm != inst) {
                        MirInst *rn = rm->next;

                        mir_block_remove(b, rm);
                        rm = rn;
                    }

                    if (!same_reg) {
                        tr = mir_inst_create(mf, xfer_op, AM_IMP, MW_ANY, mop_none());
                        mir_block_insert_before(b, inst, tr);
                    }

                    inst->op = idx_op;
                    inst->mode = AM_IMP;
                    inst->width_req = MW_ANY;
                    inst->src = mop_none();
                    mir_inst_compute_effects(inst);

                    if (steps == 2) {
                        MirInst *second = mir_inst_create(mf, idx_op, AM_IMP, MW_ANY, mop_none());

                        mir_block_insert_after(b, inst, second);
                    }

                    changed = 1;
                    {
                        uint32_t d = 0u;
                        uint32_t u = 0u;

                        inst_liveness_du(mf, inst, &d, &u);
                        live_r = (live_r & ~d) | u;

                        if (tr) {
                            inst_liveness_du(mf, tr, &d, &u);
                            live_r = (live_r & ~d) | u;
                        }
                    }

                    inst = prev;
                    continue;
                }
            }

            // A still holds the saved operand, so the commutative operation can read the other one
            if ((inst->op == M65_ADC || inst->op == M65_AND ||
                 inst->op == M65_ORA || inst->op == M65_EOR) &&
                !inst->is_volatile && (inst->width_req == MW_A8 || inst->width_req == MW_A16) &&
                (inst->mode == AM_DP || inst->mode == AM_DP_X || inst->mode == AM_ABS ||
                 inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y || inst->mode == AM_LONG ||
                 inst->mode == AM_LONG_X || inst->mode == AM_STACK) &&
                inst->prev && inst->prev->op == M65_LDA && !inst->prev->is_volatile &&
                inst->prev->width_req == inst->width_req && mir_op_mode_valid(inst->op, inst->prev->mode)) {
                MirInst *load = inst->prev;
                MirInst *scan = load->prev;

                while (scan) {
                    if (scan->op == M65_STX || scan->op == M65_STY) {
                        // Crossing an index store requires disjoint direct-page byte ranges
                        if (scan->is_volatile || inst->mode != AM_DP || inst->src.kind != MOP_DP_SLOT ||
                            scan->mode != AM_DP || scan->src.kind != MOP_DP_SLOT ||
                            ((unsigned)scan->src.dp_addr < inst->src.dp_addr + mir_dp_operand_width(inst) &&
                             (unsigned)inst->src.dp_addr < scan->src.dp_addr + 2u)) {
                            break;
                        }
                    } else if (scan->op == M65_LDX || scan->op == M65_LDY) {
                        // An index reload leaves A intact, but can change an indexed address
                        if (!is_private_word(inst) || scan->is_volatile) {
                            break;
                        }
                    } else if (scan->op != M65_CLC && scan->op != MP_COMMENT &&
                               !(is_cond_branch(scan->op) && is_private_word(inst))) {
                        break;
                    }

                    scan = scan->prev;
                }

                if (scan && scan->op == M65_STA && !scan->is_volatile &&
                    scan->mode == inst->mode && scan->width_req == inst->width_req &&
                    opnd_equal(&scan->src, &inst->src)) {
                    inst->mode = load->mode;
                    inst->src = load->src;
                    inst->aux = load->aux;
                    inst->is_frame_access = load->is_frame_access;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, load);
                    prev = inst->prev;
                    changed = 1;
                }
            }

            // 4. lda #0; sta loc -> stz loc (when A and NZ are dead after sta)
            if (inst->op == M65_STA && mir_op_mode_valid(M65_STZ, inst->mode) &&
                inst->prev && inst->prev->op == M65_LDA && inst->prev->mode == AM_IMM &&
                !inst->prev->src.sym && inst->prev->src.imm == 0 &&
                inst->prev->width_req == inst->width_req &&
                (live_r & (MR_A_ALL | MR_NZ)) == 0u) {
                MirInst *lda_inst = inst->prev;

                prev = lda_inst->prev;
                mir_block_remove(b, lda_inst);
                inst->op = M65_STZ;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // 4b. Dead 16-bit tax/tay when X/Y is dead and prev already set NZ from A
            if (((inst->op == M65_TAX && (live_r & MR_X) == 0u) ||
                 (inst->op == M65_TAY && (live_r & MR_Y) == 0u)) &&
                inst->width_req == MW_A16 &&
                ((live_r & MR_NZ) == 0u ||
                 (inst->prev && prev_sets_nz_from_a(inst->prev, MW_A16)))) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // sta t; sec; lda #k; sbc t -> eor #$FFFF; sec; adc #k, since k - a = ~a + 1 + k
            // and the carry out matches too
            if (inst->op == M65_SBC && is_private_word(inst) &&
                !(live_r & (inst->uses & MR_ALL_DP)) && !(live_r & MR_V) && prev && prev->prev &&
                prev->prev->prev) {
                MirInst *constant = prev->op == M65_LDA ? prev : prev->prev;
                MirInst *carry = prev->op == M65_LDA ? prev->prev : prev;
                MirInst *save = prev->prev->prev;

                if (carry->op == M65_SEC && constant->op == M65_LDA && constant->mode == AM_IMM &&
                    constant->width_req == MW_A16 && save->op == M65_STA && is_private_word(save) &&
                    opnd_equal(&save->src, &inst->src)) {
                    save->op = M65_EOR;
                    save->mode = AM_IMM;
                    save->src = mop_imm(0xFFFF);
                    mir_inst_compute_effects(save);
                    inst->op = M65_ADC;
                    inst->mode = AM_IMM;
                    inst->src = constant->src;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, constant);
                    prev = inst->prev;
                    changed = 1;
                }
            }

            // ldx loc; inx; txa -> lda loc; inc a when the index copy is not needed afterwards
            if (((inst->op == M65_TXA && (live_r & MR_X) == 0u) ||
                 (inst->op == M65_TYA && (live_r & MR_Y) == 0u)) &&
                inst->width_req == MW_A16 && prev) {
                int use_x = inst->op == M65_TXA;
                MirOp up = use_x ? M65_INX : M65_INY;
                MirOp down = use_x ? M65_DEX : M65_DEY;
                MirInst *load = prev;
                uint32_t steps = 0;

                while (load && (load->op == up || load->op == down) && steps < 2u) {
                    load = load->prev;
                    ++steps;
                }

                if (steps && load && load->op == (use_x ? M65_LDX : M65_LDY) && !load->is_volatile &&
                    (load->mode == AM_DP || load->mode == AM_ABS)) {
                    MirInst *step = load->next;

                    load->op = M65_LDA;
                    load->width_req = MW_A16;
                    mir_inst_compute_effects(load);

                    while (step != inst) {
                        step->op = step->op == up ? M65_INC : M65_DEC;
                        step->mode = AM_ACC;
                        step->width_req = MW_A16;
                        mir_inst_compute_effects(step);
                        step = step->next;
                    }

                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // sta dp; pushes that leave A alone; lda dp -> A still holds the stored value
            if (inst->op == M65_LDA && inst->mode == AM_DP && !inst->is_volatile &&
                (live_r & MR_NZ) == 0u) {
                MirInst *save = inst->prev;

                while (save && (save->op == M65_PEI || save->op == M65_PEA ||
                                save->op == M65_PHX || save->op == M65_PHY || save->op == M65_PHA)) {
                    save = save->prev;
                }

                if (save && save->op == M65_STA && save->mode == AM_DP && !save->is_volatile &&
                    save->width_req == inst->width_req && opnd_equal(&save->src, &inst->src)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // 5. lda loc; tax -> ldx loc (and tay -> ldy) when A is dead and 16-bit
            if ((inst->op == M65_TAX || inst->op == M65_TAY) &&
                (live_r & MR_A_ALL) == 0u &&
                inst->prev && inst->prev->op == M65_LDA &&
                (!inst->prev->is_volatile || (inst->prev->mode == AM_ABS && inst->prev->src.kind == MOP_SYM)) &&
                inst->prev->width_req == MW_A16) {
                MirOp ld_op = (inst->op == M65_TAX) ? M65_LDX : M65_LDY;

                if (mir_op_mode_valid(ld_op, inst->prev->mode)) {
                    MirInst *lda_inst = inst->prev;

                    lda_inst->op = ld_op;
                    lda_inst->width_req = MW_ANY;
                    mir_inst_compute_effects(lda_inst);
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = lda_inst;
                    continue;
                }
            }

            if (compare_loaded_index(b, inst, live_r)) {
                prev = inst->prev;
                changed = 1;
            }

            if (load_accumulator_directly(b, inst, live_r)) {
                changed = 1;
                inst = prev;
                continue;
            }

            // Keep an index in its own register through a word store and comparison
            if (inst->op == M65_CMP && inst->width_req == MW_A16 && !inst->is_volatile &&
                !(live_r & MR_A_ALL) && mir_op_mode_valid(M65_CPX, inst->mode)) {
                MirInst *store = inst->prev && inst->prev->op == M65_STA ? inst->prev : NULL;
                MirInst *transfer = store ? store->prev : inst->prev;

                if (transfer && transfer->width_req == MW_A16 &&
                    (transfer->op == M65_TXA || transfer->op == M65_TYA)) {
                    MirOp store_op = transfer->op == M65_TXA ? M65_STX : M65_STY;

                    if (!store || (!store->is_volatile && store->width_req == MW_A16 &&
                                   mir_op_mode_valid(store_op, store->mode))) {
                        prev = store ? store : transfer->prev;
                        inst->op = transfer->op == M65_TXA ? M65_CPX : M65_CPY;
                        inst->width_req = MW_ANY;
                        mir_inst_compute_effects(inst);

                        if (store) {
                            store->op = store_op;
                            store->width_req = MW_ANY;
                            mir_inst_compute_effects(store);
                        }

                        mir_block_remove(b, transfer);
                        changed = 1;
                    }
                }
            }

            // 5b3. tax; txy -> tay (when X is dead)
            if (inst->op == M65_TXY && (live_r & MR_X) == 0u &&
                inst->prev && inst->prev->op == M65_TAX && inst->prev->width_req == MW_A16) {
                MirInst *tax_inst = inst->prev;

                prev = tax_inst->prev;
                mir_block_remove(b, tax_inst);
                inst->op = M65_TAY;
                inst->width_req = MW_A16;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // 5b4. tax; cpx opnd -> cmp opnd (when X is dead), and tay; cpy opnd -> cmp opnd
            if (((inst->op == M65_CPX && (live_r & MR_X) == 0u &&
                  inst->prev && inst->prev->op == M65_TAX && inst->prev->width_req == MW_A16) ||
                 (inst->op == M65_CPY && (live_r & MR_Y) == 0u &&
                  inst->prev && inst->prev->op == M65_TAY && inst->prev->width_req == MW_A16)) &&
                !inst->is_volatile && mir_op_mode_valid(M65_CMP, inst->mode)) {
                MirInst *tr = inst->prev;

                prev = tr->prev;
                mir_block_remove(b, tr);
                inst->op = M65_CMP;
                inst->width_req = MW_A16;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // 5b5. tya; clc; adc #1..4; tay -> 1..4x iny (and txa/inx, sec/sbc/dex/dey)
            // The carry setup may also come before the transfer
            if ((inst->op == M65_TAX || inst->op == M65_TAY) && inst->width_req == MW_A16 &&
                (live_r & (MR_A_ALL | MR_C | MR_V)) == 0u &&
                inst->prev && (inst->prev->op == M65_ADC || inst->prev->op == M65_SBC) &&
                inst->prev->mode == AM_IMM && !inst->prev->src.sym &&
                inst->prev->width_req == MW_A16 &&
                inst->prev->src.imm >= 1 && inst->prev->src.imm <= 4 &&
                inst->prev->prev && inst->prev->prev->prev &&
                index_step_setup(inst->prev, inst->op == M65_TAX ? M65_TXA : M65_TYA) &&
                !keep_four_step_add(inst->prev)) {
                MirInst *alu = inst->prev;
                MirInst *flag = alu->prev;
                MirInst *tr = flag->prev;
                MirOp step_op = (inst->op == M65_TAX)
                                    ? (alu->op == M65_ADC ? M65_INX : M65_DEX)
                                    : (alu->op == M65_ADC ? M65_INY : M65_DEY);
                int32_t cnt = alu->src.imm;
                int32_t si;

                prev = tr->prev;
                mir_block_remove(b, tr);
                mir_block_remove(b, flag);
                mir_block_remove(b, alu);
                inst->op = step_op;
                inst->mode = AM_IMP;
                inst->width_req = MW_ANY;
                inst->src = mop_none();
                mir_inst_compute_effects(inst);

                for (si = 1; si < cnt; ++si) {
                    MirInst *dup = mir_inst_create(mf, step_op, AM_IMP, MW_ANY, mop_none());

                    mir_block_insert_after(b, inst, dup);
                }

                changed = 1;
            }

            // 5b6. lda z:sym; sta z:dp; cpx/cpy z:dp -> cpx/cpy z:sym (when dp & A dead)
            if ((inst->op == M65_CPX || inst->op == M65_CPY) && !inst->is_volatile &&
                inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u &&
                (live_r & MR_A_ALL) == 0u &&
                (live_r & mir_dp_bit((inst->src.dp_addr - 2u) / 2u)) == 0u &&
                inst->prev && inst->prev->op == M65_STA && inst->prev->mode == AM_DP &&
                inst->prev->width_req == MW_A16 && opnd_equal(&inst->prev->src, &inst->src) &&
                inst->prev->prev && inst->prev->prev->op == M65_LDA &&
                !inst->prev->prev->is_volatile && inst->prev->prev->width_req == MW_A16 &&
                (inst->prev->prev->mode == AM_DP || inst->prev->prev->mode == AM_ABS ||
                 inst->prev->prev->mode == AM_IMM)) {
                MirInst *st = inst->prev;
                MirInst *ld = st->prev;

                prev = ld->prev;
                inst->mode = ld->mode;
                inst->src = ld->src;
                mir_inst_compute_effects(inst);
                mir_block_remove(b, st);
                mir_block_remove(b, ld);
                changed = 1;
            }

            if (fold_swapped_byte_mask(b, inst, live_r)) {
                changed = 1;
                inst = prev;
                continue;
            }

            changed |= discard_mask_before_shift(b, inst, live_r);
            changed |= discard_mask_before_add(b, inst, live_r);

            // 5c. Combine consecutive immediate masks: and #M1; and #M2 -> and #(M1 & M2)
            if (inst->op == M65_AND && inst->mode == AM_IMM && !inst->src.sym &&
                inst->prev && inst->prev->op == M65_AND && inst->prev->mode == AM_IMM &&
                !inst->prev->src.sym && inst->prev->width_req == inst->width_req) {
                inst->prev->src.imm &= inst->src.imm;
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // 5c2. Combine consecutive immediate eors: eor #M1; eor #M2 -> eor #(M1 ^ M2)
            if (inst->op == M65_EOR && inst->mode == AM_IMM && !inst->src.sym &&
                inst->prev && inst->prev->op == M65_EOR && inst->prev->mode == AM_IMM &&
                !inst->prev->src.sym && inst->prev->width_req == inst->width_req) {
                int32_t comb = inst->prev->src.imm ^ inst->src.imm;

                if (comb == 0 && ((live_r & MR_NZ) == 0u ||
                                  (inst->prev->prev &&
                                   prev_sets_nz_from_a(inst->prev->prev, inst->width_req)))) {
                    MirInst *e1 = inst->prev;

                    prev = e1->prev;
                    mir_block_remove(b, inst);
                    mir_block_remove(b, e1);
                    changed = 1;
                    inst = prev;
                    continue;
                }

                inst->prev->src.imm = comb;
                mir_block_remove(b, inst);
                changed = 1;
                inst = prev;
                continue;
            }

            // 5c2. lda z:dp (A16); xba; cmp/sta (A8) -> lda z:dp+1 (A8); cmp/sta (A8) when A dead
            if ((inst->op == M65_CMP || inst->op == M65_STA) && inst->width_req == MW_A8 &&
                (live_r & MR_A_ALL) == 0u && inst->prev && inst->prev->op == M65_XBA &&
                inst->prev->prev && inst->prev->prev->op == M65_LDA &&
                inst->prev->prev->mode == AM_DP && inst->prev->prev->width_req == MW_A16 &&
                inst->prev->prev->src.kind == MOP_DP_SLOT &&
                inst->prev->prev->src.dp_addr >= 2u && inst->prev->prev->src.dp_addr <= 32u &&
                !inst->prev->prev->is_volatile) {
                MirInst *xba = inst->prev;
                MirInst *lda = xba->prev;

                lda->src.dp_addr = (uint8_t)(lda->src.dp_addr + 1u);
                lda->width_req = MW_A8;
                mir_inst_compute_effects(lda);
                mir_block_remove(b, xba);
                prev = lda;
                changed = 1;
            }

            // Use Y directly for the final group of accesses through a copy in X
            if (inst->mode == AM_ABS_X && !(live_r & MR_X) && mir_op_mode_valid(inst->op, AM_ABS_Y)) {
                MirInst *scan = inst;
                uint32_t flags = live_r & MR_NZ;
                unsigned steps = 0;
                int changes_index = 0;
                int uses_y = (live_r & MR_Y) != 0;

                while (scan && scan->op != M65_TYX && steps < 16u) {
                    uint32_t writes = scan->defs | scan->clobbers;
                    int index_step = scan->op == M65_INX || scan->op == M65_DEX;

                    if (scan->op == MP_RAW || mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) ||
                        (!index_step && ((writes & (MR_X | MR_Y)) ||
                         ((scan->uses & MR_X) &&
                          (scan->mode != AM_ABS_X || !mir_op_mode_valid(scan->op, AM_ABS_Y)))))) {
                        break;
                    }

                    changes_index |= index_step;
                    uses_y |= (scan->uses & MR_Y) != 0;
                    flags = (flags & ~writes) | (scan->uses & MR_NZ);
                    scan = scan->prev;
                    ++steps;
                }

                if (scan && scan->op == M65_TYX && !flags && (!changes_index || !uses_y)) {
                    MirInst *access;

                    for (access = scan->next; access != inst->next; access = access->next) {
                        if (access->mode == AM_ABS_X) {
                            access->mode = AM_ABS_Y;
                            mir_inst_compute_effects(access);
                        } else if (access->op == M65_INX || access->op == M65_DEX) {
                            // Step the original cursor so the address still wraps at the bank boundary
                            access->op = access->op == M65_INX ? M65_INY : M65_DEY;
                            mir_inst_compute_effects(access);
                        }
                    }

                    if (scan == prev) {
                        prev = scan->prev;
                    }

                    mir_block_remove(b, scan);
                    changed = 1;
                }
            }

            // A read followed by a store can use the same near pointer twice
            if (inst->op == M65_STA && (inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y) &&
                inst->src.kind == MOP_SYM && inst->src.sym && !strcmp(inst->src.sym, "$0000") &&
                !inst->src.offset && !(live_r & (inst->mode == AM_ABS_X ? MR_X : MR_Y))) {
                MirInst *read = inst->prev;
                MirInst *load = read ? read->prev : NULL;

                if (load && load->op == (inst->mode == AM_ABS_X ? M65_LDX : M65_LDY) &&
                    load->mode == AM_DP && load->src.kind == MOP_DP_SLOT && !load->is_volatile &&
                    read->mode == inst->mode && opnd_equal(&read->src, &inst->src) &&
                    mir_op_mode_valid(read->op, AM_IND_DP) && (read->defs & MR_NZ) == MR_NZ &&
                    !(read->defs & MR_MEM)) {
                    read->mode = AM_IND_DP;
                    read->src = load->src;
                    inst->mode = AM_IND_DP;
                    inst->src = load->src;
                    mir_block_remove(b, load);
                    mir_inst_compute_effects(read);
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }


            // A value load can sit between the pointer load and its store
            MirInst *pointer_load = inst->prev;

            if (inst->op == M65_STA && pointer_load && pointer_load->op == M65_LDA &&
                !pointer_load->is_volatile && !(pointer_load->uses & (MR_X | MR_Y))) {
                MirInst *first_load = pointer_load->prev;
                MirInst *reload = inst->next;

                if (first_load && reload && reload->op == first_load->op &&
                    reload->mode == AM_DP && opnd_equal(&first_load->src, &reload->src)) {
                    pointer_load = first_load;
                }
            }

            // Arithmetic can set up its accumulator and carry after loading the pointer
            if ((inst->op == M65_ADC || inst->op == M65_SBC) && pointer_load &&
                (pointer_load->op == M65_CLC || pointer_load->op == M65_SEC)) {
                MirInst *accumulator_load = pointer_load->prev;

                if (accumulator_load && accumulator_load->op == M65_LDA && !accumulator_load->is_volatile &&
                    accumulator_load->mode == AM_DP && accumulator_load->src.kind == MOP_DP_SLOT &&
                    accumulator_load->prev && accumulator_load->prev->src.kind == MOP_DP_SLOT) {
                    pointer_load = accumulator_load->prev;
                }
            }

            // 5d2. Direct DP indirect: ldx/ldy z:DP; op a:$0000,x/y -> op (z:DP) when X/Y is dead
            if (pointer_load && (!parser || !parser->no_direct_dpage ||
                 pointer_load->src.kind == MOP_DP_SLOT) &&
                (((inst->mode == AM_ABS_X || (inst->mode == AM_DP_X && !mf->is_interrupt)) &&
                  (live_r & MR_X) == 0u &&
                  pointer_load->op == M65_LDX) ||
                 (inst->mode == AM_ABS_Y && (live_r & MR_Y) == 0u &&
                  pointer_load->op == M65_LDY)) &&
                pointer_load->mode == AM_DP && !pointer_load->is_volatile &&
                inst->src.sym && !strcmp(inst->src.sym, "$0000") && inst->src.offset == 0 &&
                mir_op_mode_valid(inst->op, AM_IND_DP) &&
                ((live_r & MR_NZ) == 0u || (inst->defs & MR_NZ) != 0u ||
                 pointer_load != inst->prev)) {

                if (pointer_load == prev) {
                    prev = pointer_load->prev;
                }

                inst->mode = AM_IND_DP;
                inst->src = pointer_load->src;
                mir_block_remove(b, pointer_load);
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // 5e. Direct adjacent DP far pointer: lda z:D0; sta z:$02; lda z:D0+2; sta z:$04; op [z:$02](,y)
            if ((inst->mode == AM_IND_LONG || inst->mode == AM_IND_LONG_Y) &&
                inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr == 2u) {
                MirInst *scan = inst->prev;
                int steps = 0;
                int found_lo = 0;
                int found_hi = 0;
                uint8_t d0 = 0;
                uint8_t d1 = 0;
                uint32_t dp_clob = 0u;

                while (scan && steps < 8 && !(found_lo && found_hi)) {
                    if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) ||
                        scan->op == MP_CALL || scan->op == MP_RAW) {
                        break;
                    }

                    if (!found_hi && scan->op == M65_STA && scan->mode == AM_DP &&
                        scan->src.kind == MOP_DP_SLOT && scan->src.dp_addr == 4u &&
                        scan->prev && scan->prev->op == M65_LDA && scan->prev->mode == AM_DP &&
                        scan->prev->src.kind == MOP_DP_SLOT &&
                        scan->prev->src.dp_addr >= 4u && scan->prev->src.dp_addr < 34u) {
                        uint8_t cand = scan->prev->src.dp_addr;

                        if ((dp_clob & (1u << ((cand - 2u) / 2u))) == 0u) {
                            d1 = cand;
                            found_hi = 1;
                            dp_clob |= 1u << 1; // sta z:$04 overwrote z:$04
                            scan = scan->prev->prev;
                            steps += 2;
                            continue;
                        }
                    }

                    if (!found_lo && scan->op == M65_STA && scan->mode == AM_DP &&
                        scan->src.kind == MOP_DP_SLOT && scan->src.dp_addr == 2u &&
                        scan->prev && scan->prev->op == M65_LDA && scan->prev->mode == AM_DP &&
                        scan->prev->src.kind == MOP_DP_SLOT &&
                        scan->prev->src.dp_addr >= 2u && scan->prev->src.dp_addr < 32u) {
                        uint8_t cand = scan->prev->src.dp_addr;

                        if ((dp_clob & (1u << ((cand - 2u) / 2u))) == 0u) {
                            d0 = cand;
                            found_lo = 1;
                            dp_clob |= 1u << 0; // sta z:$02 overwrote z:$02
                            scan = scan->prev->prev;
                            steps += 2;
                            continue;
                        }
                    }

                    dp_clob |= ((scan->defs | scan->clobbers) & MR_ALL_DP) >> MR_DP_SHIFT;
                    scan = scan->prev;
                    ++steps;
                }

                if (found_lo && found_hi && d1 == (uint8_t)(d0 + 2u) && d0 >= 6u) {
                    inst->src = mop_dp(d0);
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }

            // 6. txa; sta loc -> stx loc (and tya; sta loc -> sty loc) when A and NZ are dead
            if (inst->op == M65_STA && inst->width_req == MW_A16 &&
                (live_r & (MR_A_ALL | MR_NZ)) == 0u &&
                inst->prev && inst->prev->width_req == MW_A16 &&
                (inst->prev->op == M65_TXA || inst->prev->op == M65_TYA) &&
                (!inst->is_volatile || (inst->prev->op == M65_TXA &&
                                        inst->mode == AM_ABS && inst->src.kind == MOP_SYM &&
                                        inst->src.sym && mir_user_symbol(inst->src.sym)))) {
                MirOp st_op = (inst->prev->op == M65_TXA) ? M65_STX : M65_STY;

                if (mir_op_mode_valid(st_op, inst->mode)) {
                    MirInst *tr = inst->prev;

                    prev = tr->prev;
                    mir_block_remove(b, tr);
                    inst->op = st_op;
                    inst->width_req = MW_ANY;
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }

            // 6b. tax; stx loc -> sta loc (and tay; sty loc -> sta loc) when X/Y is dead
            if (!inst->is_volatile &&
                ((inst->op == M65_STX && (live_r & MR_X) == 0u &&
                  inst->prev && inst->prev->op == M65_TAX && inst->prev->width_req == MW_A16) ||
                 (inst->op == M65_STY && (live_r & MR_Y) == 0u &&
                  inst->prev && inst->prev->op == M65_TAY && inst->prev->width_req == MW_A16)) &&
                mir_op_mode_valid(M65_STA, inst->mode) &&
                ((live_r & MR_NZ) == 0u ||
                 (inst->prev->prev && prev_sets_nz_from_a(inst->prev->prev, MW_A16)))) {
                MirInst *tr = inst->prev;

                prev = tr->prev;
                mir_block_remove(b, tr);
                inst->op = M65_STA;
                inst->width_req = MW_A16;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // The index load and the indirect read use the same private near pointer
            if (inst->op == M65_STA && inst->mode == AM_ABS_X && !(live_r & MR_A_ALL) && !inst->is_volatile &&
                inst->src.kind == MOP_SYM && inst->src.sym && !strcmp(inst->src.sym, "$0000") && !inst->src.offset) {
                MirInst *update = prev;
                MirInst *index = update ? update->prev : NULL;
                MirInst *save = NULL;
                MirInst *restore = NULL;
                MirInst *load;

                // Reloading X can strand the accumulator result in Y until the store
                if (update && update->op == M65_TYA && update->width_req == MW_A16 &&
                    inst->width_req == MW_A16 && !(live_r & MR_Y) && index &&
                    index->prev && index->prev->op == M65_TAY && index->prev->width_req == MW_A16) {
                    restore = update;
                    save = index->prev;
                    update = save->prev;
                    load = update ? update->prev : NULL;
                } else {
                    load = index ? index->prev : NULL;
                }

                if (update && update->mode == AM_ACC && update->width_req == inst->width_req &&
                    (update->op == M65_INC || update->op == M65_DEC ||
                     update->op == M65_ASL || update->op == M65_LSR) &&
                    load && index->op == M65_LDX && index->mode == AM_DP && !index->is_volatile &&
                    index->src.kind == MOP_DP_SLOT && load->op == M65_LDA && load->mode == AM_IND_DP &&
                    load->width_req == inst->width_req && !load->is_volatile && opnd_equal(&load->src, &index->src)) {
                    inst->op = update->op;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, update);
                    mir_block_remove(b, load);

                    if (save) {
                        mir_block_remove(b, save);
                        mir_block_remove(b, restore);
                    }

                    prev = index;
                    changed = 1;
                }
            }


            // sta loc; inc/dec loc -> inc/dec a; sta loc when A is dead, since A already holds the value
            if ((inst->op == M65_INC || inst->op == M65_DEC) && !inst->is_volatile &&
                (inst->mode == AM_DP || inst->mode == AM_ABS) &&
                (live_r & MR_A_ALL) == 0u && prev && prev->op == M65_STA && !prev->is_volatile &&
                prev->mode == inst->mode && prev->width_req == inst->width_req &&
                opnd_equal(&prev->src, &inst->src)) {
                prev->op = inst->op;
                prev->mode = AM_ACC;
                prev->src = mop_none();
                inst->op = M65_STA;
                mir_inst_compute_effects(prev);
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // 7. lda loc; (1-2x inc/dec a | 1x shift/rotate a); sta loc -> in-place RMW on loc
            //    and ldx/ldy loc; txa/tya; 1-2x inc/dec a; sta loc -> ldx/ldy loc; 1-2x inc/dec loc
            if (inst->op == M65_STA && !inst->is_volatile &&
                (inst->mode == AM_DP || inst->mode == AM_ABS ||
                 inst->mode == AM_DP_X || inst->mode == AM_ABS_X ||
                 (inst->mode == AM_ABS_Y && !(live_r & MR_X))) &&
                (live_r & MR_A_ALL) == 0u &&
                inst->prev && inst->prev->mode == AM_ACC &&
                inst->prev->width_req == inst->width_req) {
                MirInst *rmw1 = inst->prev;
                MirInst *rmw0 = NULL;
                MirInst *lda_inst = NULL;
                MirInst *tr_inst = NULL;
                MirInst *guard = NULL;

                if (rmw1->op == M65_INC || rmw1->op == M65_DEC) {
                    MirInst *before_rmw = rmw1->prev;

                    if (before_rmw && before_rmw->op == rmw1->op &&
                        before_rmw->mode == AM_ACC && before_rmw->width_req == inst->width_req) {
                        rmw0 = before_rmw;
                        before_rmw = rmw0->prev;
                    }

                    if (before_rmw && (before_rmw->op == M65_BEQ || before_rmw->op == M65_BNE) &&
                        before_rmw->prev && before_rmw->prev->op == M65_LDA) {
                        guard = before_rmw;
                        lda_inst = guard->prev;
                    } else if (before_rmw && before_rmw->op == M65_LDA) {
                        lda_inst = before_rmw;
                    } else if (before_rmw && inst->width_req == MW_A16 &&
                               (before_rmw->op == M65_TXA || before_rmw->op == M65_TYA) &&
                               before_rmw->prev &&
                               before_rmw->prev->op ==
                                   (before_rmw->op == M65_TXA ? M65_LDX : M65_LDY)) {
                        tr_inst = before_rmw;
                        lda_inst = before_rmw->prev;
                    }
                } else if ((rmw1->op == M65_ASL || rmw1->op == M65_LSR ||
                            rmw1->op == M65_ROL || rmw1->op == M65_ROR) &&
                           rmw1->prev && rmw1->prev->op == M65_LDA) {
                    lda_inst = rmw1->prev;
                }

                // Two word steps in memory cost more cycles than load, two steps and store
                if (rmw0 && inst->width_req == MW_A16) {
                    lda_inst = NULL;
                }

                if (lda_inst && !lda_inst->is_volatile &&
                    // A single byte update also pays when its load starts the block
                    (inst->mode != AM_ABS_Y || (!guard && !tr_inst && (lda_inst->prev || !b->pred_count ||
                     (!rmw0 && inst->width_req == MW_A8)))) &&
                    lda_inst->mode == inst->mode &&
                    (tr_inst != NULL || lda_inst->width_req == inst->width_req) &&
                    opnd_equal(&lda_inst->src, &inst->src)) {
                    MirOp rmw_op = rmw1->op;

                    prev = guard ? guard : (tr_inst ? lda_inst : lda_inst->prev);
                    if (inst->mode == AM_ABS_Y) {
                        MirInst *index = mir_inst_create(mf, M65_TYX, AM_IMP, MW_ANY, mop_none());

                        mir_block_insert_before(b, inst, index);
                        prev = index;
                        inst->mode = AM_ABS_X;
                    }

                    inst->op = rmw_op;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, rmw1);

                    if (rmw0) {
                        MirInst *dup = mir_inst_create(mf, rmw_op, inst->mode,
                                                       inst->width_req, inst->src);

                        mir_block_remove(b, rmw0);
                        mir_block_insert_after(b, inst, dup);
                    }

                    if (tr_inst) {
                        mir_block_remove(b, tr_inst);
                    } else if (!guard) {
                        mir_block_remove(b, lda_inst);
                    }

                    changed = 1;
                }
            }

            // 7a0. ldx/ldy loc; inx/dex/iny/dey; txa/tya; sta loc -> inc/dec loc (when A & X/Y dead)
            if (inst->op == M65_STA && !inst->is_volatile && inst->width_req == MW_A16 &&
                (inst->mode == AM_DP || inst->mode == AM_ABS ||
                 inst->mode == AM_DP_X || inst->mode == AM_ABS_X) &&
                (live_r & MR_A_ALL) == 0u &&
                inst->prev && (inst->prev->op == M65_TXA || inst->prev->op == M65_TYA) &&
                inst->prev->width_req == MW_A16 && inst->prev->prev && inst->prev->prev->prev) {
                int is_x = (inst->prev->op == M65_TXA);
                MirInst *tr = inst->prev;
                MirInst *step = tr->prev;
                MirInst *ld = step->prev;
                MirOp rmw_op = M65_NOP;

                if (is_x && (live_r & MR_X) == 0u && ld->op == M65_LDX) {
                    if (step->op == M65_INX) {
                        rmw_op = M65_INC;
                    } else if (step->op == M65_DEX) {
                        rmw_op = M65_DEC;
                    }
                } else if (!is_x && (live_r & MR_Y) == 0u && ld->op == M65_LDY) {
                    if (step->op == M65_INY) {
                        rmw_op = M65_INC;
                    } else if (step->op == M65_DEY) {
                        rmw_op = M65_DEC;
                    }
                }

                if (rmw_op != M65_NOP && !ld->is_volatile &&
                    ld->mode == inst->mode && opnd_equal(&ld->src, &inst->src)) {
                    prev = ld->prev;
                    inst->op = rmw_op;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, tr);
                    mir_block_remove(b, step);
                    mir_block_remove(b, ld);
                    changed = 1;
                }
            }

            // 7a0b. lda mem; sta dp; inc/dec a; sta mem; ldx/ldy dp -> ldx/ldy mem; inc/dec mem
            if ((inst->op == M65_LDX || inst->op == M65_LDY) && !inst->is_volatile &&
                inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u &&
                (live_r & MR_A_ALL) == 0u &&
                (live_r & mir_dp_bit((inst->src.dp_addr - 2u) / 2u)) == 0u &&
                inst->prev && inst->prev->op == M65_STA && !inst->prev->is_volatile &&
                inst->prev->width_req == MW_A16 &&
                (inst->prev->mode == AM_DP || inst->prev->mode == AM_ABS) &&
                inst->prev->prev && inst->prev->prev->mode == AM_ACC &&
                (inst->prev->prev->op == M65_INC || inst->prev->prev->op == M65_DEC) &&
                inst->prev->prev->width_req == MW_A16 &&
                inst->prev->prev->prev && inst->prev->prev->prev->op == M65_STA &&
                inst->prev->prev->prev->mode == AM_DP &&
                inst->prev->prev->prev->width_req == MW_A16 &&
                opnd_equal(&inst->prev->prev->prev->src, &inst->src) &&
                inst->prev->prev->prev->prev &&
                inst->prev->prev->prev->prev->op == M65_LDA &&
                !inst->prev->prev->prev->prev->is_volatile &&
                inst->prev->prev->prev->prev->width_req == MW_A16 &&
                inst->prev->prev->prev->prev->mode == inst->prev->mode &&
                opnd_equal(&inst->prev->prev->prev->prev->src, &inst->prev->src)) {
                MirInst *st_mem = inst->prev;
                MirInst *rmw_a = st_mem->prev;
                MirInst *st_dp = rmw_a->prev;
                MirInst *ld_mem = st_dp->prev;
                MirOp ld_idx = inst->op;
                MirOp rmw_op = rmw_a->op;

                prev = ld_mem->prev;
                ld_mem->op = ld_idx;
                ld_mem->width_req = MW_ANY;
                mir_inst_compute_effects(ld_mem);
                st_mem->op = rmw_op;
                mir_inst_compute_effects(st_mem);
                mir_block_remove(b, inst);
                mir_block_remove(b, rmw_a);
                mir_block_remove(b, st_dp);
                changed = 1;
                inst = prev;
                continue;
            }

            // 7a. lda loc; inc/dec a; sta loc (with A live) -> inc/dec loc; lda loc (smaller)
            if (inst->op == M65_STA && !inst->is_volatile &&
                (inst->mode == AM_DP || inst->mode == AM_ABS ||
                 inst->mode == AM_DP_X || inst->mode == AM_ABS_X) &&
                (live_r & MR_A_ALL) != 0u &&
                inst->prev && inst->prev->mode == AM_ACC &&
                (inst->prev->op == M65_INC || inst->prev->op == M65_DEC) &&
                inst->prev->width_req == inst->width_req &&
                inst->prev->prev && inst->prev->prev->op == M65_LDA &&
                !inst->prev->prev->is_volatile &&
                inst->prev->prev->mode == inst->mode &&
                inst->prev->prev->width_req == inst->width_req &&
                opnd_equal(&inst->prev->prev->src, &inst->src) &&
                !(inst->prev->prev->prev && inst->prev->prev->prev->op == M65_STA &&
                  inst->prev->prev->prev->mode == inst->mode &&
                  inst->prev->prev->prev->width_req == inst->width_req &&
                  opnd_equal(&inst->prev->prev->prev->src, &inst->src))) {
                MirInst *rmw1 = inst->prev;
                MirInst *lda_inst = rmw1->prev;
                MirOp rmw_op = rmw1->op;

                prev = lda_inst;
                lda_inst->op = rmw_op;
                mir_inst_compute_effects(lda_inst);
                inst->op = M65_LDA;
                mir_inst_compute_effects(inst);
                mir_block_remove(b, rmw1);
                changed = 1;
            }

            // 7b. lda loc1; sta dp; lda loc2; cmp dp -> lda loc2; cmp loc1 (when dp dead after cmp)
            if (inst->op == M65_CMP && !inst->is_volatile && inst->mode == AM_DP &&
                inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr >= 2u &&
                inst->src.dp_addr < 34u &&
                (live_r & mir_dp_bit((inst->src.dp_addr - 2u) / 2u)) == 0u &&
                inst->prev && inst->prev->op == M65_LDA && !inst->prev->is_volatile &&
                inst->prev->width_req == inst->width_req &&
                inst->prev->prev && inst->prev->prev->op == M65_STA &&
                inst->prev->prev->mode == AM_DP &&
                opnd_equal(&inst->prev->prev->src, &inst->src) &&
                inst->prev->prev->prev && inst->prev->prev->prev->op == M65_LDA &&
                !inst->prev->prev->prev->is_volatile &&
                inst->prev->prev->prev->width_req == inst->width_req &&
                (inst->prev->prev->prev->mode == AM_ABS || inst->prev->prev->prev->mode == AM_DP ||
                 inst->prev->prev->prev->mode == AM_IMM ||
                 inst->prev->prev->prev->mode == AM_ABS_X ||
                 inst->prev->prev->prev->mode == AM_ABS_Y) &&
                !opnd_equal(&inst->prev->prev->prev->src, &inst->prev->src)) {
                MirInst *lda2 = inst->prev;
                MirInst *sta1 = lda2->prev;
                MirInst *lda1 = sta1->prev;

                if (mir_op_mode_valid(M65_CMP, lda1->mode)) {
                    inst->mode = lda1->mode;
                    inst->src = lda1->src;
                    mir_inst_compute_effects(inst);
                    mir_block_remove(b, sta1);
                    mir_block_remove(b, lda1);
                    prev = lda2;
                    changed = 1;
                }
            }

            // 7c. lda loc; ora #imm; sta loc -> lda #imm; tsb loc (when A and NZ are dead)
            if (inst->op == M65_STA && !inst->is_volatile &&
                (inst->mode == AM_DP || inst->mode == AM_ABS) &&
                (live_r & (MR_A_ALL | MR_NZ)) == 0u &&
                inst->prev && inst->prev->op == M65_ORA && inst->prev->mode == AM_IMM &&
                inst->prev->width_req == inst->width_req &&
                inst->prev->prev && inst->prev->prev->op == M65_LDA &&
                !inst->prev->prev->is_volatile &&
                inst->prev->prev->mode == inst->mode &&
                inst->prev->prev->width_req == inst->width_req &&
                opnd_equal(&inst->prev->prev->src, &inst->src)) {
                MirInst *ora_inst = inst->prev;
                MirInst *lda_inst = ora_inst->prev;

                prev = lda_inst->prev;
                lda_inst->mode = AM_IMM;
                lda_inst->src = ora_inst->src;
                mir_inst_compute_effects(lda_inst);
                inst->op = M65_TSB;
                mir_inst_compute_effects(inst);
                mir_block_remove(b, ora_inst);
                changed = 1;
            }

            // 7d. Pack adjacent non-volatile 8-bit immediate stores into one 16-bit store
            //     lda #c0; sta loc; [lda #c1;] sta loc+1 -> lda #(c0|(c1<<8)); sta loc (MW_A16)
            if (inst->op == M65_STA && !inst->is_volatile && inst->width_req == MW_A8 &&
                (live_r & (MR_A_ALL | MR_NZ)) == 0u &&
                (inst->mode == AM_STACK ||
                 (inst->mode == AM_ABS && inst->src.sym && inst->src.sym[0] != '$'))) {
                MirInst *s2 = inst;
                MirInst *l2 = NULL;
                MirInst *s1 = NULL;
                MirInst *l1 = NULL;
                int32_t c0 = 0;
                int32_t c1 = 0;

                if (s2->prev && s2->prev->op == M65_LDA && s2->prev->mode == AM_IMM &&
                    !s2->prev->src.sym && s2->prev->width_req == MW_A8 &&
                    s2->prev->prev && s2->prev->prev->op == M65_STA &&
                    !s2->prev->prev->is_volatile && s2->prev->prev->width_req == MW_A8 &&
                    s2->prev->prev->prev && s2->prev->prev->prev->op == M65_LDA &&
                    s2->prev->prev->prev->mode == AM_IMM && !s2->prev->prev->prev->src.sym &&
                    s2->prev->prev->prev->width_req == MW_A8) {
                    l2 = s2->prev;
                    s1 = l2->prev;
                    l1 = s1->prev;
                    c0 = l1->src.imm & 0xFF;
                    c1 = l2->src.imm & 0xFF;
                } else if (s2->prev && s2->prev->op == M65_STA &&
                           !s2->prev->is_volatile && s2->prev->width_req == MW_A8 &&
                           s2->prev->prev && s2->prev->prev->op == M65_LDA &&
                           s2->prev->prev->mode == AM_IMM && !s2->prev->prev->src.sym &&
                           s2->prev->prev->width_req == MW_A8) {
                    s1 = s2->prev;
                    l1 = s1->prev;
                    c0 = l1->src.imm & 0xFF;
                    c1 = c0;
                }

                if (s1 && l1 && s1->mode == s2->mode) {
                    int adjacent = 0;

                    if (s1->mode == AM_STACK && s1->src.kind == MOP_STACK_SLOT &&
                        s2->src.kind == MOP_STACK_SLOT &&
                        s1->src.slot_id == s2->src.slot_id &&
                        s2->src.offset == s1->src.offset + 1) {
                        adjacent = 1;
                    } else if (s1->mode == AM_ABS && s1->src.sym && s2->src.sym &&
                               !strcmp(s1->src.sym, s2->src.sym) &&
                               s2->src.offset == s1->src.offset + 1) {
                        adjacent = 1;
                    }

                    if (adjacent) {
                        int32_t word = (c0 & 0xFF) | ((c1 & 0xFF) << 8);

                        prev = s1;
                        l1->width_req = MW_A16;
                        l1->src.imm = word;
                        mir_inst_compute_effects(l1);
                        s1->width_req = MW_A16;
                        mir_inst_compute_effects(s1);

                        if (l2) {
                            mir_block_remove(b, l2);
                        }

                        mir_block_remove(b, s2);
                        changed = 1;
                        inst = prev;
                        continue;
                    }
                }
            }

            // 8b. Bit-collector DP slot direct rewrite:
            //     stz z:$06; (lda/txa/tya/cmp/rol z:$06)+; lda z:$06; sta z:DP_X -> use z:DP_X directly
            if (inst->op == M65_STA && !inst->is_volatile &&
                inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u &&
                inst->src.dp_addr != 6u && inst->width_req == MW_A16 &&
                (live_r & (MR_A_ALL | MR_NZ | mir_dp_bit(2u))) == 0u &&
                inst->prev && inst->prev->op == M65_LDA &&
                inst->prev->mode == AM_DP && inst->prev->src.kind == MOP_DP_SLOT &&
                inst->prev->src.dp_addr == 6u && inst->prev->width_req == MW_A16) {
                uint8_t dst_dp = inst->src.dp_addr;
                uint32_t dst_bit = mir_dp_bit((uint32_t)(dst_dp - 2u) / 2u);
                MirInst *scan = inst->prev->prev;
                MirInst *stz_inst = NULL;
                int rol_count = 0;
                int steps = 0;
                int ok = 1;

                while (scan && steps < 24) {
                    if (scan->op == M65_STZ && scan->mode == AM_DP &&
                        scan->src.kind == MOP_DP_SLOT && scan->src.dp_addr == 6u &&
                        scan->width_req == MW_A16) {
                        stz_inst = scan;
                        break;
                    }

                    if ((scan->defs | scan->uses | scan->clobbers) & dst_bit) {
                        ok = 0;
                        break;
                    }

                    if (scan->op == M65_ROL && scan->mode == AM_DP &&
                        scan->src.kind == MOP_DP_SLOT && scan->src.dp_addr == 6u) {
                        ++rol_count;
                    } else if (scan->op != M65_LDA && scan->op != M65_CMP &&
                               scan->op != M65_TXA && scan->op != M65_TYA &&
                               scan->op != M65_AND && scan->op != M65_SEC &&
                               scan->op != M65_CLC) {
                        ok = 0;
                        break;
                    }

                    scan = scan->prev;
                    ++steps;
                }

                if (ok && stz_inst && rol_count >= 2) {
                    MirInst *p;

                    for (p = stz_inst; p != inst->prev; p = p->next) {
                        if ((p->op == M65_STZ || p->op == M65_ROL) &&
                            p->mode == AM_DP && p->src.kind == MOP_DP_SLOT &&
                            p->src.dp_addr == 6u) {
                            p->src.dp_addr = dst_dp;
                            mir_inst_compute_effects(p);
                        }
                    }

                    prev = inst->prev->prev;
                    mir_block_remove(b, inst->prev);
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            // Update backward live state for next iteration
            {
                uint32_t d = 0u;
                uint32_t u = 0u;

                inst_liveness_du(mf, inst, &d, &u);
                live_r = (live_r & ~d) | u;

                if (inst_is_spill_store(mf, inst, &sid) && inst->width_req != MW_A8) {
                    bit_clear(live_sp, sid);
                }

                if (inst_is_spill_load(mf, inst, &sid)) {
                    bit_set(live_sp, sid);
                }
            }

            inst = prev;
        }
    }

    // Forward pass per block: redundant load/store/transfer and duplicate clc/sec elimination
    {
        IncomingRegisters *incoming = calloc(mf->block_count, sizeof *incoming);

        if (!incoming) {
            fputs("zicc: out of memory in peephole_pass\n", stderr);
            exit(EXIT_FAILURE);
        }

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;
        RegTrack tr_a = incoming[bi].a;
        RegTrack tr_a_alias = {0}; // second known source of the accumulator value
        RegTrack tr_x = incoming[bi].x;
        RegTrack tr_y = incoming[bi].y;
        RegTrack tr_dp[2] = {{0}, {0}}; // tracks values staged in z:$02 and z:$04
        MirWidthReq a_nz_wreq = incoming[bi].a_nz_wreq;
        int a_nz_fresh = a_nz_wreq != MW_ANY;
        int a_eq_x = incoming[bi].a_eq_x;
        int a_eq_y = incoming[bi].a_eq_y;
        int cmp_valid = 0;
        MirMode cmp_mode = AM_IMP;
        MirOpnd cmp_opnd = {0};
        MirWidthReq cmp_wreq = MW_ANY;
        int carry = -1;

        // Propagate known carry across incoming bcs/bcc edges when all predecessors agree
        if (!unknown_entry[bi] && b->pred_count > 0) {
            int agreed_c = -1;
            int all_ok = 1;
            uint32_t pi;

            for (pi = 0; pi < b->pred_count; ++pi) {
                uint32_t pid = b->preds[pi];
                const MirBlock *pb = mf->blocks[pid];
                const MirInst *ps;
                int edge_c = -1;
                int path_c = -1;

                if (pid >= bi) {
                    all_ok = 0;
                    break;
                }

                for (ps = pb->first; ps; ps = ps->next) {
                    if (mir_op_is_branch(ps->op) && ps->src.kind == MOP_LABEL &&
                        ps->src.label_block == bi) {
                        int c_here = ps->op == M65_BCS ? 1 : ps->op == M65_BCC ? 0 : path_c;

                        if (c_here < 0 || (edge_c >= 0 && edge_c != c_here)) {
                            edge_c = -2;
                            break;
                        }

                        edge_c = c_here;
                    }

                    path_c = carry_on_fallthrough(ps, path_c);
                }

                // Check fallthrough edge pid + 1 == bi when pb doesn't end in unconditional jump
                if (edge_c != -2 && pid + 1u == bi &&
                    (!pb->last || !mir_op_is_terminator(pb->last->op))) {
                    if (path_c < 0 || (edge_c >= 0 && edge_c != path_c)) {
                        edge_c = -2;
                    } else {
                        edge_c = path_c;
                    }
                }

                if (edge_c < 0 || (agreed_c >= 0 && agreed_c != edge_c)) {
                    all_ok = 0;
                    break;
                }

                agreed_c = edge_c;
            }

            if (all_ok && agreed_c >= 0) {
                carry = agreed_c;
            }
        }

        while (inst) {
            MirInst *next = inst->next;

            if (subtract_before_borrow(b, inst, &li)) {
                next = inst->next;
                changed = 1;
            }

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
                record_register_edge(mf, incoming, unknown_entry, inst->src.label_block,
                                     &tr_a, &tr_x, &tr_y, a_eq_x, a_eq_y,
                                     a_nz_fresh ? a_nz_wreq : MW_ANY);
            }

            if (inst->op == M65_CLC) {
                if (carry == 0) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                // When C is already 1, clc; adc #K (1..16) -> adc #(K-1) (saves 2 cycles & 1 byte)
                if (carry == 1 && next && next->op == M65_ADC && next->mode == AM_IMM &&
                    !next->src.sym && next->src.imm >= 1 && next->src.imm <= 16 &&
                    (!next->next || (next->next->op != M65_BVC && next->next->op != M65_BVS))) {
                    next->src.imm -= 1;
                    mir_block_remove(b, inst);
                    changed = 1;
                    carry = -1;
                    inst = next;
                    continue;
                }

                carry = 0;
                cmp_valid = 0;
                inst = next;
                continue;
            }

            if (inst->op == M65_SEC) {
                MirInst *subtract = next;

                if (carry == 1) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                if (subtract && subtract->op == M65_LDA) {
                    subtract = subtract->next;
                }

                // SBC with clear carry already subtracts one in addition to its operand
                if (carry == 0 && subtract && subtract->op == M65_SBC && subtract->mode == AM_IMM &&
                    !subtract->src.sym && subtract->src.imm >= 1 && subtract->src.imm <= 0x7F) {
                    --subtract->src.imm;
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                carry = 1;
                cmp_valid = 0;
                inst = next;
                continue;
            }

            // Drop redundant cmp against identical operand when A and flags didn't change
            if (inst->op == M65_CMP && !inst->is_volatile && cmp_valid &&
                cmp_mode == inst->mode && cmp_wreq == inst->width_req &&
                opnd_equal(&cmp_opnd, &inst->src)) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            // A scratch word already held in X or Y can be loaded with a transfer
            if (inst->op == M65_LDA && !inst->is_volatile && inst->mode == AM_DP &&
                inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr >= 2u &&
                inst->src.dp_addr < 34u && !(inst->src.dp_addr & 1u)) {
                int from_x = tracks_dp_word(&tr_x, &inst->src);
                int from_y = tracks_dp_word(&tr_y, &inst->src);

                // A commutative operation can start with either word, including one already in X or Y
                if (!from_x && !from_y && next && inst->width_req == MW_A16 &&
                    (next->op == M65_ADC || next->op == M65_EOR || next->op == M65_AND || next->op == M65_ORA) &&
                    is_private_word(next) &&
                    !tracks_dp_word(&tr_a, &inst->src) && !tracks_dp_word(&tr_a_alias, &inst->src)) {
                    from_x = tracks_dp_word(&tr_x, &next->src);
                    from_y = tracks_dp_word(&tr_y, &next->src);

                    if (from_x || from_y) {
                        next->src = inst->src;
                        mir_inst_compute_effects(next);
                    }
                }

                if (from_x || from_y) {
                    inst->op = from_x ? M65_TXA : M65_TYA;
                    inst->mode = AM_IMP;
                    inst->src = mop_none();
                    mir_inst_compute_effects(inst);
                    changed = 1;
                }
            }

            // Drop redundant txa/tya when A already equals X/Y (e.g. switch cascades)
            if (inst->width_req == MW_A16 &&
                ((inst->op == M65_TXA && a_eq_x) || (inst->op == M65_TYA && a_eq_y)) &&
                ((a_nz_fresh && a_nz_wreq == MW_A16) ||
                 (next && (next->op == M65_RTS || next->op == M65_RTL ||
                           (!(next->uses & MR_NZ) && (next->defs & MR_NZ)))) ||
                 (inst->prev && next && next->op == M65_STA &&
                  ((inst->op == M65_TXA && inst->prev->op == M65_INY && next->mode == AM_ABS_Y) ||
                   (inst->op == M65_TYA && inst->prev->op == M65_INX && next->mode == AM_ABS_X)) &&
                  next_overwrites_nz(next->next)))) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            // stz loc; lda loc -> stz loc; lda #0 (lets DCE kill dead stz too)
            if (inst->op == M65_LDA && !inst->is_volatile && inst->prev &&
                inst->prev->op == M65_STZ && !inst->prev->is_volatile &&
                inst->prev->mode == inst->mode && inst->prev->width_req == inst->width_req &&
                opnd_equal(&inst->prev->src, &inst->src)) {
                inst->mode = AM_IMM;
                inst->src = mop_imm(0);
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            // Rewrite [z:$02] / [z:$02],y directly to [z:DP_W] when z:$02/$04 hold adjacent DP pair
            if ((inst->mode == AM_IND_LONG || inst->mode == AM_IND_LONG_Y) &&
                inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr == 2u &&
                tr_dp[0].valid && tr_dp[1].valid &&
                tr_dp[0].mode == AM_DP && tr_dp[1].mode == AM_DP &&
                tr_dp[0].opnd.kind == MOP_DP_SLOT && tr_dp[1].opnd.kind == MOP_DP_SLOT &&
                tr_dp[0].opnd.dp_addr >= 6u && tr_dp[0].opnd.dp_addr <= 30u &&
                tr_dp[1].opnd.dp_addr == tr_dp[0].opnd.dp_addr + 2u) {
                inst->src.dp_addr = tr_dp[0].opnd.dp_addr;
                mir_inst_compute_effects(inst);
                changed = 1;
            }

            if (inst->op == M65_LDA && !inst->is_volatile) {
                const RegTrack *hit = NULL;

                if (tracks_load(&tr_a, inst)) {
                    hit = &tr_a;
                } else if (tracks_load(&tr_a_alias, inst)) {
                    hit = &tr_a_alias;
                }

                if (hit) {
                    // Safe to drop if NZ flags still match A or next instruction doesn't need NZ
                    int same_w = (hit->wreq == inst->width_req);
                    int nz_ok = same_w && (hit->nz_valid || (a_nz_fresh && a_nz_wreq == inst->width_req));

                    if (nz_ok || load_flags_unused(mf, &li, b, next)) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }
                }

                track_invalidate_on_inst(&tr_x, inst, MR_X);
                track_invalidate_on_inst(&tr_y, inst, MR_Y);
                tr_a_alias.valid = 0;
                tr_a_alias.nz_valid = 0;
                tr_a.valid = 1;
                tr_a.mode = inst->mode;
                tr_a.opnd = inst->src;
                tr_a.wreq = inst->width_req;
                tr_a.nz_valid = 1;
                a_nz_fresh = 1;
                a_nz_wreq = inst->width_req;
                a_eq_x = 0;
                a_eq_y = 0;
                cmp_valid = 0;
                inst = next;
                continue;
            }

            if (inst->op == M65_STA && !inst->is_volatile) {
                if (tr_a.valid && tr_a.mode == inst->mode && tr_a.wreq == inst->width_req &&
                    opnd_equal(&tr_a.opnd, &inst->src)) {
                    // Self-store back to the exact same location just loaded into A
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                // Drop duplicate far-pointer staging into z:$02 or z:$04 when it already holds A
                if (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                    (inst->src.dp_addr == 2u || inst->src.dp_addr == 4u)) {
                    uint32_t dslot = (inst->src.dp_addr == 2u) ? 0u : 1u;
                    int can_track = (inst->width_req == MW_A16 && tr_a.valid &&
                                     tr_a.wreq == MW_A16 &&
                                     (tr_a.mode == AM_DP || tr_a.mode == AM_STACK ||
                                      tr_a.mode == AM_ABS || tr_a.mode == AM_IMM));

                    if (can_track && tr_dp[dslot].valid && tr_dp[dslot].mode == tr_a.mode &&
                        opnd_equal(&tr_dp[dslot].opnd, &tr_a.opnd)) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }

                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));

                    if (can_track) {
                        tr_dp[dslot] = tr_a;
                    }
                } else {
                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));
                }

                track_invalidate_on_inst(&tr_x, inst, MR_X);
                track_invalidate_on_inst(&tr_y, inst, MR_Y);

                // Remember A now matches this stored DP/stack/abs location
                if (inst->mode == AM_DP || inst->mode == AM_STACK || inst->mode == AM_ABS) {
                    int prev_nz = (tr_a.valid && tr_a.nz_valid && tr_a.wreq == inst->width_req) ||
                                  (a_nz_fresh && a_nz_wreq == inst->width_req);

                    if (tr_a.valid && tr_a.wreq == inst->width_req &&
                        (tr_a.mode == AM_IMM || (inst->mode == AM_ABS && tr_a.mode == AM_DP))) {
                        tr_a_alias = tr_a;
                        tr_a_alias.nz_valid = prev_nz;
                        track_accumulator_store(&tr_a_alias, inst);
                    } else if (inst->mode == AM_DP && tr_a_alias.mode != AM_IMM) {
                        tr_a_alias.valid = 0;
                        tr_a_alias.nz_valid = 0;
                    } else {
                        track_accumulator_store(&tr_a_alias, inst);
                    }

                    tr_a.valid = 1;
                    tr_a.mode = inst->mode;
                    tr_a.opnd = inst->src;
                    tr_a.wreq = inst->width_req;
                    tr_a.nz_valid = prev_nz;
                } else {
                    track_accumulator_store(&tr_a, inst);
                    track_accumulator_store(&tr_a_alias, inst);
                }

                if (cmp_valid && cmp_mode != AM_IMM) {
                    cmp_valid = 0;
                }

                inst = next;
                continue;
            }

            if ((inst->op == M65_LDX || inst->op == M65_LDY) && !inst->is_volatile) {
                int use_x = inst->op == M65_LDX;
                RegTrack *reg = use_x ? &tr_x : &tr_y;
                RegTrack *other = use_x ? &tr_y : &tr_x;
                MirMode mode = inst->mode;
                MirOpnd operand = inst->src;

                if (reg->valid && reg->mode == mode && opnd_equal(&reg->opnd, &operand)) {
                    int nz_ok = reg->nz_valid;

                    if (!nz_ok && next && (next->uses & MR_NZ) == 0u &&
                        ((next->defs & MR_NZ) != 0u ||
                         (next->op == M65_STA && next->next &&
                          (next->next->uses & MR_NZ) == 0u &&
                          (next->next->defs & MR_NZ) != 0u))) {
                        nz_ok = 1;
                    }

                    if (nz_ok || load_flags_unused(mf, &li, b, next)) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }
                }

                if (reg->valid && reg->mode == AM_IMM && mode == AM_IMM &&
                    !reg->opnd.sym && !operand.sym) {
                    uint16_t difference = (uint16_t)((uint32_t)operand.imm - (uint32_t)reg->opnd.imm);

                    if (difference == 1u || difference == UINT16_MAX) {
                        inst->op = difference == 1u ? (use_x ? M65_INX : M65_INY) :
                                                       (use_x ? M65_DEX : M65_DEY);
                        inst->mode = AM_IMP;
                        inst->src = mop_none();
                        inst->width_req = MW_ANY;
                        mir_inst_compute_effects(inst);
                        changed = 1;
                    }
                }

                track_invalidate_on_inst(&tr_a, inst, MR_A);
                track_invalidate_on_inst(other, inst, use_x ? MR_Y : MR_X);
                reg->valid = 1;
                reg->mode = mode;
                reg->opnd = operand;
                reg->wreq = MW_ANY;
                reg->nz_valid = 1;
                a_nz_fresh = 0;

                if (use_x) {
                    a_eq_x = 0;
                } else {
                    a_eq_y = 0;
                }

                cmp_valid = 0;
                inst = next;
                continue;
            }

            if (inst->op == M65_STX && !inst->is_volatile) {
                if (tr_x.valid && tr_x.mode == inst->mode && opnd_equal(&tr_x.opnd, &inst->src)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                if (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                    (inst->src.dp_addr == 2u || inst->src.dp_addr == 4u)) {
                    uint32_t dslot = (inst->src.dp_addr == 2u) ? 0u : 1u;
                    int can_track = (tr_x.valid &&
                                     (tr_x.mode == AM_DP || tr_x.mode == AM_ABS ||
                                      tr_x.mode == AM_IMM));

                    if (can_track && tr_dp[dslot].valid && tr_dp[dslot].mode == tr_x.mode &&
                        opnd_equal(&tr_dp[dslot].opnd, &tr_x.opnd)) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }

                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));

                    if (can_track) {
                        tr_dp[dslot] = tr_x;
                        tr_dp[dslot].wreq = MW_A16;
                    }
                } else {
                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));
                }

                track_invalidate_on_inst(&tr_a, inst, MR_A);
                track_invalidate_on_inst(&tr_y, inst, MR_Y);

                if (inst->mode == AM_DP || inst->mode == AM_ABS) {
                    int prev_nz = (tr_x.valid && tr_x.nz_valid);

                    tr_x.valid = 1;
                    tr_x.mode = inst->mode;
                    tr_x.opnd = inst->src;
                    tr_x.wreq = MW_ANY;
                    tr_x.nz_valid = prev_nz;
                } else {
                    track_invalidate_on_inst(&tr_x, inst, MR_X);
                }

                if (cmp_valid && cmp_mode != AM_IMM) {
                    cmp_valid = 0;
                }

                inst = next;
                continue;
            }

            if (inst->op == M65_STY && !inst->is_volatile) {
                if (tr_y.valid && tr_y.mode == inst->mode && opnd_equal(&tr_y.opnd, &inst->src)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }

                if (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                    (inst->src.dp_addr == 2u || inst->src.dp_addr == 4u)) {
                    uint32_t dslot = (inst->src.dp_addr == 2u) ? 0u : 1u;
                    int can_track = (tr_y.valid &&
                                     (tr_y.mode == AM_DP || tr_y.mode == AM_ABS ||
                                      tr_y.mode == AM_IMM));

                    if (can_track && tr_dp[dslot].valid && tr_dp[dslot].mode == tr_y.mode &&
                        opnd_equal(&tr_dp[dslot].opnd, &tr_y.opnd)) {
                        mir_block_remove(b, inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }

                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));

                    if (can_track) {
                        tr_dp[dslot] = tr_y;
                        tr_dp[dslot].wreq = MW_A16;
                    }
                } else {
                    track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                    track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));
                }

                track_invalidate_on_inst(&tr_a, inst, MR_A);
                track_invalidate_on_inst(&tr_x, inst, MR_X);

                if (inst->mode == AM_DP || inst->mode == AM_ABS) {
                    int prev_nz = (tr_y.valid && tr_y.nz_valid);

                    tr_y.valid = 1;
                    tr_y.mode = inst->mode;
                    tr_y.opnd = inst->src;
                    tr_y.wreq = MW_ANY;
                    tr_y.nz_valid = prev_nz;
                } else {
                    track_invalidate_on_inst(&tr_y, inst, MR_Y);
                }

                if (cmp_valid && cmp_mode != AM_IMM) {
                    cmp_valid = 0;
                }

                inst = next;
                continue;
            }

            if (inst->op == M65_STZ && !inst->is_volatile &&
                inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                (inst->src.dp_addr == 2u || inst->src.dp_addr == 4u)) {
                uint32_t dslot = (inst->src.dp_addr == 2u) ? 0u : 1u;

                if (inst->width_req == MW_A16 && tr_dp[dslot].valid &&
                    tr_dp[dslot].mode == AM_IMM && !tr_dp[dslot].opnd.sym &&
                    tr_dp[dslot].opnd.imm == 0) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }
            }

            // Redundant adjacent register transfers: tax; txa or txa; tax
            if (inst->op == M65_TXA && inst->prev && inst->prev->op == M65_TAX &&
                inst->prev->width_req == MW_A16 && inst->width_req == MW_A16) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            if (inst->op == M65_TAX && inst->prev && inst->prev->op == M65_TXA &&
                inst->prev->width_req == MW_A16 && inst->width_req == MW_A16) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            if (inst->op == M65_TYA && inst->prev && inst->prev->op == M65_TAY &&
                inst->prev->width_req == MW_A16 && inst->width_req == MW_A16) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            if (inst->op == M65_TAY && inst->prev && inst->prev->op == M65_TYA &&
                inst->prev->width_req == MW_A16 && inst->width_req == MW_A16) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            if ((inst->op == M65_TYX && inst->prev && inst->prev->op == M65_TXY) ||
                (inst->op == M65_TXY && inst->prev && inst->prev->op == M65_TYX)) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            // Arithmetic results can still match an index even without a tracked load
            if (inst->width_req == MW_A16 &&
                ((inst->op == M65_TAX && a_eq_x) || (inst->op == M65_TAY && a_eq_y)) &&
                next && !(next->uses & MR_NZ) && (next->defs & MR_NZ)) {
                mir_block_remove(b, inst);
                changed = 1;
                inst = next;
                continue;
            }

            if (inst->width_req == MW_A16 && (inst->op == M65_TAX || inst->op == M65_TAY)) {
                const RegTrack *index = inst->op == M65_TAX ? &tr_x : &tr_y;

                if (redundant_index_transfer(&tr_a, index, next)) {
                    mir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }
            }

            carry = carry_on_fallthrough(inst, carry);

            if (inst->op == MP_RAW) {
                tr_a.valid = 0;
                tr_a.nz_valid = 0;
                tr_a_alias.valid = 0;
                tr_a_alias.nz_valid = 0;
                tr_x.valid = 0;
                tr_x.nz_valid = 0;
                tr_y.valid = 0;
                tr_y.nz_valid = 0;
                tr_dp[0].valid = 0;
                tr_dp[0].nz_valid = 0;
                tr_dp[1].valid = 0;
                tr_dp[1].nz_valid = 0;
                a_nz_fresh = 0;
                a_eq_x = 0;
                a_eq_y = 0;
                cmp_valid = 0;
                carry = -1;
            } else {
                uint32_t ad = inst->defs | inst->clobbers;
                RegTrack prev_a = tr_a;
                RegTrack prev_x = tr_x;
                RegTrack prev_y = tr_y;

                track_invalidate_on_inst(&tr_a, inst, MR_A);
                track_invalidate_on_inst(&tr_a_alias, inst, MR_A);
                track_invalidate_on_inst(&tr_x, inst, MR_X);
                track_invalidate_on_inst(&tr_y, inst, MR_Y);
                track_invalidate_on_inst(&tr_dp[0], inst, mir_dp_bit(0));
                track_invalidate_on_inst(&tr_dp[1], inst, mir_dp_bit(1));

                if (inst->op == M65_STZ && !inst->is_volatile &&
                    inst->width_req == MW_A16 && inst->mode == AM_DP &&
                    inst->src.kind == MOP_DP_SLOT &&
                    (inst->src.dp_addr == 2u || inst->src.dp_addr == 4u)) {
                    uint32_t dslot = (inst->src.dp_addr == 2u) ? 0u : 1u;

                    tr_dp[dslot].valid = 1;
                    tr_dp[dslot].mode = AM_IMM;
                    tr_dp[dslot].opnd = mop_imm(0);
                    tr_dp[dslot].wreq = MW_A16;
                    tr_dp[dslot].nz_valid = 0;
                }

                if ((inst->op == M65_TAX || inst->op == M65_TXA) && inst->width_req == MW_A16) {
                    if (inst->op == M65_TAX && prev_a.valid && prev_a.wreq == MW_A16 &&
                        (prev_a.mode == AM_DP || prev_a.mode == AM_ABS ||
                         prev_a.mode == AM_STACK || prev_a.mode == AM_IMM)) {
                        tr_x = prev_a;
                        tr_x.wreq = MW_ANY;
                        tr_x.nz_valid = 1;
                    } else if (inst->op == M65_TXA && prev_x.valid &&
                               (prev_x.mode == AM_DP || prev_x.mode == AM_ABS ||
                                prev_x.mode == AM_STACK || prev_x.mode == AM_IMM)) {
                        tr_a = prev_x;
                        tr_a.wreq = MW_A16;
                        tr_a.nz_valid = 1;
                    }

                    a_eq_x = 1;
                    a_eq_y = 0;
                } else if ((inst->op == M65_TAY || inst->op == M65_TYA) &&
                           inst->width_req == MW_A16) {
                    if (inst->op == M65_TAY && prev_a.valid && prev_a.wreq == MW_A16 &&
                        (prev_a.mode == AM_DP || prev_a.mode == AM_ABS ||
                         prev_a.mode == AM_STACK || prev_a.mode == AM_IMM)) {
                        tr_y = prev_a;
                        tr_y.wreq = MW_ANY;
                        tr_y.nz_valid = 1;
                    } else if (inst->op == M65_TYA && prev_y.valid &&
                               (prev_y.mode == AM_DP || prev_y.mode == AM_ABS ||
                                prev_y.mode == AM_STACK || prev_y.mode == AM_IMM)) {
                        tr_a = prev_y;
                        tr_a.wreq = MW_A16;
                        tr_a.nz_valid = 1;
                    }

                    a_eq_y = 1;
                    a_eq_x = 0;
                } else {
                    if (ad & (MR_A | MR_X)) {
                        a_eq_x = 0;
                    }

                    if (ad & (MR_A | MR_Y)) {
                        a_eq_y = 0;
                    }
                }

                if (inst->op == M65_CMP && !inst->is_volatile &&
                    (inst->mode == AM_IMM || inst->mode == AM_DP || inst->mode == AM_ABS)) {
                    cmp_valid = 1;
                    cmp_mode = inst->mode;
                    cmp_opnd = inst->src;
                    cmp_wreq = inst->width_req;
                } else if ((ad & (MR_A | MR_N | MR_Z | MR_C)) ||
                           (cmp_valid && cmp_mode != AM_IMM && (ad & MR_MEM))) {
                    cmp_valid = 0;
                }

                if (prev_sets_nz_from_a(inst, inst->width_req)) {
                    a_nz_fresh = 1;
                    a_nz_wreq = inst->width_req;
                } else if (!inst_preserves_nz_and_reg(inst, MR_A)) {
                    a_nz_fresh = 0;
                }
            }

            inst = next;
        }

        if (bi + 1u < mf->block_count && (!b->last || !mir_op_is_terminator(b->last->op))) {
            record_register_edge(mf, incoming, unknown_entry, bi + 1u,
                                 &tr_a, &tr_x, &tr_y, a_eq_x, a_eq_y,
                                 a_nz_fresh ? a_nz_wreq : MW_ANY);
        }
    }

        free(incoming);
    }

    free(unknown_entry);
    free(live_sp);
    free_liveness(&li);
    return changed;
}

static void recompute_dp_and_spill_usage(MirFunc *mf)
{
    uint32_t dp_mask = 0u;
    uint32_t bi;
    uint32_t i;
    uint8_t *slot_used = NULL;

    if (mf->slot_count > 0) {
        slot_used = calloc(mf->slot_count, sizeof *slot_used);

        if (!slot_used) {
            fputs("zicc: out of memory in recompute_dp_and_spill_usage\n", stderr);
            exit(EXIT_FAILURE);
        }
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u) {
                if (inst->defs & MR_ALL_DP) {
                    dp_mask |= (inst->defs & MR_ALL_DP) >> MR_DP_SHIFT;
                }
            }

            if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
                (inst->op == M65_JML && inst->mode == AM_IND_LONG)) {
                dp_mask |= (inst->clobbers & MR_ALL_DP) >> MR_DP_SHIFT;
            }

            if (slot_used && inst->src.kind == MOP_STACK_SLOT &&
                inst->src.slot_id < mf->slot_count) {
                slot_used[inst->src.slot_id] = 1;
            }
        }
    }

    mf->dp_used_mask = dp_mask;

    // Shrink completely unused spill slots to size 0 so mir_frame omits empty spill frames
    if (slot_used) {
        for (i = 0; i < mf->slot_count; ++i) {
            if (mf->slots[i].is_spill && !slot_used[i]) {
                mf->slots[i].size = 0;
            }
        }

        free(slot_used);
    }
}

// Lower deferred constant-offset far loads ([dp],y with aux > 0) while preserving live Y
static void expand_deferred_far_y(MirFunc *mf)
{
    MirLiveInfo li;
    uint32_t bi;
    int has_any = 0;

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->mode == AM_IND_LONG_Y && inst->aux > 0) {
                has_any = 1;
                break;
            }
        }

        if (has_any) {
            break;
        }
    }

    if (!has_any) {
        return;
    }

    compute_liveness(mf, &li);

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->last;
        uint32_t live_r = li.reg_out[bi];

        MirInst *next_save = NULL;

        while (inst) {
            MirInst *prev = inst->prev;
            uint32_t defs;
            uint32_t uses;

            // Y is supplied by the expansion, so only the original instruction has incoming uses
            inst_liveness_du(mf, inst, &defs, &uses);

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live_r |= li.reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &li, inst, &live_r, NULL, NULL);
            }

            if (inst->mode == AM_IND_LONG_Y && inst->aux > 0) {
                uint32_t off = inst->aux;
                MirInst *ldy = mir_inst_create(mf, M65_LDY, AM_IMM, MW_ANY, mop_imm((int32_t)off));

                inst->aux = 0;

                if (live_r & MR_Y) {
                    int use_x = !((live_r | uses | defs) & MR_X);
                    MirOp save_op = use_x ? M65_TYX : M65_STY;
                    MirMode mode = use_x ? AM_IMP : AM_DP;
                    MirOpnd home = use_x ? mop_none() : mop_dp(0x06);
                    MirInst *save = mir_inst_create(mf, save_op, mode, MW_ANY, home);

                    mir_block_insert_before(b, inst, save);
                    mir_block_insert_before(b, inst, ldy);

                    // Keep the original Y in X between indexed loads if both registers are untouched
                    if (use_x && next_save && inst->op == M65_LDA) {
                        mir_block_remove(b, next_save);
                    } else {
                        MirOp restore_op = use_x ? M65_TXY : M65_LDY;
                        MirInst *rest = mir_inst_create(mf, restore_op, mode, MW_ANY, home);

                        mir_block_insert_after(b, inst, rest);

                        if (live_r & MR_NZ) {
                            MirInst *test = mir_inst_create(mf, M65_ORA, AM_IMM, inst->width_req,
                                                           mop_imm(0));

                            mir_block_insert_after(b, rest, test);
                        }
                    }

                    if (!use_x) {
                        mf->dp_used_mask |= (1u << 2);
                    }

                    next_save = use_x ? save : NULL;
                } else {
                    mir_block_insert_before(b, inst, ldy);
                    next_save = NULL;
                }

                mir_inst_compute_effects(inst);
            } else if (((defs | uses) & (MR_X | MR_Y)) || inst->op == MP_RAW ||
                       mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op)) {
                next_save = NULL;
            }

            live_r = (live_r & ~defs) | uses;
            inst = prev;
        }
    }

    free_liveness(&li);
}

static int cursor_already_in_x(const MirBlock *pre, const MirBlock *body, const MirInst *step, uint32_t slot)
{
    const MirInst *inst;
    int have_x = 0;

    // X must already hold the pointer along every incoming branch and on fallthrough
    for (inst = pre->first; inst; inst = inst->next) {
        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block == body->id &&
            !have_x) {
            return 0;
        }

        if ((inst->op == M65_STX || inst->op == M65_LDX) && inst->mode == AM_DP &&
            opnd_equal(&inst->src, &step->src) && !inst->is_volatile) {
            have_x = 1;
        } else if ((inst_all_reg_defs(inst) & (slot | MR_X)) || inst->op == MP_RAW ||
                   (inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT && (inst->src.dp_addr & 1u) &&
                    inst->width_req != MW_A8 && (inst_all_reg_defs(inst) & (MR_ALL_DP | MR_DP_CTR)))) {
            have_x = 0;
        }
    }

    return have_x;
}

// A single-block loop can dedicate X to dereferences and an optional terminal comparison
static int retain_indirect_cursor(MirFunc *mf, MirBlock *body, MirInst *branch, MirInst *step,
                                  MirInst *load, MirInst *cmp, uint32_t slot, const MirLiveInfo *live)
{
    uint32_t exit_live = live->reg_out[body->id];
    MirBlock *pre;
    MirInst *inst;
    MirInst *index_reload = NULL;
    MirInst *indexed_access = NULL;
    unsigned dereferences = 0;
    int reload_x;

    if (body->pred_count != 2u || (step->src.dp_addr & 1u)) {
        return 0;
    }

    pre = mf->blocks[body->preds[body->preds[0] == body->id ? 1 : 0]];

    if (load && (live->reg_in[body->id] & MR_A_ALL)) {
        return 0;
    }

    reload_x = !cursor_already_in_x(pre, body, step, slot);

    if (reload_x) {
        if (pre->succ_count != 1u || !pre->last || (live->reg_in[body->id] & (MR_NZ | MR_X))) {
            return 0;
        }

        for (inst = pre->first; inst; inst = inst->next) {
            if ((mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op)) &&
                (inst != pre->last || inst->op != M65_BRA)) {
                return 0;
            }
        }
    }

    for (inst = body->last; inst != branch; inst = inst->prev) {
        uint32_t defs, uses;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
            exit_live |= live->reg_in[inst->src.label_block];
        }

        inst_liveness_du(mf, inst, &defs, &uses);
        exit_live = (exit_live & ~defs) | uses;
    }

    if (exit_live & (MR_X | slot | (load ? MR_A_ALL : 0u))) {
        return 0;
    }

    for (inst = body->first; inst != branch; inst = inst->next) {
        if (mir_op_is_branch(inst->op)) {
            if (load || inst->src.kind != MOP_LABEL || inst->src.label_block == body->id ||
                (live->reg_in[inst->src.label_block] & (MR_X | slot))) {
                return 0;
            }
        } else if (mir_op_is_terminator(inst->op)) {
            return 0;
        }

        // A prior selector can reload the same cursor between a byte load and store
        if (!index_reload && inst->op == M65_LDX && inst->mode == AM_DP && !inst->is_volatile &&
            opnd_equal(&inst->src, &step->src) && inst->next && inst->next->op == M65_LDA &&
            !(inst->next->uses & (MR_NZ | MR_X)) && inst->next->next && inst->next->next->mode == AM_ABS_X) {
            index_reload = inst;
            indexed_access = inst->next->next;
            continue;
        }

        if (inst->op == MP_RAW ||
            inst->op == MP_MVN || inst->op == MP_CALL || inst->op == M65_JSR || inst->op == M65_JSL ||
            (inst_all_reg_defs(inst) & MR_X) || (inst != indexed_access && (inst->uses & MR_X)) ||
            (inst->src.kind == MOP_DP_SLOT && (inst->src.dp_addr & 1u))) {
            return 0;
        }

        if (inst == step || inst == load) {
            continue;
        }

        if ((inst->uses | inst_all_reg_defs(inst)) & slot) {
            if (inst->mode != AM_IND_DP || !opnd_equal(&inst->src, &step->src) ||
                !mir_op_mode_valid(inst->op, AM_ABS_X)) {
                return 0;
            }

            ++dereferences;
        }
    }

    if (!dereferences) {
        return 0;
    }

    if (reload_x) {
        MirInst *initial = mir_inst_create(mf, M65_LDX, AM_DP, MW_ANY, step->src);

        mir_block_insert_before(pre, pre->last->op == M65_BRA ? pre->last : NULL, initial);
    }

    for (inst = body->first; inst != branch; inst = inst->next) {
        if (inst->mode == AM_IND_DP && opnd_equal(&inst->src, &step->src)) {
            inst->mode = AM_ABS_X;
            inst->src = mop_sym("$0000", 0, 0, 0);
            mir_inst_compute_effects(inst);
        }
    }

    if (index_reload) {
        mir_block_remove(body, index_reload);
    }

    step->op = step->op == M65_INC ? M65_INX : M65_DEX;
    step->mode = AM_IMP;
    step->width_req = MW_ANY;
    step->src = mop_none();
    mir_inst_compute_effects(step);

    if (load) {
        mir_block_remove(body, load);
        cmp->op = M65_CPX;
        cmp->width_req = MW_ANY;
        mir_inst_compute_effects(cmp);
    }

    return 1;
}

static int retain_stream_cursor(MirFunc *mf, MirBlock *body, const MirLiveInfo *live)
{
    MirInst *back;
    MirInst *step = NULL;
    MirInst *inst;

    for (back = body->first; back; back = back->next) {
        if (mir_op_is_branch(back->op) && back->src.kind == MOP_LABEL && back->src.label_block == body->id) {
            break;
        }
    }

    if (!back) {
        return 0;
    }

    for (inst = body->first; inst != back; inst = inst->next) {
        if ((inst->op == M65_INC || inst->op == M65_DEC) && inst->mode == AM_DP && inst->width_req == MW_A16 &&
            inst->src.kind == MOP_DP_SLOT && !inst->is_volatile && (inst->defs & MR_ALL_DP)) {
            if (step) {
                return 0;
            }

            step = inst;
        }
    }

    return step && retain_indirect_cursor(mf, body, back, step, NULL, NULL, step->defs & MR_ALL_DP, live);
}

// Keep an accumulator update in A between iterations, restoring the index only on exit
static int retain_loop_accumulator(MirFunc *mf, MirBlock *body, const MirLiveInfo *li)
{
    MirInst *restore = body->first;
    MirInst *save, *back, *init, *inst;
    MirBlock *pre;
    uint32_t index, live;
    MirOp save_op, init_op;

    if (!restore || (restore->op != M65_TYA && restore->op != M65_TXA) || restore->width_req != MW_A16 ||
        body->id == 0u || body->pred_count != 2u || body->preds[0] != body->id - 1u ||
        body->preds[1] != body->id || !restore->next || !prev_sets_nz_from_a(restore->next, MW_A16) ||
        (restore->next->uses & MR_NZ)) {
        return 0;
    }

    pre = mf->blocks[body->id - 1u];
    index = restore->uses & (MR_X | MR_Y);
    save_op = index == MR_Y ? M65_TAY : M65_TAX;
    init_op = index == MR_Y ? M65_LDY : M65_LDX;

    for (init = pre->last; init && init->op != init_op; init = init->prev) {
        if ((init->uses | init->defs | init->clobbers) & (MR_A | index) ||
            mir_op_is_branch(init->op) || mir_op_is_terminator(init->op) || init->op == MP_RAW) {
            return 0;
        }
    }

    // A guard before the load can skip the loop without reaching the moved transfer
    if (!init || has_branch_before(pre, NULL, body->id)) {
        return 0;
    }

    for (save = restore->next; save && save->op != save_op; save = save->next) {
        if (((save->uses | save->defs | save->clobbers) & index) || mir_op_is_branch(save->op) ||
            mir_op_is_terminator(save->op) || save->op == MP_RAW) {
            return 0;
        }
    }

    if (!save || save->width_req != MW_A16 || !prev_sets_nz_from_a(save->prev, MW_A16)) {
        return 0;
    }

    for (back = save->next; back && !mir_op_is_branch(back->op); back = back->next) {
        if (((back->uses | back->defs | back->clobbers) & (MR_A | index)) ||
            mir_op_is_terminator(back->op) || back->op == MP_RAW) {
            return 0;
        }
    }

    if (!back || back->op == M65_BRA || back->src.kind != MOP_LABEL || back->src.label_block != body->id) {
        return 0;
    }

    live = li->reg_out[body->id];

    for (inst = body->last; inst != back; inst = inst->prev) {
        uint32_t defs, uses;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
            live |= li->reg_in[inst->src.label_block];
        } else {
            merge_jtab_liveness(mf, li, inst, &live, NULL, NULL);
        }

        inst_liveness_du(mf, inst, &defs, &uses);
        live = (live & ~defs) | uses;
    }

    if (live & MR_NZ) {
        return 0;
    }

    mir_block_remove(body, restore);
    mir_block_insert_after(pre, init, restore);
    mir_block_remove(body, save);
    mir_block_insert_after(body, back, save);
    return 1;
}


// Use X for a byte fill's address and Y for its word count
static int retain_byte_fill_cursor(MirFunc *mf, MirBlock *body, MirBlock *pre, MirInst *end,
                                   MirInst *store, MirInst *back, const MirLiveInfo *live)
{
    MirInst *count = back->prev;
    MirInst *setup = body->first;
    MirOpnd slot = count->src;
    uint32_t after = live_after_inst(mf, live, body, back);
    uint64_t bytes = dp_live_after(mf, body, back, live);

    if (store->op != M65_STZ || store->mode != AM_ABS_X || store->width_req != MW_A8 ||
        store->is_volatile || back->op != M65_BNE || !is_private_word(count) ||
        count->op != M65_DEC || (after & (MR_A_ALL | MR_X | MR_Y | MR_C | MR_V)) ||
        (bytes & dp_operand_bytes(&slot, 2u))) {
        return 0;
    }

    for (const MirInst *step = store->next; step != count; step = step->next) {
        if (step->op != M65_INY) {
            return 0;
        }
    }

    while (setup != store) {
        MirInst *next = setup->next;

        mir_block_remove(body, setup);
        mir_block_insert_before(pre, end, setup);
        setup = next;
    }

    mir_block_insert_before(pre, end, mir_inst_create(mf, M65_LDY, AM_DP, MW_ANY, slot));

    for (MirInst *step = store->next; step != count; step = step->next) {
        step->op = M65_INX;
        mir_inst_compute_effects(step);
    }

    count->op = M65_DEY;
    count->mode = AM_IMP;
    count->width_req = MW_ANY;
    count->src = mop_none();
    mir_inst_compute_effects(count);
    return 1;
}

// Keep a second index at a fixed offset from the loop's base cursor
static int retain_offset_loop_index(MirFunc *mf, MirBlock *body, const MirLiveInfo *live,
                                    const uint8_t *pinned)
{
    MirInst *source = body->first;
    MirInst *clear = source ? source->next : NULL;
    MirInst *add = clear ? clear->next : NULL;
    MirInst *to_x = add ? add->next : NULL;
    MirInst *first_access = to_x ? to_x->next : NULL;
    MirInst *back, *inst, *cmp;
    MirBlock *pre;
    MirInst *end;
    uint32_t after_setup;
    uint32_t cursor_defs;
    unsigned step = 0;

    if (!body->loop_depth || body->pred_count != 2u || !to_x ||
        source->width_req != MW_A16 ||
        (source->op != M65_TYA && (source->op != M65_LDA || !is_private_word(source))) ||
        clear->op != M65_CLC || add->op != M65_ADC || add->width_req != MW_A16 ||
        add->mode != AM_IMM || add->src.kind != MOP_IMM || (!add->src.sym && !add->src.imm) ||
        to_x->op != M65_TAX || to_x->width_req != MW_A16 ||
        (live->reg_out[body->id] & MR_X) ||
        (body->preds[0] != body->id && body->preds[1] != body->id)) {
        return 0;
    }

    cursor_defs = source->op == M65_TYA ? MR_Y : mir_dp_access_mask(&source->src, 2u);
    pre = mf->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];
    end = pre->last;

    if (!end || pre->succ_count != 1u || pinned[pre->id] ||
        has_branch_before(pre, end, body->id) ||
        ((mir_op_is_branch(end->op) || mir_op_is_terminator(end->op)) &&
         (end->op != M65_BRA || end->src.kind != MOP_LABEL || end->src.label_block != body->id))) {
        return 0;
    }

    for (back = to_x->next; back && !mir_op_is_branch(back->op); back = back->next) {
        uint32_t defs = inst_all_reg_defs(back);

        if ((source->op == M65_TYA && back->op == M65_INY) ||
            (source->op == M65_LDA && back->op == M65_INC && is_private_word(back) &&
             opnd_equal(&back->src, &source->src))) {
            ++step;
        } else if ((defs & (MR_X | cursor_defs)) || mir_op_is_terminator(back->op) ||
                   back->op == MP_CALL || back->op == MP_RAW || back->op == M65_MVN ||
                   back->op == M65_JSR || back->op == M65_JSL ||
                   back->op == M65_SED || back->op == M65_CLD || back->op == M65_PLP ||
                   back->op == M65_TCD || back->op == M65_PLD || back->op == MP_MVN) {
            return 0;
        }
    }

    if (!back || (back->op != M65_BCC && back->op != M65_BNE) ||
        back->src.kind != MOP_LABEL || back->src.label_block != body->id) {
        return 0;
    }

    end = end->op == M65_BRA ? end : NULL;

    if (source->op == M65_TYA && step > 0u && first_access &&
        add->src.sym && add->src.sym_mod == SYM_MOD_LOWORD &&
        mir_user_symbol(add->src.sym) &&
        retain_byte_fill_cursor(mf, body, pre, end, first_access, back, live)) {
        return 1;
    }

    cmp = back->prev;

    if (!add->src.imm || !step || step > 4u ||
        (cmp->op != M65_CPY && (cmp->op != M65_CMP || cmp->width_req != MW_A16)) ||
        (cmp->uses & MR_X)) {
        return 0;
    }

    for (inst = back->next; inst; inst = inst->next) {
        if (((inst->uses | inst_extra_reg_uses(mf, inst)) & MR_X) || inst->op == MP_RAW) {
            return 0;
        }
    }

    // The address arithmetic may set flags that later code still needs
    after_setup = live->reg_out[body->id];

    for (inst = body->last; inst != to_x; inst = inst->prev) {
        uint32_t defs, uses;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block < mf->block_count) {
            after_setup |= live->reg_in[inst->src.label_block];
        }

        inst_liveness_du(mf, inst, &defs, &uses);
        after_setup = (after_setup & ~defs) | uses;
    }

    if (after_setup & (MR_A_ALL | MR_NZ | MR_C | MR_V)) {
        return 0;
    }

    // A constant distance between two wrapping word cursors stays valid as both advance
    for (inst = source; inst != first_access;) {
        MirInst *next = inst->next;

        mir_block_remove(body, inst);
        mir_block_insert_before(pre, end, inst);
        inst = next;
    }

    for (unsigned i = 0; i < step; ++i) {
        mir_block_insert_before(body, cmp, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    }
    return 1;
}


static int clear_loop_index_high_byte(MirFunc *mf, MirBlock *body, const MirLiveInfo *live)
{
    MirInst *byte = body->first;
    MirInst *mask = byte ? byte->next : NULL;
    MirInst *index = mask ? mask->next : NULL;
    MirInst *back;
    MirBlock *pre;
    MirInst *ret, *guard, *initial;
    MirOp compare;

    if (!body->loop_depth || body->pred_count != 2u || !index ||
        byte->op != M65_LDA || byte->width_req != MW_A8 ||
        mask->op != M65_AND || mask->width_req != MW_A16 || mask->mode != AM_IMM ||
        mask->src.kind != MOP_IMM || mask->src.imm != 255 ||
        (index->op != M65_TAX && index->op != M65_TAY) || index->width_req != MW_A16 ||
        !mf->ir_func || mf->ir_func->ret_type != IR_VOID ||
        (live->reg_in[body->id] & MR_C)) {
        return 0;
    }

    if (body->preds[0] != body->id && body->preds[1] != body->id) {
        return 0;
    }

    pre = mf->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];
    ret = pre->last;
    guard = ret ? ret->prev : NULL;
    initial = guard ? guard->prev : NULL;

    if (!initial || (initial->op != M65_TXA && initial->op != M65_TYA) ||
        initial->width_req != MW_A16 || guard->op != M65_BNE ||
        guard->src.kind != MOP_LABEL || guard->src.label_block != body->id ||
        (ret->op != M65_RTS && ret->op != M65_RTL) ||
        has_branch_before(pre, guard, body->id)) {
        return 0;
    }

    for (back = index->next; back && !mir_op_is_branch(back->op); back = back->next) {
        uint32_t defs, uses;

        inst_liveness_du(mf, back, &defs, &uses);

        if ((defs & MR_A_HI) || mir_op_is_terminator(back->op) || back->op == MP_RAW ||
            back->op == M65_MVN || back->op == MP_CALL || back->op == M65_JSR || back->op == M65_JSL) {
            return 0;
        }
    }

    if (!back || back->op != M65_BNE || back->src.kind != MOP_LABEL ||
        back->src.label_block != body->id) {
        return 0;
    }

    // The byte loads preserve the zero high byte from loop entry
    compare = initial->op == M65_TXA ? M65_CPX : M65_CPY;
    initial->op = M65_LDA;
    initial->mode = AM_IMM;
    initial->src = mop_imm(0);
    mir_inst_compute_effects(initial);
    mir_block_insert_before(pre, guard, mir_inst_create(mf, compare, AM_IMM, MW_ANY, mop_imm(0)));
    mir_block_remove(body, mask);
    index->width_req = MW_A8;
    mir_inst_compute_effects(index);
    return 1;
}


static void delay_scan_byte_setup(MirFunc *mf, MirBlock *pre, MirInst *pointer_save)
{
    MirBlock *entry;
    MirInst *ret, *branch, *compare, *save, *load;
    MirInst *address = pre->first;
    MirInst *base = address ? address->next : NULL;
    const MirInst *scan;
    uint32_t saved_byte;

    if (!mf->ir_func || mf->ir_func->ret_type != IR_VOID || pre->pred_count != 1u ||
        !address || address->op != M65_TXA || address->width_req != MW_A16 ||
        !base || base->op != M65_ADC || base->mode != AM_IMM || base->next != pointer_save) {
        return;
    }

    entry = mf->blocks[pre->preds[0]];
    ret = entry->last;
    branch = ret ? ret->prev : NULL;
    compare = branch ? branch->prev : NULL;
    save = compare ? compare->prev : NULL;
    load = save ? save->prev : NULL;

    if (!load || load->op != M65_LDA || load->mode != AM_ABS || may_write_private_word(load) ||
        load->is_volatile || load->width_req != MW_A8 || save->op != M65_STA ||
        save->mode != AM_DP || save->src.kind != MOP_DP_SLOT || save->is_volatile ||
        save->width_req != MW_A8 || compare->op != M65_CPX ||
        branch->op != M65_BCC || branch->src.kind != MOP_LABEL || branch->src.label_block != pre->id ||
        (ret->op != M65_RTS && ret->op != M65_RTL)) {
        return;
    }

    saved_byte = mir_dp_access_mask(&save->src, 1u);

    if (!saved_byte || ((compare->uses | pointer_save->defs) & saved_byte)) {
        return;
    }

    for (scan = entry->first; scan != load; scan = scan->next) {
        if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) || scan->op == MP_RAW) {
            return;
        }
    }

    // A scan with no entries never needs the cached byte
    mir_block_remove(entry, load);
    mir_block_remove(entry, save);
    mir_block_insert_after(pre, pointer_save, load);
    mir_block_insert_after(pre, load, save);
}

static int retain_guarded_scan_cursor(MirFunc *mf, MirBlock *latch, MirBlock *head,
                                      MirInst *counter, MirInst *step, MirInst *load, MirInst *cmp,
                                      MirInst *back, const MirLiveInfo *live, const uint8_t *pinned)
{
    MirInst *read = head->first;
    MirInst *test = read ? read->next : NULL;
    MirInst *skip = test ? test->next : NULL;
    MirBlock *pre;
    MirInst *init;
    MirInst *cold_end;
    const MirInst *scan;
    uint32_t slot = mir_dp_access_mask(&step->src, 2u);
    uint32_t count_slot = mir_dp_access_mask(&load->src, 2u);
    uint32_t i;
    int keep_count;
    int take_count_from_x;

    if (!slot || (cmp->uses & slot) || pinned[head->id] || head->pred_count != 2u ||
        !read || read->op != M65_LDA || read->mode != AM_IND_DP ||
        read->is_volatile || !opnd_equal(&read->src, &step->src) ||
        !test || test->op != M65_CMP || test->width_req != MW_A8 || test->mode != AM_DP ||
        (test->uses & slot) || !skip || skip->op != M65_BNE || skip->src.kind != MOP_LABEL ||
        skip->src.label_block != latch->id || !skip->next ||
        ((live->reg_in[head->id] | live->reg_out[latch->id]) & MR_Y) ||
        (live->reg_in[head->id] & MR_NZ)) {
        return 0;
    }

    pre = mf->blocks[head->preds[head->preds[0] == latch->id ? 1u : 0u]];

    if (pre == head || pre == latch || pre->succ_count != 1u) {
        return 0;
    }

    init = pre->last;

    if (init && init->op == M65_BRA) {
        init = init->prev;
    }

    if (!is_private_word(init) || init->op != M65_STA || !opnd_equal(&init->src, &step->src)) {
        return 0;
    }

    take_count_from_x = count_slot && !pinned[pre->id] && pre->pred_count == 1u &&
                        !(live->reg_in[pre->id] & (MR_NZ | MR_Y)) &&
                        cursor_already_in_x(mf->blocks[pre->preds[0]], pre, load, count_slot);

    for (scan = pre->first; scan != init; scan = scan->next) {
        if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) || scan->op == MP_RAW) {
            return 0;
        }

        take_count_from_x &= !((scan->uses | inst_all_reg_defs(scan)) & MR_Y);
    }

    cold_end = head->last;

    if (cold_end->op == M65_BRA) {
        if (cold_end->src.kind != MOP_LABEL || cold_end->src.label_block != latch->id || cold_end == skip->next) {
            return 0;
        }
    } else {
        if (head->id + 1u != latch->id) {
            return 0;
        }

        cold_end = NULL;
    }

    for (scan = skip->next; scan != cold_end; scan = scan->next) {
        if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) ||
            scan->op == MP_RAW || scan->op == MP_CALL || scan->op == M65_JSR ||
            scan->op == M65_JSL || scan->op == MP_MVN || scan->stack_delta) {
            return 0;
        }
    }

    keep_count = count_slot && !((test->uses | cmp->uses) & count_slot);

    for (scan = back->next; scan; scan = scan->next) {
        if ((scan->uses & (slot | MR_Y)) || scan->op == MP_RAW) {
            return 0;
        }

        keep_count &= !(scan->uses & count_slot);
    }

    for (i = 0; i < latch->succ_count; ++i) {
        uint32_t next = latch->succs[i];

        if (next != head->id) {
            if (live->reg_in[next] & slot) {
                return 0;
            }

            keep_count &= !(live->reg_in[next] & count_slot);
        }
    }

    // Keep the group pointer in X on skipped entries and keep its old slot on the patch path
    MirInst *initial_x = mir_inst_create(mf, M65_TAX, AM_IMP, MW_A16, mop_none());
    MirInst *save_x = mir_inst_create(mf, M65_STX, AM_DP, MW_ANY, step->src);

    if (!pinned[pre->id]) {
        delay_scan_byte_setup(mf, pre, init);
    }

    mir_block_insert_after(pre, init, initial_x);
    mir_block_insert_after(head, skip, save_x);
    mir_block_insert_before(head, cold_end, mir_inst_create(mf, M65_LDX, AM_DP, MW_ANY, step->src));
    read->mode = AM_ABS_X;
    read->src = mop_sym("$0000", 0, 0, 0);
    mir_inst_compute_effects(read);

    mir_block_remove(latch, counter);
    step->op = M65_INX;
    step->mode = AM_IMP;
    step->width_req = MW_ANY;
    step->src = mop_none();
    mir_inst_compute_effects(step);

    // The patch path needs the old count slot and can overwrite Y
    mir_block_insert_before(latch, cmp, mir_inst_create(mf, M65_INY, AM_IMP, MW_ANY, mop_none()));

    if (keep_count) {
        if (take_count_from_x) {
            mir_block_insert_before(pre, pre->first, mir_inst_create(mf, M65_TXY, AM_IMP, MW_ANY, mop_none()));
        } else {
            mir_block_insert_after(pre, initial_x, mir_inst_create(mf, M65_LDY, AM_DP, MW_ANY, load->src));
        }

        mir_block_insert_after(head, save_x, mir_inst_create(mf, M65_STY, AM_DP, MW_ANY, load->src));
        mir_block_insert_before(head, cold_end, mir_inst_create(mf, M65_LDY, AM_DP, MW_ANY, load->src));
        mir_block_remove(latch, load);
    } else {
        load->op = M65_LDY;
        load->width_req = MW_ANY;
        mir_inst_compute_effects(load);
        mir_block_insert_before(latch, cmp, mir_inst_create(mf, M65_STY, AM_DP, MW_ANY, load->src));
    }

    cmp->op = M65_CPY;
    cmp->width_req = MW_ANY;
    mir_inst_compute_effects(cmp);
    return 1;
}


static int step_two_scratch_indices(MirFunc *mf, MirBlock *latch, MirBlock *head,
                                    MirInst *branch, MirInst *cmp, MirInst *load,
                                    const MirLiveInfo *live, const uint8_t *pinned)
{
    MirInst *other = load->prev;
    MirInst *counter = other ? other->prev : NULL;
    const MirInst *tail;
    MirOpnd other_slot;
    uint32_t changed_regs = MR_A_ALL | MR_X;

    if (latch == head || !head->first || head->first->width_req != MW_A8 ||
        !is_private_word(counter) || counter->op != M65_INC || !is_private_word(other) ||
        other->op != M65_INC || !opnd_equal(&counter->src, &load->src) ||
        counter->src.dp_addr == other->src.dp_addr || (counter->src.dp_addr & 1u) ||
        (other->src.dp_addr & 1u) ||
        ((live->reg_in[head->id] | live->reg_out[latch->id]) & changed_regs)) {
        return 0;
    }

    for (tail = branch->next; tail; tail = tail->next) {
        uint32_t defs, uses;

        inst_liveness_du(mf, tail, &defs, &uses);

        if ((uses & changed_regs) || tail->op == MP_RAW) {
            return 0;
        }

        changed_regs &= ~defs;
    }

    if (retain_guarded_scan_cursor(mf, latch, head, counter, other, load, cmp, branch, live, pinned)) {
        return 1;
    }

    other_slot = other->src;

    // Index instructions can update word counters without taking A out of byte mode
    counter->op = M65_LDX;
    counter->src = other_slot;
    counter->width_req = MW_ANY;
    mir_inst_compute_effects(counter);
    mir_block_insert_before(latch, other, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    other->op = M65_STX;
    other->width_req = MW_ANY;
    mir_inst_compute_effects(other);
    load->op = M65_LDX;
    load->width_req = MW_ANY;
    mir_inst_compute_effects(load);
    mir_block_insert_before(latch, cmp, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(latch, cmp, mir_inst_create(mf, M65_STX, AM_DP, MW_ANY, load->src));
    cmp->op = M65_CPX;
    cmp->width_req = MW_ANY;
    mir_inst_compute_effects(cmp);
    return 1;
}

// In a split header only the fallthrough path enters the loop body
static void rewrite_counter_loads(MirFunc *mf, MirBlock *block, MirInst *header_branch, uint8_t slot)
{
    MirInst *first = header_branch ? header_branch->next : block->first;
    MirInst *restore = NULL;

    for (MirInst *inst = first; inst; inst = inst->next) {
        if ((inst->defs | inst->clobbers) & MR_X) {
            MirInst *save = mir_inst_create(mf, M65_PHX, AM_IMP, MW_ANY, mop_none());

            restore = mir_inst_create(mf, M65_PLX, AM_IMP, MW_ANY, mop_none());
            mir_block_insert_before(block, first, save);
            break;
        }
    }

    // If the body needs X for something else, the counter lives at 1,S
    for (MirInst *inst = first; inst; inst = inst->next) {
        if (inst->op != M65_LDA || inst->mode != AM_DP ||
            inst->src.kind != MOP_DP_SLOT || inst->src.dp_addr != slot) {
            continue;
        }

        if (restore) {
            inst->mode = AM_STACK;
            inst->src = mop_imm(1);
        } else {
            inst->op = M65_TXA;
            inst->mode = AM_IMP;
            inst->src = mop_none();
        }

        mir_inst_compute_effects(inst);
    }

    if (!restore)
        return;

    if (!header_branch && mir_op_is_branch(block->last->op))
        mir_block_insert_before(block, block->last, restore);
    else
        mir_block_append(block, restore);
}


static int promote_dp_loop_counter_to_x(MirFunc *mf, int retain_cursors)
{
    MirLiveInfo li;
    uint32_t li_bid;
    uint8_t *pinned;
    int promoted_any = 0;

    if (mf->block_count < 2u || mf->is_interrupt) {
        return 0;
    }

    pinned = calloc(mf->block_count, sizeof *pinned);

    if (!pinned) {
        fputs("zicc: out of memory checking loop cursor entries\n", stderr);
        exit(EXIT_FAILURE);
    }

    mark_pinned_blocks(mf, pinned);
    compute_liveness(mf, &li);

    for (li_bid = 1u; li_bid < mf->block_count; ++li_bid) {
        MirBlock *latch = mf->blocks[li_bid];
        MirInst *br = latch->last;
        MirInst *cmp;
        MirInst *lda;
        MirInst *inc_i;
        uint32_t hdr_id;
        MirBlock *hdr;
        uint8_t dp_addr;
        uint32_t dp_bit;
        uint32_t bi;
        int ok = 1;
        MirInst *hdr_ldx = NULL;
        MirInst *hdr_split_br = NULL;

        if (retain_cursors && !pinned[li_bid] &&
            (retain_offset_loop_index(mf, latch, &li, pinned) ||
             clear_loop_index_high_byte(mf, latch, &li) ||
             retain_stream_cursor(mf, latch, &li) || retain_loop_accumulator(mf, latch, &li))) {
            promoted_any = 1;
            break;
        }

        // Allow latch to end with bcc/bne hdr followed by bra/rts/rtl (after cfg cleanup)
        while (br && (br->op == M65_RTS || br->op == M65_RTL || br->op == M65_BRA ||
                      br->op == M65_PLY || br->op == M65_PLX)) {
            br = br->prev;
        }

        if (!br || (br->op != M65_BCC && br->op != M65_BNE) ||
            br->src.kind != MOP_LABEL || br->src.label_block > li_bid) {
            continue;
        }

        hdr_id = br->src.label_block;
        hdr = mf->blocks[hdr_id];

        // Match latch tail: inc z:D; [iny/dey*]; lda z:D; cmp bound; bcc/bne hdr
        cmp = br->prev;

        if (!cmp || cmp->op != M65_CMP || cmp->is_volatile || cmp->width_req != MW_A16 ||
            (cmp->mode != AM_DP && cmp->mode != AM_ABS && cmp->mode != AM_IMM)) {
            continue;
        }

        lda = cmp->prev;

        if (!lda || lda->op != M65_LDA || lda->is_volatile || lda->width_req != MW_A16 ||
            lda->mode != AM_DP || lda->src.kind != MOP_DP_SLOT ||
            lda->src.dp_addr < 2u || lda->src.dp_addr >= 34u) {
            continue;
        }

        if (retain_cursors && !pinned[li_bid] &&
            step_two_scratch_indices(mf, latch, hdr, br, cmp, lda, &li, pinned)) {
            promoted_any = 1;
            break;
        }

        dp_addr = lda->src.dp_addr;
        dp_bit = mir_dp_bit((dp_addr - 2u) / 2u);

        inc_i = lda->prev;

        while (inc_i && (inc_i->op == M65_INY || inc_i->op == M65_DEY)) {
            inc_i = inc_i->prev;
        }

        if (!inc_i || inc_i->op != M65_INC || inc_i->is_volatile || inc_i->width_req != MW_A16 ||
            inc_i->mode != AM_DP || inc_i->src.kind != MOP_DP_SLOT ||
            inc_i->src.dp_addr != dp_addr || (hdr_id != li_bid && inc_i->prev != NULL)) {
            continue;
        }

        // Compare operand must not alias z:D itself
        if (cmp->mode == AM_DP && cmp->src.kind == MOP_DP_SLOT && cmp->src.dp_addr == dp_addr) {
            continue;
        }

        if (hdr_id == li_bid) {
            if (retain_cursors && !pinned[hdr_id] && retain_indirect_cursor(mf, hdr, br, inc_i, lda, cmp, dp_bit, &li)) {
                promoted_any = 1;
                break;
            }

            continue;
        }

        // Header must start with ldx z:D
        if (!hdr->first || hdr->first->op != M65_LDX || hdr->first->mode != AM_DP ||
            hdr->first->src.kind != MOP_DP_SLOT || hdr->first->src.dp_addr != dp_addr) {
            continue;
        }

        hdr_ldx = hdr->first;

        // Require simple single-entry loop interval [hdr_id .. li_bid]
        if (hdr->pred_count != 2u) {
            continue;
        }

        {
            uint32_t pre_id = (hdr->preds[0] == li_bid) ? hdr->preds[1] : hdr->preds[0];

            if (pre_id >= hdr_id) {
                continue;
            }
        }

        // Verify z:D is dead after latch's backedge branch
        if (li.reg_out[li_bid] & dp_bit) {
            continue;
        }

        {
            const MirInst *tail_mi;

            for (tail_mi = br->next; tail_mi; tail_mi = tail_mi->next) {
                if ((tail_mi->uses & dp_bit) ||
                    (tail_mi->src.kind == MOP_DP_SLOT && tail_mi->src.dp_addr == dp_addr)) {
                    ok = 0;
                    break;
                }
            }
        }

        if (!ok) {
            continue;
        }

        // Verify no external branches into (hdr_id .. li_bid] and check inner blocks
        for (bi = hdr_id; bi <= li_bid && ok; ++bi) {
            MirBlock *b = mf->blocks[bi];
            MirInst *mi;
            uint32_t pi;

            if (bi > hdr_id) {
                for (pi = 0; pi < b->pred_count; ++pi) {
                    if (b->preds[pi] < hdr_id || b->preds[pi] > li_bid) {
                        ok = 0;
                        break;
                    }
                }
            }

            if (!ok) {
                break;
            }

            if (bi == hdr_id) {
                // Header may have a merged cold body after `bne/beq latch` when hdr_id+1 == li_bid
                int in_cold = 0;

                for (mi = hdr_ldx->next; mi; mi = mi->next) {
                    if (mi->op == MP_CALL || mi->op == MP_TAILCALL || mi->op == M65_JSR ||
                        mi->op == M65_JSL || mi->op == MP_RAW || mi->op == MP_MVN) {
                        ok = 0;
                        break;
                    }

                    if (!in_cold) {
                        if (hdr_id + 1u == li_bid && mi->next &&
                            (mi->op == M65_BNE || mi->op == M65_BEQ ||
                             mi->op == M65_BCC || mi->op == M65_BCS) &&
                            mi->src.kind == MOP_LABEL && mi->src.label_block == li_bid) {
                            hdr_split_br = mi;
                            in_cold = 1;
                            continue;
                        }

                        if ((mi->defs | mi->clobbers) & (MR_X | dp_bit)) {
                            ok = 0;
                            break;
                        }

                        if (mi->src.kind == MOP_DP_SLOT && mi->src.dp_addr == dp_addr) {
                            ok = 0;
                            break;
                        }
                    } else {
                        if (mir_op_is_branch(mi->op) || mir_op_is_terminator(mi->op) ||
                            mi->stack_delta != 0 || mi->mode == AM_STACK ||
                            mi->src.kind == MOP_STACK_SLOT ||
                            ((mi->defs | mi->clobbers) & dp_bit)) {
                            ok = 0;
                            break;
                        }

                        if (mi->src.kind == MOP_DP_SLOT && mi->src.dp_addr == dp_addr &&
                            !(mi->op == M65_LDA && mi->mode == AM_DP)) {
                            ok = 0;
                            break;
                        }
                    }
                }

                for (pi = 0; pi < b->succ_count; ++pi) {
                    if (b->succs[pi] <= hdr_id || b->succs[pi] > li_bid) {
                        ok = 0;
                        break;
                    }
                }
            } else if (bi < li_bid) {
                // Inner body block (e.g. cold if_then): must flow directly to latch, no calls/stack
                if (b->pred_count != 1u || b->preds[0] != hdr_id ||
                    b->succ_count != 1u || b->succs[0] != li_bid) {
                    ok = 0;
                    break;
                }

                for (mi = b->first; mi; mi = mi->next) {
                    if (mi->op == MP_CALL || mi->op == MP_TAILCALL || mi->op == M65_JSR ||
                        mi->op == M65_JSL || mi->op == MP_RAW || mi->op == MP_MVN ||
                        mi->stack_delta != 0 || mi->mode == AM_STACK ||
                        mi->src.kind == MOP_STACK_SLOT ||
                        ((mi->defs | mi->clobbers) & dp_bit)) {
                        ok = 0;
                        break;
                    }

                    // Any read of z:D inside inner block must be a simple LDA (rewritten to 1,s)
                    if (mi->src.kind == MOP_DP_SLOT && mi->src.dp_addr == dp_addr &&
                        !(mi->op == M65_LDA && mi->mode == AM_DP)) {
                        ok = 0;
                        break;
                    }
                }
            }
        }

        if (!ok) {
            continue;
        }

        // Apply promotion: load X on preheader entry, wrap cold inner body in phx/plx, inx+cpx latch
        {
            uint32_t pre_id = (hdr->preds[0] == li_bid) ? hdr->preds[1] : hdr->preds[0];
            MirBlock *pre = mf->blocks[pre_id];
            MirInst *pre_ldx = mir_inst_create(mf, M65_LDX, AM_DP, MW_ANY, mop_dp(dp_addr));

            if (pre->last && (mir_op_is_branch(pre->last->op) || mir_op_is_terminator(pre->last->op))) {
                int pre_branches_hdr = 0;
                MirInst *pmi;

                for (pmi = pre->first; pmi; pmi = pmi->next) {
                    if (mir_op_is_branch(pmi->op) && pmi->src.kind == MOP_LABEL &&
                        pmi->src.label_block == hdr_id) {
                        pre_branches_hdr = 1;
                        break;
                    }
                }

                if (pre->last->op == M65_BRA && pre->last->src.label_block == hdr_id) {
                    mir_block_insert_before(pre, pre->last, pre_ldx);
                } else if (pre_id + 1u == hdr_id && !mir_op_is_terminator(pre->last->op) &&
                           !pre_branches_hdr) {
                    mir_block_append(pre, pre_ldx);
                } else {
                    MirBlock *edge = mir_func_add_block(mf, "lp_x_pre");
                    MirInst *ebr = mir_inst_create(mf, M65_BRA, AM_REL, MW_ANY, mop_label(hdr_id));

                    mir_block_append(edge, pre_ldx);
                    mir_block_append(edge, ebr);

                    for (pmi = pre->first; pmi; pmi = pmi->next) {
                        if (mir_op_is_branch(pmi->op) && pmi->src.kind == MOP_LABEL &&
                            pmi->src.label_block == hdr_id) {
                            pmi->src.label_block = edge->id;
                        }
                    }
                }
            } else {
                mir_block_append(pre, pre_ldx);
            }
        }

        mir_block_remove(hdr, hdr_ldx);

        if (hdr_split_br)
            rewrite_counter_loads(mf, hdr, hdr_split_br, dp_addr);

        for (bi = hdr_id + 1u; bi < li_bid; ++bi) {
            rewrite_counter_loads(mf, mf->blocks[bi], NULL, dp_addr);
        }

        // Rewrite latch: inc z:D -> inx, delete lda z:D, cmp bound -> cpx bound
        inc_i->op = M65_INX;
        inc_i->mode = AM_IMP;
        inc_i->width_req = MW_ANY;
        inc_i->src = mop_none();
        mir_inst_compute_effects(inc_i);

        mir_block_remove(latch, lda);

        cmp->op = M65_CPX;
        cmp->width_req = MW_ANY;
        mir_inst_compute_effects(cmp);

        promoted_any = 1;
        break;
    }

    free_liveness(&li);
    free(pinned);

    if (promoted_any) {
        mir_func_rebuild_cfg(mf);
    }

    return promoted_any;
}

static void sink_staged_compare_operands(MirFunc *mf, MirBlock *block, MirInst *branch,
                                         const MirLiveInfo *li, const uint8_t *pinned)
{
    MirInst *cmp = branch->prev;
    MirInst *save_left = cmp ? cmp->prev : NULL;
    MirInst *left = save_left ? save_left->prev : NULL;
    MirInst *save_right = left ? left->prev : NULL;
    MirInst *right = save_right ? save_right->prev : NULL;
    MirBlock *arm;
    MirInst *anchor;
    uint64_t bytes;
    uint32_t target, other = UINT32_MAX;

    if (!block->succ_count || block->succ_count > 2u || !is_cond_branch(branch->op) ||
        branch->src.kind != MOP_LABEL || !is_private_word(cmp) || cmp->op != M65_CMP ||
        !is_private_word(save_left) || save_left->op != M65_STA ||
        !is_private_word(save_right) || save_right->op != M65_STA ||
        !opnd_equal(&cmp->src, &save_right->src) || opnd_equal(&save_left->src, &save_right->src) ||
        !right || right->op != M65_LDA || right->mode != AM_ABS || right->src.kind != MOP_SYM ||
        right->width_req != MW_A16 || right->is_volatile ||
        left->op != M65_LDA || left->mode != AM_ABS || left->src.kind != MOP_SYM ||
        left->width_req != MW_A16 || left->is_volatile) {
        return;
    }

    target = branch->src.label_block;
    if (block->succ_count == 2u) {
        other = block->succs[block->succs[0] == target ? 1u : 0u];
    } else if (block->succs[0] != target || !branch->next ||
               (block->last->op != M65_RTS && block->last->op != M65_RTL)) {
        return;
    }

    bytes = dp_operand_bytes(&save_left->src, 2u) | dp_operand_bytes(&save_right->src, 2u);
    if (!(li->dp_in[target] & bytes) || (other != UINT32_MAX && (li->dp_in[other] & bytes))) {
        return;
    }

    for (const MirInst *inst = branch->next; inst; inst = inst->next) {
        if ((inst->uses & MR_ALL_DP) || inst->op == MP_RAW ||
            (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
             inst->src.label_block != other)) {
            return;
        }
    }

    arm = mf->blocks[target];
    if (arm == block || pinned[arm->id] || arm->pred_count != 1u ||
        (li->reg_in[arm->id] & MR_NZ) || has_branch_before(block, right, arm->id)) {
        return;
    }

    // Compare memory directly, then save the operands only on the arm that uses them
    anchor = arm->first;
    cmp->mode = right->mode;
    cmp->src = right->src;
    mir_inst_compute_effects(cmp);
    mir_block_remove(block, save_left);
    mir_block_remove(block, right);
    mir_block_remove(block, save_right);
    mir_block_insert_before(arm, anchor, save_left);
    mir_block_insert_before(arm, anchor, right);
    mir_block_insert_before(arm, anchor, save_right);
    if (li->reg_in[arm->id] & MR_A) {
        MirInst *restore = mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, save_left->src);

        mir_block_insert_before(arm, anchor, restore);
    }
}

// Save a scratch word on the arm that reads it, after the comparison
static void sink_guarded_dp_stores(MirFunc *mf)
{
    MirLiveInfo li;
    uint8_t *pinned = calloc(mf->block_count, sizeof *pinned);
    uint32_t bi;
    uint32_t whole_words = MR_ALL_DP;

    if (!pinned) {
        fputs("zicc: out of memory in sink_guarded_dp_stores\n", stderr);
        exit(EXIT_FAILURE);
    }

    mark_pinned_blocks(mf, pinned);
    compute_liveness(mf, &li);

    // Word liveness cannot prove that a partial write kills both bytes
    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t address = inst->src.dp_addr;

            if (inst->src.kind != MOP_DP_SLOT) {
                continue;
            }

            if (inst->mode == AM_DP_X || inst->mode == AM_DP_Y) {
                whole_words = 0u;
            } else if ((address & 1u) && address <= 33u) {
                whole_words &= ~(mir_dp_bit(address / 2u) | mir_dp_bit(address / 2u - 1u));
            } else if (inst->width_req == MW_A8) {
                whole_words &= ~inst->defs;
            }
        }
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *cmp = b->last;
        MirInst *scan;
        uint32_t first;
        uint32_t second;
        uint32_t untouched_slots;
        uint32_t unchanged_index = MR_X | MR_Y;
        MirOp saved_from = M65_STA;

        // A taken branch can skip an accumulator save when its destination never reads it
        for (MirInst *branch = b->first; branch; branch = branch->next) {
            MirInst *compare = branch->prev;
            MirInst *save = compare ? compare->prev : NULL;

            sink_staged_compare_operands(mf, b, branch, &li, pinned);
            if (is_cond_branch(branch->op) && is_private_word(save) && save->op == M65_STA &&
                compare->op == M65_CMP && compare->width_req == MW_A16 &&
                (compare->mode == AM_IMM ||
                 (is_private_word(compare) && !opnd_equal(&save->src, &compare->src)))) {
                uint64_t bytes = dp_operand_bytes(&save->src, 2u);
                MirInst *last_guard = NULL;

                // Every skipped edge must leave both bytes of the saved word dead
                for (MirInst *guard = branch; guard && is_cond_branch(guard->op); guard = guard->next) {
                    if (guard->src.kind != MOP_LABEL || guard->src.label_block >= mf->block_count ||
                        guard->width_req != MW_ANY || (li.dp_in[guard->src.label_block] & bytes)) {
                        last_guard = NULL;
                        break;
                    }

                    last_guard = guard;
                }

                if (last_guard) {
                    mir_block_remove(b, save);
                    mir_block_insert_after(b, last_guard, save);
                }
            }
        }

        cmp = b->last;

        if (b->succ_count != 2u) {
            continue;
        }

        while (cmp && mir_op_is_branch(cmp->op) && cmp->src.kind == MOP_LABEL) {
            cmp = cmp->prev;
        }

        if (!cmp || (cmp->op != M65_CMP && cmp->op != M65_CPX && cmp->op != M65_CPY) ||
            !cmp->next) {
            continue;
        }

        first = b->succs[0];
        second = b->succs[1];
        untouched_slots = whole_words & (li.reg_in[first] ^ li.reg_in[second]) & ~cmp->uses;
        scan = cmp->prev;

        while (scan && untouched_slots && (saved_from != M65_NOP || unchanged_index)) {
            MirInst *prev = scan->prev;
            uint32_t defs = scan->defs | scan->clobbers;
            uint32_t slot = scan->defs & untouched_slots;

            // Stop at control flow, stack manipulation or an unknown memory barrier
            if (scan->is_volatile ||
                !(scan->op <= M65_TYX || (scan->op >= M65_ADC && scan->op <= M65_SEC))) {
                break;
            }

            if (scan->op == M65_STA && saved_from != M65_NOP && slot &&
                scan->mode == AM_DP && scan->width_req == MW_A16 &&
                scan->src.kind == MOP_DP_SLOT) {
                MirBlock *arm = mf->blocks[(li.reg_in[first] & slot) ? first : second];

                if (arm != b && !pinned[arm->id] && arm->pred_count == 1u &&
                    !has_branch_before(b, scan, arm->id)) {
                    mir_block_remove(b, scan);
                    scan->op = saved_from;

                    if (saved_from != M65_STA) {
                        scan->width_req = MW_ANY;
                    }

                    mir_inst_compute_effects(scan);
                    mir_block_insert_before(arm, arm->first, scan);
                }
            }

            // A transfer can keep the old accumulator available in an untouched index
            if (defs & MR_A) {
                saved_from = M65_NOP;
            }

            if (scan->width_req == MW_A16 && scan->op == M65_TAX && (unchanged_index & MR_X)) {
                saved_from = M65_STX;
            } else if (scan->width_req == MW_A16 && scan->op == M65_TAY && (unchanged_index & MR_Y)) {
                saved_from = M65_STY;
            }

            unchanged_index &= ~defs;
            untouched_slots &= ~(scan->uses | defs);
            scan = prev;
        }
    }

    free_liveness(&li);
    free(pinned);
}

// A taken guard can publish the compared word from A without sending it through scratch
static void forward_compared_word_to_return(MirFunc *mf)
{
    uint32_t count = mf->block_count;
    MirBlock *exit = mf->blocks[count - 1u];
    MirInst *reload = exit->first;
    MirInst *publish = reload ? reload->next : NULL;
    MirInst *ret = exit->last;

    if (mf->is_interrupt || mf->frame_bytes || exit->pred_count < 2u ||
        !is_private_word(reload) || reload->op != M65_LDA ||
        !publish || publish->next != ret || publish->op != M65_STA || publish->is_volatile ||
        publish->mode != AM_ABS || publish->width_req != MW_A16 || publish->src.kind != MOP_SYM ||
        !mir_user_symbol(publish->src.sym) || (ret->op != M65_RTS && ret->op != M65_RTL)) {
        return;
    }

    for (uint32_t bi = 0; bi + 1u < count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        if (block->loop_depth) {
            continue;
        }

        for (MirInst *guard = block->first; guard; guard = guard->next) {
            MirInst *cmp = guard->prev;
            MirInst *save = cmp ? cmp->prev : NULL;
            MirInst *next = guard->next;
            MirBlock *fast, *unchanged;

            if (guard->op != M65_BCS || guard->src.kind != MOP_LABEL ||
                guard->src.label_block != exit->id || !cmp || cmp->op != M65_CMP || cmp->is_volatile ||
                cmp->mode != AM_ABS || cmp->width_req != MW_A16 || !opnd_equal(&cmp->src, &publish->src) ||
                !is_private_word(save) || save->op != M65_STA || !opnd_equal(&save->src, &reload->src)) {
                continue;
            }

            fast = mir_func_add_block(mf, "publish_return");
            // When the comparison found the same word, publishing it again does nothing
            unchanged = mir_func_add_block(mf, "same_word_return");

            mir_emit(mf, fast, M65_STA, AM_ABS, MW_A16, publish->src);
            mir_emit(mf, unchanged, ret->op, ret->mode, ret->width_req, ret->src);
            mir_block_insert_before(block, guard,
                mir_inst_create(mf, M65_BEQ, AM_REL, MW_ANY, mop_label(unchanged->id)));
            guard->src.label_block = fast->id;

            // The other path still needs the original word once it reuses A
            mir_block_remove(block, save);
            mir_block_insert_after(block, guard, save);

            if (next && next->op == M65_LDX && next->mode == AM_DP && !next->is_volatile &&
                opnd_equal(&next->src, &save->src)) {
                next->op = M65_TAX;
                next->mode = AM_IMP;
                next->width_req = MW_A16;
                next->src = mop_none();
                mir_inst_compute_effects(next);
            }

            mir_func_rebuild_cfg(mf);
            return;
        }
    }
}

// The not-taken carry branch lets ADC add a negated word without clearing carry
static int negation_use(const MirInst *inst, uint8_t address)
{
    const MirInst *set = inst->prev;
    const MirInst *load = set ? set->prev : NULL;

    return inst->op == M65_SBC && inst->mode == AM_DP && inst->width_req == MW_A16 &&
           !inst->is_volatile && inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr == address &&
           inst->next && inst->next->op == M65_CMP && set && set->op == M65_SEC &&
           load && load->op == M65_LDA && load->prev && load->prev->op == M65_BCS;
}

static void hoist_scratch_negation(MirFunc *mf, MirInst *save)
{
    MirBlock *entry = mf->blocks[0];
    uint8_t address = save->src.dp_addr;
    uint64_t bytes = dp_operand_bytes(&save->src, 2u);
    uint32_t at_save = 0;
    unsigned sites = 0;
    int keep_original = 0;
    MirLiveInfo info;
    uint8_t destination = address;
    MirInst *pos = save;
    uint32_t bi;

    // Most functions have no pair of eligible subtractions
    for (bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            sites += negation_use(inst, address);
        }
    }

    if (sites < 2u) {
        return;
    }

    compute_liveness(mf, &info);

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        uint32_t live = info.reg_out[bi];
        int later_site = 0;

        for (MirInst *inst = block->last; inst; inst = inst->prev) {
            uint32_t defs, uses;
            uint64_t dp_defs, dp_uses;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= info.reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &info, inst, &live, NULL, NULL);
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            dp_liveness_bytes(inst, defs, uses, &dp_defs, &dp_uses);

            if (inst == save) {
                at_save = live;
            } else if (inst->op == MP_CALL || inst->op == M65_JSR || inst->op == M65_JSL) {
                // A final call can use the original word but cannot reach another subtraction
                if (later_site || block->succ_count) {
                    goto done;
                }

                keep_original |= (dp_uses & bytes) != 0;
            } else if (inst->op == MP_RAW || inst->mode == AM_DP_X || inst->mode == AM_DP_Y ||
                       (dp_defs & bytes)) {
                goto done;
            } else if (negation_use(inst, address)) {
                // Subtracting the most negative word can give ADC a different overflow flag
                if (live & MR_V) {
                    goto done;
                }

                later_site = 1;
            } else if (dp_uses & bytes) {
                keep_original = 1;
            }

            live = (live & ~defs) | uses;
        }
    }

    if (at_save & MR_NZ) {
        goto done;
    }

    if (keep_original || (at_save & MR_A_ALL)) {
        unsigned slot;

        for (slot = 0; slot < 16u; ++slot) {
            if (!(mf->dp_used_mask & (1u << slot))) {
                break;
            }
        }

        if (slot == 16u) {
            goto done;
        }

        mf->dp_used_mask |= 1u << slot;
        destination = (uint8_t)(2u + 2u * slot);
        pos = save->next;
    }

    mir_block_insert_before(entry, pos, mir_inst_create(mf, M65_EOR, AM_IMM, MW_A16, mop_imm(0xFFFF)));
    mir_block_insert_before(entry, pos, mir_inst_create(mf, M65_INC, AM_ACC, MW_A16, mop_none()));

    if (destination != address) {
        mir_block_insert_before(entry, pos, mir_inst_create(mf, M65_STA, AM_DP, MW_A16, mop_dp(destination)));

        if (at_save & MR_A_ALL) {
            mir_block_insert_before(entry, pos, mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, mop_dp(address)));
        }
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        for (MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (negation_use(inst, address)) {
                mir_block_remove(mf->blocks[bi], inst->prev);
                inst->op = M65_ADC;
                inst->src = mop_dp(destination);
                mir_inst_compute_effects(inst);
            }
        }
    }

done:
    free_liveness(&info);
}

static void hoist_scratch_negations(MirFunc *mf)
{
    MirInst *inst = mf->blocks[0]->first;

    recompute_dp_and_spill_usage(mf);

    while (inst && !mir_op_is_branch(inst->op)) {
        MirInst *next = inst->next;

        if (inst->op == M65_STA && inst->mode == AM_DP && inst->width_req == MW_A16 &&
            !inst->is_volatile && inst->src.kind == MOP_DP_SLOT && inst->src.dp_addr >= 2u &&
            inst->src.dp_addr <= 32u && !(inst->src.dp_addr & 1u)) {
            hoist_scratch_negation(mf, inst);
        }

        inst = next;
    }
}

// The flags a register transfer sets are only safe when nothing reads N or Z before they change
static int nz_rewritten_before_read(const MirInst *inst)
{
    const MirInst *scan;

    for (scan = inst->next; scan; scan = scan->next) {
        if (scan->uses & MR_NZ) {
            return 0;
        }

        if ((scan->defs & MR_NZ) == MR_NZ) {
            return 1;
        }

        if (mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op)) {
            return 0;
        }
    }

    return 0;
}

// Rewrite one loop access of the DP word so it uses the index register instead
static int index_form_for_word(const MirInst *inst, uint8_t dp_addr, MirPhysReg reg, MirOp *out)
{
    int use_y = reg == REG_Y;

    if (inst->src.kind != MOP_DP_SLOT || inst->src.dp_addr != dp_addr || inst->mode != AM_DP ||
        inst->is_volatile) {
        return 0;
    }

    switch (inst->op) {
    case M65_LDA:
        *out = use_y ? M65_TYA : M65_TXA;
        return inst->width_req == MW_A16;
    case M65_STA:
        *out = use_y ? M65_TAY : M65_TAX;
        return inst->width_req == MW_A16 && nz_rewritten_before_read(inst);
    case M65_INC:
        *out = use_y ? M65_INY : M65_INX;
        return inst->width_req == MW_A16;
    case M65_DEC:
        *out = use_y ? M65_DEY : M65_DEX;
        return inst->width_req == MW_A16;
    case M65_LDX:
        *out = M65_TYX;
        return use_y;
    case M65_LDY:
        *out = M65_TXY;
        return !use_y;
    default:
        return 0;
    }
}

// Keep a DP loop word in X or Y when the loop never touches that register
static int keep_loop_word_in_free_index(MirFunc *mf)
{
    MirLiveInfo li;
    uint8_t *body;
    int changed = 0;

    if (mf->block_count < 2u || mf->is_interrupt) {
        return 0;
    }

    body = calloc(mf->block_count, sizeof *body);

    if (!body) {
        return 0;
    }

    compute_liveness(mf, &li);

    for (uint32_t latch_id = 0; latch_id < mf->block_count && !changed; ++latch_id) {
        MirBlock *latch = mf->blocks[latch_id];

        for (uint32_t si = 0; si < latch->succ_count && !changed; ++si) {
            uint32_t head_id = latch->succs[si];
            MirBlock *head = mf->blocks[head_id];
            uint32_t pre_id = UINT32_MAX;
            uint32_t stack = 0;
            uint32_t *work;
            uint32_t used_regs = 0;
            uint32_t dp_seen = 0;
            int simple = 1;

            if (head_id > latch_id) {
                continue;
            }

            // Collect the natural loop of this back edge
            memset(body, 0, mf->block_count);
            work = calloc(mf->block_count + 1u, sizeof *work);

            if (!work) {
                break;
            }

            body[head_id] = 1;

            if (!body[latch_id]) {
                body[latch_id] = 1;
                work[stack++] = latch_id;
            }

            while (stack) {
                MirBlock *b = mf->blocks[work[--stack]];

                for (uint32_t pi = 0; pi < b->pred_count; ++pi) {
                    if (!body[b->preds[pi]]) {
                        body[b->preds[pi]] = 1;
                        work[stack++] = b->preds[pi];
                    }
                }
            }

            free(work);

            for (uint32_t pi = 0; pi < head->pred_count; ++pi) {
                if (!body[head->preds[pi]]) {
                    simple &= pre_id == UINT32_MAX;
                    pre_id = head->preds[pi];
                }
            }

            if (!simple || pre_id == UINT32_MAX) {
                continue;
            }

            // Note every register and DP word the loop touches
            for (uint32_t bi = 0; bi < mf->block_count && simple; ++bi) {
                if (!body[bi]) {
                    continue;
                }

                for (uint32_t pi = 0; pi < mf->blocks[bi]->pred_count; ++pi) {
                    if (bi != head_id && !body[mf->blocks[bi]->preds[pi]]) {
                        simple = 0;
                    }
                }

                for (const MirInst *mi = mf->blocks[bi]->first; mi; mi = mi->next) {
                    if (mi->op == MP_CALL || mi->op == MP_TAILCALL || mi->op == M65_JSR ||
                        mi->op == M65_JSL || mi->op == MP_RAW || mi->op == MP_MVN || mi->op == MP_COPY) {
                        simple = 0;
                        break;
                    }

                    used_regs |= mi->uses | mi->defs | mi->clobbers;

                    if (mi->src.kind == MOP_STACK_SLOT) {
                        used_regs |= MR_Y;
                    }

                    if (mi->src.kind == MOP_DP_SLOT) {
                        dp_seen |= mir_dp_bit((uint32_t)(mi->src.dp_addr - 2u) / 2u);
                    }
                }
            }

            if (!simple) {
                continue;
            }

            for (unsigned attempt = 0; attempt < 2u && !changed; ++attempt) {
                MirPhysReg reg = attempt == 0u ? REG_X : REG_Y;
                uint32_t reg_bit = reg == REG_X ? MR_X : MR_Y;

                if ((used_regs & reg_bit) || (li.reg_in[head_id] & reg_bit) ||
                    (reg == REG_Y && (mf->force_y_frame || mf->uses_y_frame))) {
                    continue;
                }

                // The register must also be free wherever the loop exits
                for (uint32_t bi = 0; bi < mf->block_count && simple; ++bi) {
                    if (!body[bi]) {
                        continue;
                    }

                    for (uint32_t k = 0; k < mf->blocks[bi]->succ_count; ++k) {
                        uint32_t out = mf->blocks[bi]->succs[k];

                        if (!body[out] && (li.reg_in[out] & reg_bit)) {
                            simple = 0;
                        }
                    }
                }

                if (!simple) {
                    break;
                }

                for (uint32_t word = 0; word < 16u && !changed; ++word) {
                    uint32_t dp_bit = mir_dp_bit(word);
                    uint8_t dp_addr = (uint8_t)(2u + word * 2u);
                    uint32_t rewrites = 0;
                    int usable = 1;
                    MirBlock *pre = mf->blocks[pre_id];

                    if (!(dp_seen & dp_bit)) {
                        continue;
                    }

                    // Every touch must be a whole-word access that has a register form
                    for (uint32_t bi = 0; bi < mf->block_count && usable; ++bi) {
                        if (!body[bi]) {
                            continue;
                        }

                        for (uint32_t k = 0; k < mf->blocks[bi]->succ_count; ++k) {
                            uint32_t out = mf->blocks[bi]->succs[k];

                            if (!body[out] && ((li.reg_in[out] & dp_bit) ||
                                               (li.dp_in[out] & both_dp_bytes(dp_bit)))) {
                                usable = 0;
                            }
                        }

                        for (const MirInst *mi = mf->blocks[bi]->first; mi && usable; mi = mi->next) {
                            MirOp form;
                            int touches = ((mi->uses | mi->defs | mi->clobbers) & dp_bit) != 0u ||
                                          (mi->src.kind == MOP_DP_SLOT &&
                                           (mi->src.dp_addr == dp_addr || mi->src.dp_addr == dp_addr + 1u ||
                                            mi->src.dp_addr + 1u == dp_addr));

                            if (!touches) {
                                continue;
                            }

                            if (!index_form_for_word(mi, dp_addr, reg, &form)) {
                                usable = 0;
                                break;
                            }

                            ++rewrites;
                        }
                    }

                    // The entry value is loaded once on the way in, so the preheader must end plainly
                    if (!usable || rewrites < 2u || !pre->last ||
                        (mir_op_is_branch(pre->last->op) && pre->last->op != M65_BRA) ||
                        (pre->last->op == M65_BRA && pre->last->src.label_block != head_id)) {
                        continue;
                    }

                    if (pre->last->op != M65_BRA && pre_id + 1u != head_id) {
                        continue;
                    }

                    if ((li.reg_in[head_id] & dp_bit) || (li.dp_in[head_id] & both_dp_bytes(dp_bit))) {
                        MirInst *load = mir_inst_create(mf, reg == REG_X ? M65_LDX : M65_LDY, AM_DP, MW_ANY,
                                                        mop_dp(dp_addr));

                        if (pre->last->op == M65_BRA) {
                            mir_block_insert_before(pre, pre->last, load);
                        } else {
                            mir_block_append(pre, load);
                        }
                    }

                    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
                        MirInst *mi;

                        if (!body[bi]) {
                            continue;
                        }

                        for (mi = mf->blocks[bi]->first; mi;) {
                            MirInst *next = mi->next;
                            MirOp form;

                            if (index_form_for_word(mi, dp_addr, reg, &form)) {
                                mi->op = form;
                                mi->mode = AM_IMP;
                                mi->width_req = (form == M65_TYA || form == M65_TXA) ? MW_A16 : MW_ANY;
                                mi->src = mop_none();
                                mir_inst_compute_effects(mi);
                            }

                            mi = next;
                        }
                    }

                    changed = 1;
                }
            }
        }
    }

    free_liveness(&li);
    free(body);

    if (changed) {
        mir_func_rebuild_cfg(mf);
    }

    return changed;
}

void mir_peephole_optimize(MirFunc *mf, const Parser *p)
{
    int iter;
    int pending_pushes = 0;

    if (!mf || mf->block_count == 0) {
        return;
    }

    expand_deferred_far_y(mf);

    if (p && p->no_line_passes) {
        return;
    }

    mir_cfg_cleanup(mf, 1);

    for (iter = 0; iter < 6; ++iter) {
        if (!peephole_pass(mf, p, &pending_pushes)) {
            break;
        }
    }

    for (iter = 0; iter < 4; ++iter) {
        if (!promote_dp_loop_counter_to_x(mf, !p || !p->no_register_loops)) {
            break;
        }

        while (peephole_pass(mf, p, &pending_pushes)) {
        }
    }

    if (!p || !p->no_register_loops) {
        for (iter = 0; iter < 4; ++iter) {
            if (!keep_loop_word_in_free_index(mf)) {
                break;
            }

            while (peephole_pass(mf, p, &pending_pushes)) {
            }
        }
    }

    hoist_scratch_negations(mf);
    sink_join_clc_into_arms(mf);

    if (test_sum_with_add_carry(mf)) {
        peephole_pass(mf, p, NULL);
    }

    // Resolve scratch aliases before choosing between a memory push and a register push
    // A second pass lets rules see the new pushes, such as a reload that a push no longer needs
    if (pending_pushes && peephole_pass(mf, p, NULL)) {
        peephole_pass(mf, p, NULL);
    }

    mir_cfg_cleanup(mf, 0);
    reuse_memory_update_flags(mf);
    forward_compared_word_to_return(mf);
    sink_guarded_dp_stores(mf);
    recompute_dp_and_spill_usage(mf);
}

typedef struct {
    int bytes;
    int cycles;
} MirMmioSavings;

static uint32_t mir_mmio_mirror_addr(const MirInst *inst)
{
    uint32_t addr;
    uint32_t last;

    if (inst->mode != AM_LONG || inst->src.sym) {
        return 0u;
    }

    if (inst->op != M65_STA && inst->op != M65_LDA && inst->op != M65_ADC &&
        inst->op != M65_SBC && inst->op != M65_AND && inst->op != M65_ORA &&
        inst->op != M65_EOR && inst->op != M65_CMP) {
        return 0u;
    }

    addr = (uint32_t)inst->src.imm & 0xFFFFFFu;

    if ((addr >> 16) != 0u) {
        return 0u;
    }

    last = addr + (inst->width_req == MW_A8 ? 0u : 1u);

    if ((addr >= 0x2100u && last <= 0x21FFu) || (addr >= 0x4016u && last <= 0x4017u) ||
        (addr >= 0x4200u && last <= 0x437Fu)) {
        return addr;
    }

    return 0u;
}

static uint32_t mir_mmio_page(const MirInst *inst, uint32_t addr)
{
    if (inst->width_req != MW_A8 && (addr & 0xFFu) == 0xFFu) {
        return 0u;
    }

    return addr & 0xFF00u;
}

static MirMmioSavings mir_mmio_lower(MirFunc *mf, MirBlock *b, MirInst *ret,
                                     uint32_t page, int bank, int do_emit)
{
    MirMmioSavings savings;
    MirInst *inst = b->first;
    MirInst *zero = NULL;
    int zero_only_stores = 0;
    int void_ret = (mf->ir_func && ir_type_bytes(mf->ir_func->ret_type) == 0u);

    savings.bytes = -(page ? 6 : 0) - (bank ? 5 : 0);
    savings.cycles = -(page ? 19 : 0) - (bank ? 13 : 0);

    while (inst) {
        MirInst *next = inst->next;
        uint32_t addr = mir_mmio_mirror_addr(inst);
        int direct = (addr != 0u && page != 0u && mir_mmio_page(inst, addr) == page);
        int shorten = direct || (addr != 0u && bank);
        int stz = (shorten && inst->op == M65_STA && zero &&
                   inst->width_req == zero->width_req);

        if (inst->op == MP_COMMENT) {
            inst = next;
            continue;
        }

        if (shorten) {
            savings.bytes += 1 + direct;
            savings.cycles += 1 + direct;

            if (do_emit) {
                if (stz) {
                    inst->op = M65_STZ;
                }

                if (direct) {
                    char buf[16];

                    snprintf(buf, sizeof buf, "$%04X", (unsigned)(addr - page));
                    inst->mode = AM_DP;
                    inst->src = mop_sym(ir_pool_strdup(&mf->pool, buf), 0, 0, 0);
                } else {
                    inst->mode = AM_ABS;
                    inst->src = mop_imm((int32_t)addr);
                }

                mir_inst_compute_effects(inst);
            }
        }

        if (stz) {
            zero_only_stores = 1;
            inst = next;
            continue;
        }

        if (zero && zero_only_stores &&
            ((inst->op == M65_LDA &&
              (zero->width_req == MW_A8 || inst->width_req != MW_A8)) ||
             (inst == ret && void_ret))) {
            savings.bytes += (zero->width_req == MW_A8) ? 2 : 3;
            savings.cycles += (zero->width_req == MW_A8) ? 2 : 3;

            if (do_emit) {
                mir_block_remove(b, zero);
            }
        }

        if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
            inst = next;
            continue;
        }

        if (inst->op == M65_LDA && inst->mode == AM_IMM && !inst->src.sym && inst->src.imm == 0) {
            zero = inst;
        } else {
            zero = NULL;
        }

        zero_only_stores = 0;
        inst = next;
    }

    return savings;
}

static void mir_mmio_addressing(MirFunc *mf)
{
    MirBlock *b;
    MirInst *inst;
    MirInst *first = NULL;
    MirInst *ret = NULL;
    uint32_t pages[256] = {0};
    uint32_t count = 0;
    uint32_t i;
    int can_dp = 1;
    uint32_t best_page = 0;
    int best_bank = 0;
    MirMmioSavings best = {0, 0};

    if (mf->block_count != 1u || mf->is_interrupt || mf->frame_bytes != 0 ||
        mf->saves_y || mf->uses_y_frame || mf->borrows_dp0) {
        return;
    }

    b = mf->blocks[0];

    for (inst = b->first; inst; inst = inst->next) {
        uint32_t addr;

        if (inst->op == MP_COMMENT) {
            continue;
        }

        if (ret) {
            return;
        }

        if (!first) {
            first = inst;
        }

        if (inst->op == M65_RTS || inst->op == M65_RTL) {
            ret = inst;
            continue;
        }

        addr = mir_mmio_mirror_addr(inst);

        if (addr != 0u) {
            ++count;
            ++pages[mir_mmio_page(inst, addr) >> 8];
            continue;
        }

        if ((inst->op == M65_SEP || inst->op == M65_REP) && inst->mode == AM_IMM &&
            inst->src.imm == 0x20) {
            continue;
        }

        if (inst->mode == AM_IMM && !inst->src.sym &&
            inst->op != M65_PEA && inst->op != M65_PER) {
            continue;
        }

        if (inst->mode == AM_ACC) {
            continue;
        }

        if (inst->mode == AM_IMP &&
            (inst->op == M65_CLC || inst->op == M65_SEC || inst->op == M65_CLD ||
             inst->op == M65_SED || inst->op == M65_XBA || inst->op == M65_TAX ||
             inst->op == M65_TXA || inst->op == M65_TAY || inst->op == M65_TYA ||
             inst->op == M65_TXY || inst->op == M65_TYX || inst->op == M65_INX ||
             inst->op == M65_DEX || inst->op == M65_INY || inst->op == M65_DEY ||
             inst->op == M65_NOP)) {
            continue;
        }

        if (inst->mode == AM_IMP && (inst->op == M65_TDC || inst->op == M65_TCD)) {
            can_dp = 0;
            continue;
        }

        return;
    }

    if (count == 0u || !ret || !first) {
        return;
    }

    for (i = 0; i < 256u; ++i) {
        int bank;

        if (i != 0u && (!can_dp || pages[i] == 0u)) {
            continue;
        }

        for (bank = (i == 0u) ? 1 : 0; bank <= 1; ++bank) {
            MirMmioSavings trial = mir_mmio_lower(mf, b, ret, i << 8, bank, 0);

            if (trial.bytes > 0 &&
                (trial.cycles > best.cycles ||
                 (trial.cycles == best.cycles && trial.bytes > best.bytes &&
                  trial.cycles > 0))) {
                best = trial;
                best_page = i << 8;
                best_bank = bank;
            }
        }
    }

    if (best.cycles <= 0) {
        return;
    }

    // Narrow the original body while its void return still follows the final stores
    mir_mmio_lower(mf, b, ret, best_page, best_bank, 1);
    first = b->first;

    // Entry ABI supplies DBR=$7E, so one PEA $7E80 provides both PLBs (bank $80 mirrors MMIO)
    if (best_bank) {
        MirInst *pea = mir_inst_create(mf, M65_PEA, AM_IMM, MW_ANY, mop_imm(0x7E80));
        MirInst *plb1 = mir_inst_create(mf, M65_PLB, AM_IMP, MW_ANY, mop_none());
        MirInst *plb2 = mir_inst_create(mf, M65_PLB, AM_IMP, MW_ANY, mop_none());

        mir_block_insert_before(b, first, pea);
        mir_block_insert_before(b, first, plb1);
        mir_block_insert_before(b, ret, plb2);
    }

    if (best_page != 0u) {
        MirInst *phd = mir_inst_create(mf, M65_PHD, AM_IMP, MW_ANY, mop_none());
        MirInst *pea = mir_inst_create(mf, M65_PEA, AM_IMM, MW_ANY, mop_imm((int32_t)best_page));
        MirInst *pld1 = mir_inst_create(mf, M65_PLD, AM_IMP, MW_ANY, mop_none());
        MirInst *pld2 = mir_inst_create(mf, M65_PLD, AM_IMP, MW_ANY, mop_none());

        mir_block_insert_before(b, first, phd);
        mir_block_insert_before(b, first, pea);
        mir_block_insert_before(b, first, pld1);

        if (best_bank && ret->prev && ret->prev->op == M65_PLB) {
            mir_block_insert_before(b, ret->prev, pld2);
        } else {
            mir_block_insert_before(b, ret, pld2);
        }
    }
}

static MirInst *small_frame_address_x(MirFunc *mf, MirBlock *block, MirInst *end, uint32_t live)
{
    MirInst *transfer = end->op == M65_LDA ? end->prev : end;
    MirInst *add = transfer ? transfer->prev : NULL;
    MirInst *clear = add ? add->prev : NULL;
    MirInst *base = clear ? clear->prev : NULL;
    MirInst *last;
    uint32_t offset;

    if (!base || transfer->op != M65_TAX || add->op != M65_ADC || !add->is_frame_access ||
        add->mode != AM_IMM || add->src.kind != MOP_IMM || add->src.sym ||
        add->width_req != MW_A16 || clear->op != M65_CLC ||
        (base->op != M65_TSC && base->op != M65_TYA) || (live & (MR_C | MR_V))) {
        return NULL;
    }

    offset = (uint32_t)add->src.imm;

    if (end == transfer) {
        if (offset > 3u || (live & MR_A_ALL)) {
            return NULL;
        }
    } else {
        MirInst *save = base->prev;
        uint32_t slot = end->uses & MR_ALL_DP;

        if (offset > 4u || !save || save->op != M65_STA || save->is_volatile || end->is_volatile ||
            save->mode != AM_DP || end->mode != AM_DP || end->src.kind != MOP_DP_SLOT ||
            (end->src.dp_addr & 1u) || !slot || !opnd_equal(&save->src, &end->src) ||
            save->width_req != MW_A16 || end->width_req != MW_A16 || (live & MR_NZ)) {
            return NULL;
        }

        if (!(slot & live)) {
            mir_block_remove(block, save);
        }

        mir_block_remove(block, end);
    }

    base->op = base->op == M65_TSC ? M65_TSX : M65_TYX;
    base->width_req = MW_ANY;
    mir_inst_compute_effects(base);
    mir_block_remove(block, clear);
    mir_block_remove(block, add);
    mir_block_remove(block, transfer);
    last = base;

    while (offset--) {
        MirInst *step = mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none());

        mir_block_insert_after(block, last, step);
        last = step;
    }

    return last;
}

static void advance_stored_byte_cursor(MirFunc *mf, MirBlock *block, MirInst *save, uint32_t live)
{
    MirInst *write = save->prev;
    MirInst *byte = write ? write->prev : NULL;
    MirInst *width = byte ? byte->prev : NULL;
    MirInst *index = width ? width->prev : NULL;
    MirInst *copy = index ? index->prev : NULL;
    MirInst *step = copy ? copy->prev : NULL;
    MirInst *load = step ? step->prev : NULL;

    if ((live & (MR_X | MR_Y | MR_A_ALL | MR_NZ)) || save->op != M65_STY ||
        save->is_volatile || save->mode != AM_DP || save->src.kind != MOP_DP_SLOT ||
        !is_private_word(load) || load->op != M65_LDA ||
        step->op != M65_INC || step->mode != AM_ACC || step->width_req != MW_A16 ||
        copy->op != M65_TAY || index->op != M65_LDX || index->is_volatile ||
        index->mode != AM_DP || !opnd_equal(&load->src, &index->src) ||
        !opnd_equal(&load->src, &save->src) ||
        width->op != M65_SEP || width->mode != AM_IMM || width->src.sym || width->src.imm != 0x20 ||
        byte->op != M65_LDA || byte->mode != AM_DP || byte->width_req != MW_A8 ||
        write->op != M65_STA || write->mode != AM_ABS_X || write->width_req != MW_A8) {
        return;
    }

    // Increment the index after writing through it. The cursor store stays after the byte store
    mir_block_remove(block, load);
    mir_block_remove(block, step);
    mir_block_remove(block, copy);
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    save->op = M65_STX;
    mir_inst_compute_effects(save);
}

static void advance_paired_word_cursor(MirFunc *mf, MirBlock *block, MirInst *save, uint32_t live)
{
    MirInst *second = save->prev;
    MirInst *first = second ? second->prev : NULL;
    MirInst *finish = first ? first->prev : NULL;
    MirInst *write = finish ? finish->prev : NULL;
    MirInst *payload = write ? write->prev : NULL;
    MirInst *move_a8 = payload ? payload->prev : NULL;
    MirInst *step_y;
    MirInst *copy;

    if ((live & (MR_A_ALL | MR_X)) || save->is_volatile || save->width_req != MW_A16 ||
        (save->mode != AM_DP && save->mode != AM_ABS) ||
        !first || first->op != M65_INC || first->mode != AM_ACC || first->width_req != MW_A16 ||
        second->op != M65_INC || second->mode != AM_ACC || second->width_req != MW_A16 ||
        !finish || finish->op != M65_TYA || finish->width_req != MW_A16 ||
        !write || write->op != M65_STA || write->width_req != MW_A16 ||
        write->mode != AM_ABS_X || write->is_volatile ||
        write->src.kind != MOP_SYM || !write->src.sym || strcmp(write->src.sym, "$0000") || write->src.offset ||
        !payload || payload->op != M65_LDA || payload->width_req != MW_A16 ||
        ((payload->uses | payload->defs) & (MR_X | MR_Y))) {
        return;
    }

    if (move_a8 && move_a8->op == M65_REP && move_a8->mode == AM_IMM &&
        move_a8->src.kind == MOP_IMM && move_a8->src.imm == 0x20) {
        move_a8 = move_a8->prev;
    }

    step_y = move_a8 ? move_a8->prev : NULL;
    copy = step_y ? step_y->prev : NULL;

    if (!copy || copy->op != M65_TXY || step_y->op != M65_INY || move_a8->op != M65_INY) {
        return;
    }

    // Write through the original pointer, then leave the second word's address in Y
    mir_block_remove(block, copy);
    mir_block_remove(block, step_y);
    mir_block_remove(block, move_a8);
    mir_block_remove(block, finish);
    mir_block_remove(block, first);
    mir_block_remove(block, second);
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_TXY, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, save, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    save->op = M65_STX;
    mir_inst_compute_effects(save);
}


static void pack_saved_coordinate_bytes(MirFunc *mf, MirBlock *block, MirInst *combine, uint32_t live)
{
    MirInst *save_x = combine->prev;
    MirInst *high_mask = save_x ? save_x->prev : NULL;
    MirInst *swap = high_mask ? high_mask->prev : NULL;
    MirInst *high = swap ? swap->prev : NULL;
    MirInst *copy = high ? high->prev : NULL;
    MirInst *low_mask = copy ? copy->prev : NULL;
    MirInst *low = low_mask ? low_mask->prev : NULL;
    uint32_t temporary = combine->uses & MR_ALL_DP;

    if ((live & (MR_X | MR_NZ | temporary)) || !temporary || !is_private_word(combine) ||
        !is_private_word(low) || low->op != M65_STA ||
        low_mask->op != M65_AND || low_mask->mode != AM_IMM ||
        low_mask->width_req != MW_A16 || low_mask->src.sym || low_mask->src.imm != 0xFF ||
        copy->op != M65_TAX || !is_private_word(high) || high->op != M65_LDA ||
        swap->op != M65_XBA || high_mask->op != M65_AND || high_mask->mode != AM_IMM ||
        high_mask->width_req != MW_A16 || high_mask->src.sym || high_mask->src.imm != 0xFF00 ||
        save_x->op != M65_STX || save_x->is_volatile || save_x->mode != AM_DP ||
        !opnd_equal(&save_x->src, &combine->src)) {
        return;
    }

    // Load the low byte without disturbing the high byte already in B
    mir_block_remove(block, low_mask);
    mir_block_remove(block, copy);
    mir_block_remove(block, high_mask);
    mir_block_remove(block, save_x);
    mir_block_insert_before(block, combine,
                            mir_inst_create(mf, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20)));
    combine->op = M65_LDA;
    combine->width_req = MW_A8;
    combine->src = low->src;
    mir_inst_compute_effects(combine);
    mir_block_insert_after(block, combine,
                           mir_inst_create(mf, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20)));
}

static int byte_pack_overwrites_a(const MirInst *start)
{
    const MirInst *low = start ? start->next : NULL;
    const MirInst *swap = low ? low->next : NULL;
    const MirInst *high = swap ? swap->next : NULL;

    // The first byte replaces A, then XBA moves it to B before the second byte replaces A again
    return start && start->op == M65_SEP && start->mode == AM_IMM &&
           start->src.kind == MOP_IMM && start->src.imm == 0x20 &&
           low && low->width_req == MW_A8 &&
           (low->op == M65_LDA || low->op == M65_TXA || low->op == M65_TYA) &&
           swap && swap->op == M65_XBA && high && high->op == M65_LDA &&
           high->width_req == MW_A8;
}

static MirInst *step_loaded_index(MirBlock *block, MirInst *transfer, uint32_t live)
{
    MirInst *last = transfer->prev;
    MirInst *first = last;
    MirInst *load;
    const int use_x = transfer->op == M65_TAX;
    const MirOp load_op = use_x ? M65_LDX : M65_LDY;
    MirOp step_op;

    if (((live & MR_A_ALL) && !byte_pack_overwrites_a(transfer->next)) ||
        !last || last->mode != AM_ACC || last->width_req != MW_A16 ||
        (last->op != M65_INC && last->op != M65_DEC)) {
        return transfer;
    }

    load = last->prev;

    if (load && load->op == last->op && load->mode == AM_ACC && load->width_req == MW_A16) {
        first = load;
        load = first->prev;
    }

    if (!load || load->op != M65_LDA || load->width_req != MW_A16 || load->is_volatile ||
        !mir_op_mode_valid(load_op, load->mode)) {
        return transfer;
    }

    // Keep the original wrapping increments but avoid the transfer through A
    step_op = last->op == M65_INC ? (use_x ? M65_INX : M65_INY) : (use_x ? M65_DEX : M65_DEY);
    load->op = load_op;
    load->width_req = MW_ANY;
    mir_inst_compute_effects(load);

    for (MirInst *step = first; step != transfer; step = step->next) {
        step->op = step_op;
        step->mode = AM_IMP;
        step->width_req = MW_ANY;
        mir_inst_compute_effects(step);
    }

    mir_block_remove(block, transfer);
    return last;
}

// Save the stepped index directly when A and the old index are dead
static void save_stepped_index(MirBlock *block, MirInst *store, uint32_t live)
{
    MirInst *last = store->prev;
    MirInst *first = last;
    MirInst *transfer = last ? last->prev : NULL;
    MirOp step;
    int use_x;

    if (!is_private_word(store) || (live & MR_A_ALL) || !transfer ||
        (last->op != M65_INC && last->op != M65_DEC) || last->mode != AM_ACC ||
        last->width_req != MW_A16) {
        return;
    }

    if (transfer->op == last->op && transfer->mode == AM_ACC && transfer->width_req == MW_A16) {
        first = transfer;
        transfer = first->prev;
    }

    if (!transfer || (transfer->op != M65_TXA && transfer->op != M65_TYA) ||
        transfer->width_req != MW_A16) {
        return;
    }

    use_x = transfer->op == M65_TXA;

    if (live & (use_x ? MR_X : MR_Y)) {
        return;
    }

    step = last->op == M65_INC ? (use_x ? M65_INX : M65_INY) : (use_x ? M65_DEX : M65_DEY);

    for (MirInst *inst = first; inst != store; inst = inst->next) {
        inst->op = step;
        inst->mode = AM_IMP;
        inst->width_req = MW_ANY;
        mir_inst_compute_effects(inst);
    }

    store->op = use_x ? M65_STX : M65_STY;
    store->width_req = MW_ANY;
    mir_inst_compute_effects(store);
    mir_block_remove(block, transfer);
}

static void keep_word_in_y(MirFunc *mf, MirInst *load, uint32_t live)
{
    uint32_t slot = load->uses & MR_ALL_DP;
    MirInst *scan = load->prev;
    unsigned distance = 0;

    if (!mf->saves_y || !is_private_word(load) || !slot || (live & (slot | MR_Y))) {
        return;
    }

    while (scan && distance < 8u) {
        if (scan->op == M65_STA && is_private_word(scan) &&
            opnd_equal(&scan->src, &load->src) && scan->next->op == M65_LDA) {
            // The next load replaces N/Z before anything can use the transfer's flags
            scan->op = M65_TAY;
            scan->mode = AM_IMP;
            scan->src = mop_none();
            mir_inst_compute_effects(scan);
            load->op = M65_TYA;
            load->mode = AM_IMP;
            load->src = mop_none();
            mir_inst_compute_effects(load);
            return;
        }

        if (((scan->uses | scan->defs | scan->clobbers) & (slot | MR_Y)) || scan->is_volatile ||
            (scan->op != M65_LDA && scan->op != M65_AND && scan->op != M65_ASL &&
             scan->op != M65_CLC && scan->op != M65_ADC && scan->op != M65_TAX &&
             scan->op != M65_XBA) ||
            (scan->mode != AM_ACC && scan->mode != AM_IMP &&
             scan->mode != AM_IMM && scan->mode != AM_DP) ||
            (scan->width_req != MW_ANY && scan->width_req != MW_A16)) {
            return;
        }

        ++distance;
        scan = scan->prev;
    }
}

static void narrow_index_byte_tests(MirFunc *mf)
{
    MirLiveInfo info;
    uint8_t *pinned = calloc(mf->block_count, sizeof *pinned);
    uint32_t bi;

    if (!pinned) {
        return;
    }

    mark_pinned_blocks(mf, pinned);
    compute_liveness(mf, &info);

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirInst *inst = block->last;
        uint32_t live = info.reg_out[bi];

        while (inst) {
            uint32_t defs, uses;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= info.reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &info, inst, &live, NULL, NULL);
            }

            if (inst->op == M65_SEP && inst->mode == AM_IMM && inst->src.kind == MOP_IMM &&
                inst->src.imm == 0x20 && !(live & (MR_A_HI | MR_N))) {
                MirInst *mask = inst->prev;
                MirInst *source = mask ? mask->prev : NULL;

                if (source && mask->op == M65_AND && mask->mode == AM_IMM &&
                    mask->src.kind == MOP_IMM && mask->width_req == MW_A16 &&
                    (uint32_t)mask->src.imm <= 255u) {
                    MirInst *wide = source->prev;
                    MirBlock *wide_block = block;

                    // Width placement may have put the only REP on an incoming edge
                    if (!wide && !pinned[bi] && block->pred_count == 1u) {
                        MirBlock *pred = mf->blocks[block->preds[0]];
                        MirInst *jump = pred->last;

                        if (pred != block && pred->entry_m8 && pred->first && pred->first != jump &&
                            pred->first->next == jump && jump->op == M65_BRA &&
                            jump->src.kind == MOP_LABEL && jump->src.label_block == block->id) {
                            wide = pred->first;
                            wide_block = pred;
                        }
                    }

                    if (source->op == M65_XBA && mask->src.imm == 255) {
                        // XBA already sets Z from the low byte
                        mir_block_remove(block, mask);
                    } else if ((source->op == M65_TXA || source->op == M65_TYA) &&
                               source->width_req == MW_A16 && wide &&
                               wide->op == M65_REP && wide->mode == AM_IMM &&
                               wide->src.kind == MOP_IMM && wide->src.imm == 0x20) {
                        // An eight-bit transfer supplies every bit that survives the mask
                        source->width_req = MW_A8;
                        mask->width_req = MW_A8;
                        mir_inst_compute_effects(source);
                        mir_inst_compute_effects(mask);
                        mir_block_remove(wide_block, wide);
                        mir_block_remove(block, inst);
                        inst = mask;

                        if (wide_block != block) {
                            wide_block->exit_m8 = 1;
                            block->entry_m8 = 1;
                        }
                    }
                }
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            live = (live & ~defs) | uses;
            inst = inst->prev;
        }
    }

    free_liveness(&info);
    free(pinned);
}


static void index_row_sum_in_y(MirBlock *block, MirInst *sum)
{
    MirInst *clear = sum->prev;
    MirInst *restore = clear ? clear->prev : NULL;
    MirInst *to_x = restore ? restore->prev : NULL;
    MirInst *base = to_x ? to_x->prev : NULL;
    MirInst *scale = base ? base->prev : NULL;
    MirInst *row_mask = scale ? scale->prev : NULL;
    MirInst *row = row_mask ? row_mask->prev : NULL;
    MirInst *save;
    MirInst *column_mask;
    MirInst *swap;
    MirInst *column;
    const MirInst *scan;
    uint32_t needed = MR_X | MR_Y;
    unsigned distance = 0;

    if (row && row->op == M65_XBA) {
        row = row->prev;
    }

    save = row ? row->prev : NULL;
    column_mask = save ? save->prev : NULL;
    swap = column_mask ? column_mask->prev : NULL;
    column = swap ? swap->prev : NULL;

    if (sum->mode != AM_ABS_X || sum->width_req != MW_A16 ||
        !column || column->op != M65_TXA || column->width_req != MW_A16 ||
        swap->op != M65_XBA || column_mask->op != M65_AND || column_mask->mode != AM_IMM ||
        column_mask->width_req != MW_A16 || save->op != M65_TAY || save->width_req != MW_A16 ||
        row->op != M65_LDA || row->width_req != MW_A16 || (row->uses & (MR_X | MR_Y)) ||
        row_mask->op != M65_AND || row_mask->mode != AM_IMM || row_mask->width_req != MW_A16 ||
        scale->op != M65_ASL || scale->mode != AM_ACC || scale->width_req != MW_A16 ||
        base->op != M65_ADC || base->mode != AM_IMM || base->width_req != MW_A16 ||
        to_x->op != M65_TAX || to_x->width_req != MW_A16 ||
        restore->op != M65_TYA || restore->width_req != MW_A16 || clear->op != M65_CLC) {
        return;
    }

    for (scan = sum->next; scan && needed && distance < 4u; scan = scan->next, ++distance) {
        if ((scan->uses & needed) || scan->op == MP_RAW ||
            mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op)) {
            return;
        }

        needed &= ~(scan->defs | scan->clobbers);
    }

    if (needed) {
        return;
    }

    // Build the row address in Y first, then get the column from the unchanged X
    mir_block_remove(block, save);
    mir_block_remove(block, restore);
    mir_block_remove(block, column);
    mir_block_remove(block, swap);
    mir_block_remove(block, column_mask);
    mir_block_insert_before(block, clear, column);
    mir_block_insert_before(block, clear, swap);
    mir_block_insert_before(block, clear, column_mask);
    to_x->op = M65_TAY;
    sum->mode = AM_ABS_Y;
    mir_inst_compute_effects(to_x);
    mir_inst_compute_effects(sum);
}


static uint64_t dp_live_after(const MirFunc *mf, const MirBlock *block, const MirInst *at,
                              const MirLiveInfo *info)
{
    uint64_t live = info->dp_out[block->id];

    for (const MirInst *inst = block->last; inst != at; inst = inst->prev) {
        uint64_t defs, uses;
        uint32_t reg_defs, reg_uses;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block < mf->block_count) {
            live |= info->dp_in[inst->src.label_block];
        } else {
            merge_jtab_liveness(mf, info, inst, NULL, &live, NULL);
        }

        inst_liveness_du(mf, inst, &reg_defs, &reg_uses);
        dp_liveness_bytes(inst, reg_defs, reg_uses, &defs, &uses);
        live = (live & ~defs) | uses;
    }

    return live;
}

// Keep a backward byte-copy cursor in Y across the repeat edge
static int retain_backward_byte_cursor(MirFunc *mf, MirBlock *body)
{
    MirInst *copy = body->first;
    int from_x = copy && copy->op == M65_TXY;
    MirInst *step = copy ? copy->next : NULL;
    MirInst *spill = step && !from_x ? step->next : NULL;
    MirInst *cursor_update = from_x ? step : spill;
    MirInst *narrow = cursor_update ? cursor_update->next : NULL;
    MirInst *read = narrow ? narrow->next : NULL;
    MirInst *write = read ? read->next : NULL;
    MirInst *seek = write ? write->next : NULL;
    MirInst *seek_next = seek ? seek->next : NULL;
    MirInst *test = seek_next ? seek_next->next : NULL;
    MirInst *widen = test ? test->next : NULL;
    MirInst *mask = widen ? widen->next : NULL;
    MirInst *repeat = body->last;
    MirInst *reload = repeat ? repeat->prev : NULL;
    MirInst *branch = reload ? reload->prev : NULL;

    if (!body->loop_depth || body->id + 1u >= mf->block_count || !mask || !branch ||
        narrow->op != M65_SEP || narrow->src.kind != MOP_IMM || narrow->src.imm != 0x20 ||
        read->op != M65_LDA || read->width_req != MW_A8 || read->is_volatile ||
        write->op != M65_STA || write->mode != (from_x ? AM_ABS_X : AM_ABS_Y) || write->width_req != MW_A8 ||
        write->is_volatile || write->src.kind != MOP_SYM || write->src.offset ||
        !write->src.sym || strcmp(write->src.sym, "$0000") ||
        seek->op != (from_x ? M65_DEX : M65_DEY) || seek_next->op != seek->op ||
        test->op != M65_LDA || test->mode != write->mode || test->width_req != MW_A8 ||
        test->is_volatile || !opnd_equal(&test->src, &write->src) ||
        widen->op != M65_REP || widen->src.kind != MOP_IMM || widen->src.imm != 0x20 ||
        mask->op != M65_AND || mask->width_req != MW_A16 || mask->mode != AM_IMM ||
        mask->src.kind != MOP_IMM || mask->src.imm != 0xff ||
        !is_cond_branch(branch->op) || branch->src.kind != MOP_LABEL ||
        branch->src.label_block != body->id + 1u ||
        repeat->op != M65_BRA || repeat->src.kind != MOP_LABEL ||
        repeat->src.label_block != body->id) {
        return 0;
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_PEA && inst->src.kind == MOP_LABEL &&
                (inst->src.label_block == body->id || inst->src.label_block == branch->src.label_block)) {
                return 0;
            }
        }
    }

    if (from_x) {
        MirBlock *entry;
        MirInst *load;
        int replaces_x = 0;

        if (body->pred_count != 2u || body->id == 0u ||
            (body->preds[0] != body->id && body->preds[1] != body->id) ||
            step->op != M65_DEY || read->mode != AM_ABS_Y ||
            !opnd_equal(&read->src, &write->src) || reload->op != M65_TYX) {
            return 0;
        }

        entry = mf->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];
        load = entry->last;

        if (entry->id + 1u != body->id || !load || load->op != M65_LDX ||
            load->mode != AM_DP || load->is_volatile || has_branch_before(entry, load, body->id)) {
            return 0;
        }

        // Any use of X in the comparison must use a new index
        for (const MirInst *scan = mask; scan != branch; scan = scan->next) {
            uint32_t uses;

            if (!scan || mir_op_is_branch(scan->op) || mir_op_is_terminator(scan->op) ||
                scan->op == MP_RAW || scan->op == MP_CALL || scan->op == MP_MVN) {
                return 0;
            }

            uses = scan->uses | inst_extra_reg_uses(mf, scan);

            if (((uses | inst_all_reg_defs(scan)) & MR_Y) || (!replaces_x && (uses & MR_X))) {
                return 0;
            }

            replaces_x |= (scan->defs & MR_X) != 0;
        }

        if (!replaces_x) {
            return 0;
        }

        load->op = M65_LDY;
        mir_inst_compute_effects(load);
        // Copy the destination to X once and leave both prior reads on the Y cursor
        copy->op = M65_TYX;
        test->mode = AM_ABS_Y;
        seek->op = M65_DEY;
        mir_inst_compute_effects(copy);
        mir_inst_compute_effects(test);
        mir_inst_compute_effects(seek);
        mir_block_remove(body, seek_next);
    } else {
        MirBlock *exit = mf->blocks[branch->src.label_block];
        MirInst *exit_reload = exit->first;
        MirLiveInfo live;
        uint32_t slot;
        int dead_spill;

        if (copy->op != M65_TYA || copy->width_req != MW_A16 || step->op != M65_DEC ||
            step->mode != AM_ACC || step->width_req != MW_A16 || !is_private_word(spill) ||
            spill->op != M65_STA || read->mode != AM_IND_DP || !opnd_equal(&read->src, &spill->src) ||
            reload->op != M65_LDY || reload->mode != AM_DP || reload->is_volatile ||
            !opnd_equal(&reload->src, &spill->src) ||
            !exit_reload || exit_reload->op != M65_LDX || exit_reload->mode != AM_DP ||
            exit_reload->is_volatile || !opnd_equal(&exit_reload->src, &spill->src)) {
            return 0;
        }

        slot = mir_dp_access_mask(&spill->src, 2u);

        if (!slot) {
            return 0;
        }

        for (const MirInst *scan = mask; scan != branch; scan = scan->next) {
            if (!scan || mir_op_is_branch(scan->op) || scan->op == MP_RAW ||
                ((scan->defs | scan->clobbers) & MR_MEM) ||
                ((scan->uses | scan->defs | scan->clobbers) & (MR_Y | slot))) {
                return 0;
            }
        }

        compute_liveness(mf, &live);
        dead_spill = exit->pred_count == 1u && !(live.reg_in[exit->id] & MR_Y) &&
                     !(dp_live_after(mf, exit, exit_reload, &live) & both_dp_bytes(slot));
        free_liveness(&live);

        if (!dead_spill) {
            return 0;
        }

        mir_block_remove(body, copy);
        mir_block_remove(body, step);
        mir_block_remove(body, spill);
        mir_block_insert_before(body, read, mir_inst_create(mf, M65_DEY, AM_IMP, MW_ANY, mop_none()));
        read->mode = AM_ABS_Y;
        read->src = write->src;
        mir_inst_compute_effects(read);
        exit_reload->op = M65_TYX;
        exit_reload->mode = AM_IMP;
        exit_reload->width_req = MW_ANY;
        exit_reload->src = mop_none();
        mir_inst_compute_effects(exit_reload);
        mir_block_insert_before(body, write, mir_inst_create(mf, M65_INY, AM_IMP, MW_ANY, mop_none()));
    }

    // Leave Y on the next byte without changing how the addresses wrap
    mir_block_insert_before(body, mask, mir_inst_create(mf, M65_INY, AM_IMP, MW_ANY, mop_none()));

    branch->op = invert_cond_branch(branch->op);
    branch->src = repeat->src;
    mir_inst_compute_effects(branch);
    mir_block_remove(body, reload);
    mir_block_remove(body, repeat);
    return 1;
}

static int advance_spilled_word_cursor(MirFunc *mf, MirBlock *block, MirInst *reload,
                                       const MirLiveInfo *info, uint32_t live)
{
    MirInst *save = reload->prev;
    MirInst *advance_last = save ? save->prev : NULL;
    MirInst *advance_first = advance_last ? advance_last->prev : NULL;
    MirInst *read = advance_first ? advance_first->prev : NULL;
    MirInst *write = read ? read->prev : NULL;
    MirInst *payload = write ? write->prev : NULL;
    MirInst *spill = payload ? payload->prev : NULL;
    MirInst *step_last = spill ? spill->prev : NULL;
    MirInst *step_first = step_last ? step_last->prev : NULL;
    MirInst *copy = step_first ? step_first->prev : NULL;
    MirInst *steps[] = {step_first, step_last, advance_first, advance_last};
    uint32_t slot = mir_dp_access_mask(&reload->src, 2u);

    if (reload->op != M65_LDX || reload->mode != AM_DP || reload->is_volatile ||
        !slot || (reload->src.dp_addr & 1u) || (live & (MR_A_ALL | MR_NZ)) ||
        !copy || copy->op != M65_TXA || copy->width_req != MW_A16 ||
        !is_private_word(spill) || spill->op != M65_STA || !opnd_equal(&spill->src, &reload->src) ||
        !is_private_word(read) || read->op != M65_LDA || !opnd_equal(&read->src, &reload->src) ||
        payload->op != M65_LDA || payload->width_req != MW_A16 || (payload->uses & slot) ||
        write->op != M65_STA || write->mode != AM_ABS_X || write->width_req != MW_A16 ||
        save->op != M65_STA || save->width_req != MW_A16 ||
        (save->mode != AM_DP && save->mode != AM_ABS) || (save->defs & slot)) {
        return 0;
    }

    for (unsigned i = 0; i < sizeof steps / sizeof steps[0]; ++i) {
        if (steps[i]->op != M65_INC || steps[i]->mode != AM_ACC || steps[i]->width_req != MW_A16) {
            return 0;
        }
    }

    if (dp_live_after(mf, block, reload, info) & both_dp_bytes(slot)) {
        return 0;
    }

    // Keep the second word in X and use A to save the pointer past both words
    mir_block_remove(block, copy);
    mir_block_remove(block, spill);
    mir_block_remove(block, read);
    mir_block_remove(block, step_first);
    mir_block_remove(block, step_last);
    mir_block_remove(block, reload);

    mir_block_insert_before(block, advance_first, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, advance_first, mir_inst_create(mf, M65_INX, AM_IMP, MW_ANY, mop_none()));
    mir_block_insert_before(block, advance_first, copy);
    return 1;
}

static int keep_spilled_store_value_in_a(const MirFunc *mf, MirBlock *block, MirInst *reload,
                                         const MirLiveInfo *info, uint32_t live)
{
    uint32_t slot = mir_dp_access_mask(&reload->src, 1u);
    uint64_t bytes = both_dp_bytes(slot);

    if (reload->op != M65_LDA || reload->mode != AM_DP || reload->width_req != MW_A8 ||
        reload->is_volatile || !slot || (reload->src.dp_addr & 1u) || (live & MR_NZ)) {
        return 0;
    }

    for (MirInst *scan = reload->prev; scan; scan = scan->prev) {
        if (scan->op == M65_STA && is_private_word(scan) && opnd_equal(&scan->src, &reload->src)) {
            // The full value is already stored before the branch, and A retains its low byte
            const MirInst *store = scan->next;

            if (store == reload || store->op != M65_STA || store->width_req != MW_A16 ||
                (store->mode != AM_ABS && store->mode != AM_DP)) {
                return 0;
            }

            if (dp_live_after(mf, block, reload, info) & bytes) {
                return 0;
            }

            mir_block_remove(block, scan);
            mir_block_remove(block, reload);
            return 1;
        }

        if ((scan->uses & slot) || (inst_all_reg_defs(scan) & (slot | MR_A_ALL)) ||
            mir_op_is_terminator(scan->op) || scan->op == MP_RAW || scan->op == MP_CALL ||
            scan->op == M65_TCD || scan->op == M65_PLD || scan->op == M65_PLP) {
            return 0;
        }

        if (mir_op_is_branch(scan->op) &&
            (scan->src.kind != MOP_LABEL || scan->src.label_block >= mf->block_count ||
             (info->dp_in[scan->src.label_block] & bytes))) {
            return 0;
        }
    }

    return 0;
}

static int keep_index_store_value_in_a(MirFunc *mf, MirBlock *block, MirInst *restore,
                                       const MirLiveInfo *info, uint32_t live)
{
    MirInst *store = NULL;
    MirInst *save;
    uint32_t observed_nz = 0;

    if (restore->op != M65_TYA || (live & (MR_Y | MR_NZ))) {
        return 0;
    }

    for (save = restore->prev; save && save->op != M65_TAY; save = save->prev) {
        if (mir_op_is_branch(save->op) &&
            (save->src.kind != MOP_LABEL || save->src.label_block >= mf->block_count ||
             (info->reg_in[save->src.label_block] & MR_Y))) {
            return 0;
        }

        if ((inst_all_reg_defs(save) & (MR_A_ALL | MR_Y)) || mir_op_is_terminator(save->op) ||
            save->op == MP_RAW || save->op == MP_CALL || save->op == M65_PLP) {
            return 0;
        }

        if (mir_op_is_branch(save->op)) {
            observed_nz |= info->reg_in[save->src.label_block] & MR_NZ;
        }

        observed_nz = (observed_nz & ~inst_all_reg_defs(save)) | (save->uses & MR_NZ);

        if (save->uses & MR_Y) {
            if (store || save->op != M65_STY || save->is_volatile ||
                !mir_op_mode_valid(M65_STA, save->mode)) {
                return 0;
            }

            store = save;
        }
    }

    if (!save || !store || save->next != store || save->width_req != MW_A16 ||
        (observed_nz && (!save->prev || !prev_sets_nz_from_a(save->prev, MW_A16)))) {
        return 0;
    }

    // Index updates only touch X, leaving the value available for the later byte store
    store->op = M65_STA;
    store->width_req = MW_A16;
    mir_inst_compute_effects(store);
    mir_block_remove(block, save);
    mir_block_remove(block, restore);
    return 1;
}

// The real frame displacement is available only after stack layout and argument pushes are known
static void fold_frame_accesses(MirFunc *mf)
{
    MirLiveInfo info;
    uint32_t bi;

    if (!mf->slot_count && !mf->saves_y) {
        return;
    }

    compute_liveness(mf, &info);

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirInst *inst = block->last;
        uint32_t live = info.reg_out[bi];

        while (inst) {
            uint32_t defs, uses;
            MirInst *prev = inst->prev;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                live |= info.reg_in[inst->src.label_block];
            } else {
                merge_jtab_liveness(mf, &info, inst, &live, NULL, NULL);
            }

            if (keep_index_store_value_in_a(mf, block, inst, &info, live)) {
                inst = prev;
                continue;
            }

            if (keep_spilled_store_value_in_a(mf, block, inst, &info, live)) {
                inst = prev;
                continue;
            }

            // Concrete frame accesses tell us whether Y is still needed after the call
            if (mf->uses_y_frame && inst->op == M65_LDA) {
                pop_call_arguments(mf, block, inst, live, 1);
            }

            if (inst->op == M65_STA) {
                advance_paired_word_cursor(mf, block, inst, live);
                save_stepped_index(block, inst, live);
            }

            if (inst->op == M65_LDX && advance_spilled_word_cursor(mf, block, inst, &info, live)) {
                inst = prev;
                continue;
            }

            if (inst->op == M65_STY) {
                advance_stored_byte_cursor(mf, block, inst, live);
            }

            if (inst->op == M65_TAX || inst->op == M65_LDA) {
                MirInst *last = small_frame_address_x(mf, block, inst, live);

                if (last) {
                    inst = last;
                }
            }

            if (inst->op == M65_TAX || inst->op == M65_TAY) {
                inst = step_loaded_index(block, inst, live);
            }

            if (inst->op == M65_LDA) {
                keep_word_in_y(mf, inst, live);
            }

            if (inst->op == M65_ORA) {
                pack_saved_coordinate_bytes(mf, block, inst, live);
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            live = (live & ~defs) | uses;
            inst = inst->prev;
        }
    }

    free_liveness(&info);
}

static void share_indexed_read_paths(MirFunc *mf)
{
    uint8_t *pinned = calloc(mf->block_count, sizeof *pinned);

    if (!pinned) {
        return;
    }

    mir_func_rebuild_cfg(mf);
    mark_pinned_blocks(mf, pinned);

    for (uint32_t bi = 2; bi < mf->block_count; ++bi) {
        MirBlock *join = mf->blocks[bi];
        MirBlock *set = mf->blocks[bi - 1u];
        MirBlock *base = mf->blocks[bi - 2u];
        MirInst *jump = base->last;
        MirInst *store = jump ? jump->prev : NULL;
        MirInst *restore = store ? store->prev : NULL;
        MirInst *read = restore ? restore->prev : NULL;
        MirInst *index = read ? read->prev : NULL;
        MirInst *guard = index ? index->prev : NULL;
        MirInst *other_index = set->first;
        MirInst *other_read = other_index ? other_index->next : NULL;
        MirInst *carry = join->first;

        if (!guard || !join->first || pinned[join->id] || pinned[set->id] ||
            join->pred_count != 2u || set->pred_count != 1u || set->preds[0] != base->id ||
            set->succ_count != 1u || set->succs[0] != join->id ||
            !is_cond_branch(guard->op) || guard->src.kind != MOP_LABEL || guard->src.label_block != set->id ||
            jump->op != M65_BRA || jump->src.kind != MOP_LABEL || jump->src.label_block != join->id ||
            index->op != M65_LDY || index->mode != AM_IMM || !other_read ||
            other_index->op != M65_LDY || other_index->mode != AM_IMM ||
            read->op != M65_LDA || read->mode != AM_IND_LONG_Y || read->is_volatile ||
            other_read->op != M65_LDA || other_read->mode != read->mode || other_read->is_volatile ||
            other_read->width_req != read->width_req || !opnd_equal(&other_read->src, &read->src) ||
            restore->op != M65_TXY || !other_read->next || other_read->next->op != M65_TXY ||
            !other_read->next->next || other_read->next->next != set->last ||
            !same_private_copy(store, set->last) || store->op != M65_STA) {
            continue;
        }

        // Keep the original branches and share the read after each path sets Y
        mir_block_remove(base, read);
        mir_block_remove(base, restore);
        mir_block_remove(base, store);

        for (MirInst *inst = set->last; inst != other_index;) {
            MirInst *previous = inst->prev;

            mir_block_remove(set, inst);
            mir_block_insert_before(join, join->first, inst);
            inst = previous;
        }

        if (carry->op == M65_CLC && carry->next && carry->next->next) {
            MirInst *load = carry->next;
            MirInst *add = load->next;
            MirInst *result = add->next;
            MirInst *scratch = carry->prev;

            if (load->op == M65_LDA && is_private_word(load) &&
                add->op == M65_ADC && is_private_word(add) &&
                result && result->op == M65_STA && is_private_word(result) &&
                opnd_equal(&scratch->src, &add->src) && opnd_equal(&result->src, &add->src) &&
                !opnd_equal(&load->src, &add->src)) {
                // A still holds the offset, and the sum replaces its scratch slot
                add->src = load->src;
                mir_inst_compute_effects(add);
                mir_block_remove(join, scratch);
                mir_block_remove(join, load);
            }
        }

    }

    free(pinned);
}

static void fold_optional_word_mask(MirFunc *mf)
{
    MirLiveInfo live;
    uint8_t *pinned = calloc(mf->block_count, sizeof *pinned);

    if (!pinned) {
        return;
    }

    mir_func_rebuild_cfg(mf);
    mark_pinned_blocks(mf, pinned);
    compute_liveness(mf, &live);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *join = mf->blocks[bi];
        MirInst *load = join->first;
        MirInst *combine = load ? load->next : NULL;
        MirBlock *set;
        MirBlock *clear;
        MirInst *mask;
        MirInst *save;
        MirInst *zero;
        uint32_t slot;
        uint32_t needed;

        if (bi == 0u || pinned[bi] || join->pred_count != 2u ||
            !is_private_word(load) || load->op != M65_LDA ||
            !is_private_word(combine) || combine->op != M65_ORA ||
            opnd_equal(&load->src, &combine->src)) {
            continue;
        }

        set = mf->blocks[bi - 1u];

        if (pinned[set->id] || set->pred_count != 1u || set->succ_count != 1u || set->succs[0] != bi) {
            continue;
        }

        clear = mf->blocks[set->preds[0]];
        mask = set->first;
        save = mask ? mask->next : NULL;
        zero = clear->last ? clear->last->prev : NULL;

        if (!mask || mask->op != M65_LDA || mask->mode != AM_IMM ||
            mask->width_req != MW_A16 || !is_private_word(save) || save->op != M65_STA ||
            save != set->last || !opnd_equal(&save->src, &combine->src) ||
            !is_private_word(zero) || zero->op != M65_STZ ||
            !opnd_equal(&zero->src, &combine->src) ||
            !zero->prev || !is_cond_branch(zero->prev->op) ||
            zero->prev->src.kind != MOP_LABEL || zero->prev->src.label_block != set->id ||
            clear->last->op != M65_BRA || clear->last->src.kind != MOP_LABEL ||
            clear->last->src.label_block != bi) {
            continue;
        }

        slot = combine->uses & MR_ALL_DP;
        needed = slot;

        for (MirInst *inst = combine->next; inst && needed; inst = inst->next) {
            if (inst->op == MP_RAW || (inst->uses & needed) ||
                (mir_op_is_branch(inst->op) &&
                 (inst->src.kind != MOP_LABEL || inst->src.label_block >= mf->block_count ||
                  (live.reg_in[inst->src.label_block] & needed)))) {
                break;
            }

            needed &= ~(inst->defs | inst->clobbers);

            if (!inst->next && !(live.reg_out[bi] & needed)) {
                needed = 0;
            }
        }

        if (!slot || needed) {
            continue;
        }

        // Form the result on each edge and let the join use A directly
        save->op = M65_ORA;
        save->mode = AM_IMM;
        save->src = mask->src;
        mir_inst_compute_effects(save);
        mask->mode = AM_DP;
        mask->src = load->src;
        mir_inst_compute_effects(mask);
        zero->op = M65_LDA;
        zero->src = load->src;
        mir_inst_compute_effects(zero);
        mir_block_remove(join, load);
        mir_block_remove(join, combine);
    }

    free_liveness(&live);
    free(pinned);
}

static void remove_equal_index_copies(MirFunc *mf)
{
    enum { EQUAL = 1, UNKNOWN = 2 };
    uint8_t *incoming = calloc(mf->block_count, sizeof *incoming);
    MirLiveInfo live;

    if (!incoming) {
        return;
    }

    mir_func_rebuild_cfg(mf);
    mark_pinned_blocks(mf, incoming);
    incoming[0] = UNKNOWN;
    compute_liveness(mf, &live);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *b = mf->blocks[bi];

        if (incoming[bi]) {
            incoming[bi] = UNKNOWN;
        }

        for (uint32_t pi = 0; pi < b->pred_count; ++pi) {
            if (b->preds[pi] >= bi) {
                incoming[bi] = UNKNOWN;
                break;
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;
        uint8_t state = incoming[bi] == EQUAL ? EQUAL : UNKNOWN;

        while (inst) {
            MirInst *next = inst->next;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                incoming[inst->src.label_block] |= state;
            }

            if (inst->op == M65_TXY || inst->op == M65_TYX) {
                if (state == EQUAL && load_flags_unused(mf, &live, b, next)) {
                    mir_block_remove(b, inst);
                }

                state = EQUAL;
            } else if (((inst->defs | inst->clobbers) & (MR_X | MR_Y)) || inst->op == MP_RAW) {
                state = UNKNOWN;
            }

            inst = next;
        }

        if (bi + 1u < mf->block_count && (!b->last || !mir_op_is_terminator(b->last->op))) {
            incoming[bi + 1u] |= state;
        }
    }

    free_liveness(&live);
    free(incoming);
}

static MirInst *immediate_frame_return(const MirFunc *mf, const MirBlock *block)
{
    MirInst *ret = block->last;
    MirInst *restore = ret ? ret->prev : NULL;
    MirInst *result = restore ? restore->prev : NULL;
    MirInst *set_stack = result ? result->prev : NULL;
    MirInst *add = set_stack ? set_stack->prev : NULL;
    MirInst *clear = add ? add->prev : NULL;
    MirInst *stack = clear ? clear->prev : NULL;

    if (!stack || (ret->op != M65_RTS && ret->op != M65_RTL) || restore->op != M65_PLY ||
        result->op != M65_LDA || result->mode != AM_IMM || result->width_req != MW_A16 ||
        result->src.kind != MOP_IMM || result->src.sym || set_stack->op != M65_TCS ||
        set_stack->stack_delta != 0 ||
        add->op != M65_ADC || add->width_req != MW_A16 || add->mode != AM_IMM ||
        add->src.kind != MOP_IMM || add->src.sym || add->src.imm != (int32_t)mf->frame_bytes ||
        clear->op != M65_CLC || stack->op != M65_TSC) {
        return NULL;
    }

    return stack;
}

static void share_immediate_frame_returns(MirFunc *mf)
{
    uint32_t original_blocks = mf->block_count;
    uint32_t count = 0;
    MirInst *last = mf->blocks[original_blocks - 1u]->last;
    MirBlock *shared;
    MirOp ret_op = M65_NOP;

    if (mf->is_interrupt || !mf->frame_bytes || !mf->ir_func ||
        ir_type_bytes(mf->ir_func->ret_type) != 2u || !last || !mir_op_is_terminator(last->op)) {
        return;
    }

    for (uint32_t bi = 0; bi < original_blocks; ++bi) {
        const MirBlock *block = mf->blocks[bi];

        if (immediate_frame_return(mf, block)) {
            if (ret_op != M65_NOP && ret_op != block->last->op) {
                return;
            }

            ret_op = block->last->op;
            ++count;
        }
    }

    if (count < 3u) {
        return;
    }

    shared = mir_func_add_block(mf, "frame_return");
    mir_emit(mf, shared, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, shared, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, shared, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)mf->frame_bytes));
    mir_emit(mf, shared, M65_TCS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, shared, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, shared, M65_PLY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, shared, ret_op, AM_IMP, MW_A16, mop_none());

    for (uint32_t bi = 0; bi < original_blocks; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirInst *first = immediate_frame_return(mf, block);

        if (first) {
            MirOpnd result = block->last->prev->prev->src;

            // X carries the return constant while A restores the stack pointer
            while (first) {
                MirInst *next = first->next;

                mir_block_remove(block, first);
                first = next;
            }

            mir_emit(mf, block, M65_LDX, AM_IMM, MW_ANY, result);
            mir_emit(mf, block, M65_BRA, AM_REL, MW_ANY, mop_label(shared->id));
        }
    }

    mir_func_rebuild_cfg(mf);
}

static MirInst *tailcall_frame_adjustment(const MirFunc *mf, const MirInst *call)
{
    MirInst *read = call->next;
    MirInst *clear = read ? read->next : NULL;
    MirInst *add = clear ? clear->next : NULL;
    MirInst *write = add ? add->next : NULL;

    if (!mf->ir_func || mf->ir_func->ret_type != IR_VOID ||
        !(call->aux & 0x100u) || (call->aux & MR_A) ||
        !write || read->op != M65_TSC || clear->op != M65_CLC ||
        add->op != M65_ADC || add->width_req != MW_A16 ||
        add->mode != AM_IMM || add->src.kind != MOP_IMM ||
        add->src.imm != (int32_t)mf->frame_bytes ||
        write->op != M65_TCS || write->stack_delta) {
        return NULL;
    }

    return write;
}

// A frameless wrapper can leave its original stack arguments for a matching tail callee
static int forward_tail_stack_words(MirFunc *mf, MirBlock *block, MirInst *call, const Parser *p)
{
    MirInst *ret = call->next;
    MirInst *scan = call->prev;
    MirInst *start;
    const char *target = call->text ? call->text : call->src.sym;
    uint32_t words;
    MirInst *load_x = NULL, *load_a = NULL;
    int has_a = !(call->aux & MR_A);
    int replace_last;
    int32_t offset;

    if (!(call->aux & MIR_CALL_FORWARD_WORDS) || mf->frame_bytes || mf->saves_y ||
        !ret || !ret->next) {
        return 0;
    }

    if ((ret->op == M65_PLX || ret->op == M65_PLA) && ret->next->op == ret->op &&
        (ret->op == M65_PLX || ret->width_req == MW_A16) &&
        (ret->next->op == M65_PLX || ret->next->width_req == MW_A16)) {
        words = 2u;
        ret = ret->next->next;
    } else {
        MirInst *clear = ret->next;
        MirInst *add = clear->next;
        MirInst *set = add ? add->next : NULL;

        if (!set || ret->op != M65_TSC || clear->op != M65_CLC ||
            add->op != M65_ADC || add->mode != AM_IMM || add->width_req != MW_A16 ||
            add->src.kind != MOP_IMM || (add->src.imm != 6 && add->src.imm != 8) || add->src.sym ||
            set->op != M65_TCS || set->stack_delta != add->src.imm) {
            return 0;
        }

        words = (uint32_t)add->src.imm / 2u;
        ret = set->next;
    }

    if (!ret || (ret->op != M65_RTS && ret->op != M65_RTL) ||
        is_long_call_sym(p, target, call->is_long_call) != (ret->op == M65_RTL)) {
        return 0;
    }

    replace_last = words == 3u;

    if (replace_last) {
        MirInst *transfer = scan ? scan->prev : NULL;

        load_a = scan;
        load_x = transfer ? transfer->prev : NULL;

        // Load both forwarded registers without relying on A from the removed pushes
        if (!load_x || load_x->op != M65_LDA || load_x->mode != AM_STACK || load_x->is_volatile ||
            load_x->width_req != MW_A16 || load_x->src.kind != MOP_IMM || load_x->src.imm <= 6 ||
            transfer->op != M65_TAX || load_a->op != M65_LDA || load_a->mode != AM_IMM ||
            load_a->is_volatile || load_a->width_req != MW_A16 ||
            (call->aux & (MR_A | MR_X)) != (MR_A | MR_X)) {
            return 0;
        }

        scan = load_x->prev;
    } else {
        // The loads must work with the original stack depth and without A from the pushes
        while (scan && ((scan->op == M65_TXA && scan->width_req == MW_A16) ||
                        ((scan->op == M65_LDA || scan->op == M65_LDX) && !scan->is_volatile &&
                         (scan->mode == AM_DP || scan->mode == AM_ABS || scan->mode == AM_IMM)))) {
            has_a |= (scan->op == M65_LDA || scan->op == M65_TXA) && scan->width_req == MW_A16;
            scan = scan->prev;
        }

        if (!has_a) {
            return 0;
        }
    }

    offset = (int32_t)(words * 2u) + 1 + (ret->op == M65_RTL);
    start = scan;

    for (uint32_t i = 0; i < words - (uint32_t)replace_last; ++i) {
        if (!scan || scan->op != M65_PHA || scan->width_req != MW_A16 || !scan->prev) {
            return 0;
        }

        start = scan->prev;

        if (start->op != M65_LDA || start->mode != AM_STACK || start->width_req != MW_A16 ||
            start->src.kind != MOP_IMM || start->src.imm != offset || start->is_volatile) {
            return 0;
        }

        scan = start->prev;
    }

    if (replace_last) {
        MirInst *literal, *store;

        if (!scan || scan->op != M65_PEA || scan->mode != AM_IMM || scan->src.kind != MOP_IMM ||
            scan->src.sym) {
            return 0;
        }

        // X has already taken the old argument. Write the literal before setting A
        load_x->src.imm -= 6;
        literal = mir_inst_create(mf, M65_LDA, AM_IMM, MW_A16, scan->src);
        store = mir_inst_create(mf, M65_STA, AM_STACK, MW_A16, mop_imm(offset));
        mir_block_insert_before(block, load_a, literal);
        mir_block_insert_before(block, load_a, store);
        start = scan;
    }

    for (uint32_t i = 0; i < 2u * words - (uint32_t)replace_last; ++i) {
        MirInst *next = start->next;

        mir_block_remove(block, start);
        start = next;
    }

    while (call->next != ret) {
        mir_block_remove(block, call->next);
    }

    mir_block_remove(block, ret);
    call->op = MP_TAILCALL;
    mir_inst_compute_effects(call);
    return 1;
}

static int is_long_math_word(const MirInst *inst, MirOp op, int32_t address)
{
    return inst && inst->op == op && inst->mode == AM_LONG && inst->width_req == MW_A16 &&
           inst->is_volatile && inst->src.kind == MOP_IMM && !inst->src.sym &&
           inst->src.imm == address;
}

// Wait until homes and widths are final so a later pass cannot discard the load that fills the gap
static void remove_redundant_product_waits(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *read = block->first; read; read = read->next) {
            if (!is_long_math_word(read, M65_ADC, 0x4216)) {
                continue;
            }

            MirInst *wait = read->prev;
            const MirInst *clear = wait ? wait->prev : NULL;
            const MirInst *load = clear ? clear->prev : NULL;

            // A load or index transfer gives two cycles, CLC two and the long fetch four
            if (wait && wait->op == M65_NOP && clear && clear->op == M65_CLC &&
                load && (load->op == M65_LDA || load->op == M65_TXA || load->op == M65_TYA) &&
                is_long_math_word(load->prev, M65_STA, 0x4202)) {
                mir_block_remove(block, wait);
            }
        }
    }
}

static MirInst *inline_divide_result(const MirInst *write, MirInst *waits[5])
{
    MirInst *rep;

    if (!write || write->op != M65_STA || write->mode != AM_LONG || write->width_req != MW_A8 ||
        !write->is_volatile || write->src.kind != MOP_IMM || write->src.sym || write->src.imm != 0x4206) {
        return NULL;
    }

    rep = write->next;
    for (uint32_t i = 0; i < 5u; ++i) {
        waits[i] = rep;
        rep = rep && rep->op == M65_NOP ? rep->next : NULL;
    }

    if (!rep || rep->op != M65_REP || rep->src.kind != MOP_IMM || rep->src.imm != 0x20 ||
        !(is_long_math_word(rep->next, M65_LDA, 0x4214) ||
          is_long_math_word(rep->next, M65_LDA, 0x4216))) {
        return NULL;
    }

    return rep->next;
}

static void advance_cursor_during_divide(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *start = block->first; start; start = start->next) {
            MirInst *restore, *store, *advance, *first_step, *load, *park;
            const MirInst *divisor;
            MirInst *read;
            MirInst *waits[5];
            MirLiveInfo live;
            uint32_t after;

            if (!is_long_math_word(start, M65_STA, 0x4204)) {
                continue;
            }

            restore = start->prev;
            store = restore ? restore->prev : NULL;
            advance = store ? store->prev : NULL;
            first_step = advance ? advance->prev : NULL;
            load = first_step ? first_step->prev : NULL;
            park = load ? load->prev : NULL;

            if (!park || park->op != M65_TAX || park->width_req != MW_A16 ||
                load->op != M65_LDA || !is_private_word(load) ||
                first_step->op != M65_INC || first_step->mode != AM_ACC || first_step->width_req != MW_A16 ||
                advance->op != M65_INC || advance->mode != AM_ACC || advance->width_req != MW_A16 ||
                store->op != M65_STA || !is_private_word(store) || !opnd_equal(&load->src, &store->src) ||
                restore->op != M65_TXA || restore->width_req != MW_A16) {
                continue;
            }

            divisor = start->next;
            while (divisor && (divisor->op == MP_COMMENT || divisor->op == M65_SEP)) {
                divisor = divisor->next;
            }

            if (!divisor || divisor->op != M65_LDA || divisor->width_req != MW_A8 || divisor->is_volatile ||
                (divisor->mode != AM_IMM &&
                 (divisor->mode != AM_DP || divisor->src.kind != MOP_DP_SLOT)) ||
                (divisor->uses & store->defs)) {
                continue;
            }

            read = inline_divide_result(divisor->next, waits);
            if (!read) {
                continue;
            }

            compute_liveness(mf, &live);
            after = live_after_inst(mf, &live, block, start);
            free_liveness(&live);

            if (after & MR_X) {
                continue;
            }

            // The cursor update fills 12 cycles. REP and the four result-read fetches add seven
            MirInst *updates[] = {load, first_step, advance, store};

            mir_block_remove(block, park);
            mir_block_remove(block, restore);

            for (uint32_t i = 0; i < 5u; ++i) {
                mir_block_remove(block, waits[i]);
            }

            for (uint32_t i = 0; i < 4u; ++i) {
                mir_block_remove(block, updates[i]);
                mir_block_insert_before(block, read, updates[i]);
            }
        }
    }
}

static void mask_scratch_during_divide(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (const MirInst *write = block->first; write; write = write->next) {
            MirInst *waits[5];
            MirInst *read = inline_divide_result(write, waits);
            uint32_t touched = 0;
            unsigned remaining = 12u;

            if (!read) {
                continue;
            }

            for (MirInst *load = read; load && remaining; load = load->next, --remaining) {
                MirInst *mask = load->next;
                MirInst *save = mask ? mask->next : NULL;

                if (load->op == M65_LDA && is_private_word(load) && !(load->uses & touched) &&
                    mask && mask->op == M65_AND && mask->mode == AM_IMM && mask->width_req == MW_A16 &&
                    is_private_word(save) && save->op == M65_STA && opnd_equal(&save->src, &load->src) &&
                    save->next && save->next->op == M65_LDA && save->next->width_req == MW_A16) {
                    // 4 + 3 + 4 cycles of useful scratch work replace ten cycles of NOPs
                    MirInst *updates[] = {load, mask, save};

                    for (uint32_t i = 0; i < 5u; ++i) {
                        mir_block_remove(block, waits[i]);
                    }

                    for (uint32_t i = 0; i < 3u; ++i) {
                        mir_block_remove(block, updates[i]);
                        mir_block_insert_before(block, read, updates[i]);
                    }

                    break;
                }

                // Only the two hardware reads, private word stores, and register steps may intervene
                if ((load->op != M65_LDA ||
                     !(is_long_math_word(load, M65_LDA, 0x4214) || is_long_math_word(load, M65_LDA, 0x4216))) &&
                    (load->op != M65_STA || !is_private_word(load)) &&
                    (load->op != M65_ASL || load->mode != AM_ACC || load->width_req != MW_A16) &&
                    load->op != M65_TAX && load->op != M65_TXA) {
                    break;
                }

                touched |= load->uses | load->defs | load->clobbers;
            }
        }
    }
}

// Read a saved word directly when the later consumer only uses its low byte
static void load_parked_low_byte_directly(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *read = block->first; read; read = read->next) {
            MirInst *sep, *result, *mask, *restore, *save, *load, *park;
            MirLiveInfo live;
            uint32_t registers;
            uint64_t bytes;

            if (read->op != M65_LDA || read->mode != AM_DP || read->width_req != MW_A8 || read->is_volatile) {
                continue;
            }

            sep = read->prev;
            result = sep ? sep->prev : NULL;
            mask = result ? result->prev : NULL;
            restore = mask ? mask->prev : NULL;
            save = restore ? restore->prev : NULL;
            load = save ? save->prev : NULL;
            park = load ? load->prev : NULL;

            if (!park || park->op != M65_TAX || park->width_req != MW_A16 ||
                !is_private_word(load) || load->op != M65_LDA ||
                !is_private_word(save) || save->op != M65_STA || !opnd_equal(&save->src, &read->src) ||
                restore->op != M65_TXA || restore->width_req != MW_A16 ||
                mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
                !is_private_word(result) || result->op != M65_STA || opnd_equal(&load->src, &result->src) ||
                opnd_equal(&save->src, &result->src) ||
                sep->op != M65_SEP || sep->src.kind != MOP_IMM || sep->src.imm != 0x20) {
                continue;
            }

            compute_liveness(mf, &live);
            registers = live_after_inst(mf, &live, block, read);
            bytes = dp_live_after(mf, block, read, &live);
            free_liveness(&live);

            if ((registers & MR_X) || (bytes & dp_operand_bytes(&save->src, 2u))) {
                continue;
            }

            read->src = load->src;
            mir_inst_compute_effects(read);
            mir_block_remove(block, park);
            mir_block_remove(block, restore);
            mir_block_remove(block, load);
            mir_block_remove(block, save);
        }
    }
}

static void carry_division_remainder_in_a(MirFunc *mf)
{
    if (!mf->ir_func || mf->ir_func->ret_type != IR_VOID) {
        return;
    }

    mir_func_rebuild_cfg(mf);

    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *loop = mf->blocks[bi];
        MirBlock *pre = mf->blocks[bi - 1u];
        MirInst *initial = pre->last;
        MirInst *restore = loop->first;
        MirInst *rem;

        if (!loop->loop_depth || loop->pred_count != 2u || !restore || restore->op != M65_TXA ||
            restore->width_req != MW_A16 || !restore->next || restore->next->op != M65_XBA ||
            !initial || initial->op != M65_LDX || initial->mode != AM_IMM ||
            initial->src.kind != MOP_IMM || initial->src.sym || initial->src.imm != 0 ||
            has_branch_before(pre, NULL, bi) ||
            !((loop->preds[0] == pre->id && loop->preds[1] == bi) ||
              (loop->preds[0] == bi && loop->preds[1] == pre->id))) {
            continue;
        }

        for (rem = restore->next; rem && !is_long_math_word(rem, M65_LDA, 0x4216); rem = rem->next) {
            if ((rem->uses & MR_X) || mir_op_is_branch(rem->op) || mir_op_is_terminator(rem->op) ||
                rem->op == MP_CALL || rem->op == MP_RAW) {
                break;
            }
        }

        if (!is_long_math_word(rem, M65_LDA, 0x4216)) {
            continue;
        }

        MirInst *park = rem->next;
        MirInst *quot = park ? park->next : NULL;
        const MirInst *store = quot ? quot->next : NULL;
        MirInst *counter = store ? store->next : NULL;

        if (!park || park->op != M65_TAX || park->width_req != MW_A16 ||
            !is_long_math_word(quot, M65_LDA, 0x4214) || !store || store->op != M65_STA ||
            store->width_req != MW_A16 || store->mode != AM_ABS_Y || store->is_volatile) {
            continue;
        }

        while (counter && counter->op == M65_INY) {
            counter = counter->next;
        }

        const MirInst *back = counter ? counter->next : NULL;
        const MirInst *ret = back ? back->next : NULL;

        if (ret && ret->op == M65_PLY) {
            ret = ret->next;
        }

        if (!ret || ret != loop->last || (ret->op != M65_RTS && ret->op != M65_RTL) ||
            !is_private_word(counter) || counter->op != M65_DEC || back->op != M65_BNE ||
            back->src.kind != MOP_LABEL || back->src.label_block != bi) {
            continue;
        }

        // The quotient store and Y updates finish before A takes the next dividend's remainder
        initial->op = M65_LDA;
        initial->width_req = MW_A16;
        mir_inst_compute_effects(initial);
        mir_block_remove(loop, restore);
        mir_block_remove(loop, park);
        mir_block_remove(loop, rem);
        mir_block_insert_before(loop, counter, rem);
    }
}

// Park a full word in Y while the masked value is written to memory
static void park_masked_store_in_y(MirFunc *mf)
{
    if (!mf->saves_y || mf->uses_y_frame) {
        return;
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *reload = block->first; reload; reload = reload->next) {
            const MirInst *write = reload->prev;
            const MirInst *mask = write ? write->prev : NULL;
            MirInst *park = mask ? mask->prev : NULL;
            MirLiveInfo live;
            uint32_t registers;
            uint64_t bytes;

            if (!block->loop_depth || reload->op != M65_LDA || !is_private_word(reload) ||
                !is_private_word(park) || park->op != M65_STA || !opnd_equal(&park->src, &reload->src) ||
                mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
                write->op != M65_STA || write->is_volatile || write->width_req != MW_A16 ||
                (write->uses & MR_Y) || may_write_private_word(write)) {
                continue;
            }

            compute_liveness(mf, &live);
            registers = live_after_inst(mf, &live, block, reload);
            bytes = dp_live_after(mf, block, reload, &live);
            free_liveness(&live);

            if ((registers & MR_Y) || (bytes & dp_operand_bytes(&park->src, 2u))) {
                continue;
            }

            park->op = M65_TAY;
            park->mode = AM_IMP;
            park->src = mop_none();
            reload->op = M65_TYA;
            reload->mode = AM_IMP;
            reload->src = mop_none();
            mir_inst_compute_effects(park);
            mir_inst_compute_effects(reload);
        }
    }
}

// Remember zeroed scratch words until an instruction can change them
static void remove_repeated_private_zeros(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        uint32_t known_zero = 0;

        for (MirInst *inst = block->first; inst;) {
            MirInst *next = inst->next;
            uint32_t writes = inst->defs | inst->clobbers;
            uint32_t zero = 0;

            if (inst->op == M65_STZ && is_private_word(inst)) {
                zero = mir_dp_access_mask(&inst->src, 2u);

                if ((known_zero & zero) == zero) {
                    mir_block_remove(block, inst);
                    inst = next;
                    continue;
                }
            }

            if (inst->op == MP_CALL) {
                if (!mir_helper_dp_clobbers(inst->src.sym, NULL)) {
                    known_zero = 0;
                }
            } else if (inst->op == MP_RAW || inst->op == M65_PLD || inst->op == M65_TCD ||
                       mir_op_is_branch(inst->op) ||
                       ((writes & MR_MEM) && may_write_private_word(inst))) {
                known_zero = 0;
            }

            known_zero = (known_zero & ~(writes & MR_ALL_DP)) | zero;
            inst = next;
        }
    }
}

// Follow every edge to the header, including branches inside a laid-out block
static int edge_passes_word_in_a(const MirBlock *pred, uint32_t header, const MirInst *load)
{
    uint32_t word = mir_dp_access_mask(&load->src, 2u);
    int matches = 0;
    int seen = 0;

    for (const MirInst *inst = pred->first; inst; inst = inst->next) {
        uint32_t writes = inst->defs | inst->clobbers;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block == header) {
            if (!matches) {
                return 0;
            }

            seen = 1;
        }

        if ((inst->op == M65_LDA || inst->op == M65_STA) && is_private_word(inst) &&
            opnd_equal(&inst->src, &load->src)) {
            matches = 1;
        } else if ((writes & (MR_A | MR_MEM | word)) || inst->op == M65_PLD ||
                   inst->op == M65_TCD || inst->op == MP_RAW) {
            matches = 0;
        }
    }

    if (pred->id + 1u == header && (!pred->last || !mir_op_is_terminator(pred->last->op))) {
        return matches;
    }

    return seen;
}

// Move a header reload to its entry edge when the backedge already carries that word
static void reuse_loop_header_word(MirFunc *mf)
{
    uint8_t *pinned = calloc(mf->block_count, 1u);

    if (!pinned) {
        fputs("zicc: out of memory in reuse_loop_header_word\n", stderr);
        exit(EXIT_FAILURE);
    }

    mark_pinned_blocks(mf, pinned);

    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *header = mf->blocks[bi];
        MirInst *load = header->first;
        MirBlock *entry = NULL;
        MirInst *entry_branch = NULL;
        int backedge = 0;
        int usable = 1;

        while (load && (load->op == MP_INLINE_MARK || load->op == MP_COMMENT)) {
            load = load->next;
        }

        if (pinned[bi] || !header->loop_depth || !load || load->op != M65_LDA ||
            !is_private_word(load) || !next_overwrites_nz(load->next)) {
            continue;
        }

        for (uint32_t i = 0; i < header->pred_count; ++i) {
            MirBlock *pred = mf->blocks[header->preds[i]];
            MirInst *last = pred->last;

            if (edge_passes_word_in_a(pred, bi, load)) {
                backedge |= pred->id >= bi;
                continue;
            }

            if (entry || pred->id >= bi) {
                usable = 0;
                break;
            }

            if (last && last->op == M65_BRA && last->src.kind == MOP_LABEL &&
                last->src.label_block == bi && !has_branch_before(pred, last, bi)) {
                entry_branch = last;
            } else if (pred->id + 1u != bi || (last && mir_op_is_terminator(last->op)) ||
                       has_branch_before(pred, NULL, bi)) {
                usable = 0;
                break;
            }

            entry = pred;
        }

        if (!usable || !backedge) {
            continue;
        }

        mir_block_remove(header, load);

        if (entry) {
            mir_block_insert_before(entry, entry_branch, load);
        }
    }

    free(pinned);
}

// No branch jumps to the block, so it is only entered by falling in from the one before
static int block_is_branch_target(const MirFunc *mf, uint32_t target)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->src.kind == MOP_LABEL && inst->src.label_block == target) {
                return 1;
            }
        }
    }

    return 0;
}

// Two stack releases in a row, such as call arguments and then the frame, add once:
// adc #a; tcs; clc; adc #b; tcs -> adc #a+b; tcs. A already holds the new stack pointer after the
// first tcs, so the sum, the stack pointer and the flags all end the same
static void merge_stack_releases(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];

        for (MirInst *first = b->first; first; first = first->next) {
            MirInst *first_tcs = first->next;
            MirBlock *at = b;
            MirInst *clc = first_tcs ? first_tcs->next : NULL;
            MirInst *reread = NULL; // the second release's tsc, which reads what A already holds

            // The frame release often opens the return block, entered only by falling in. Matching
            // adc; tcs first keeps the whole-function label scan to real releases
            if (first_tcs && !clc && first->op == M65_ADC && first_tcs->op == M65_TCS &&
                bi + 1u < mf->block_count && !block_is_branch_target(mf, bi + 1u)) {
                at = mf->blocks[bi + 1u];
                clc = at->first;
            }

            // Keep the result in X across adjacent argument and frame cleanup
            if (at == b && first_tcs && first_tcs->op == M65_TCS && clc &&
                clc->op == M65_TXA && clc->width_req == MW_A16 && clc->next &&
                clc->next->op == M65_TAX && clc->next->next && clc->next->next->op == M65_TSC) {
                mir_block_remove(b, clc->next);
                mir_block_remove(b, clc);
                clc = first_tcs->next;
            }

            if (clc && clc->op == M65_TSC) {
                reread = clc;
                clc = clc->next;
            }
            MirInst *second = clc ? clc->next : NULL;
            MirInst *second_tcs = second ? second->next : NULL;

            if (first->op != M65_ADC || first->mode != AM_IMM || first->src.sym ||
                first->width_req != MW_A16 || !first_tcs || first_tcs->op != M65_TCS ||
                !clc || clc->op != M65_CLC || !second || second->op != M65_ADC || second->mode != AM_IMM ||
                second->src.sym || second->width_req != MW_A16 || !second_tcs ||
                second_tcs->op != M65_TCS ||
                (uint32_t)first->src.imm + (uint32_t)second->src.imm > 0xFFFFu) {
                continue;
            }

            first->src.imm += second->src.imm;
            first_tcs->stack_delta += second_tcs->stack_delta;
            if (reread) {
                mir_block_remove(at, reread);
            }

            mir_block_remove(at, clc);
            mir_block_remove(at, second);
            mir_block_remove(at, second_tcs);
        }
    }
}

// An immediate as a symbol plus a constant, or a plain constant
static int immediate_parts(const MirInst *inst, const char **sym, MirSymMod *mod, int32_t *value)
{
    if (inst->mode != AM_IMM) {
        return 0;
    }

    if (inst->src.kind != MOP_IMM && inst->src.kind != MOP_SYM) {
        return 0;
    }

    // A symbol keeps its constant part in the offset
    *sym = inst->src.sym;
    *mod = inst->src.sym_mod;
    *value = inst->src.sym ? inst->src.offset + inst->src.imm : inst->src.imm;
    return 1;
}

// Does a single-block loop step X by a constant from start until it lands exactly on end
static int steps_index_exactly_to(const MirBlock *loop, const MirInst *start, const MirInst *compare)
{
    const char *start_sym;
    const char *end_sym;
    MirSymMod start_mod;
    MirSymMod end_mod;
    int32_t start_value;
    int32_t end_value;
    int32_t step = 0;
    int steps = 0;

    if (!immediate_parts(start, &start_sym, &start_mod, &start_value) ||
        !immediate_parts(compare, &end_sym, &end_mod, &end_value) || start_mod != end_mod ||
        (start_sym != end_sym && (!start_sym || !end_sym || strcmp(start_sym, end_sym) != 0))) {
        return 0;
    }

    // The only X write is txa; clc; adc #step; tax, with the clear before or after the copy
    for (const MirInst *inst = loop->first; inst; inst = inst->next) {
        const MirInst *add = inst->prev;
        const MirInst *first = add ? add->prev : NULL;
        const MirInst *second = first ? first->prev : NULL;

        if (inst->op == M65_TAX && add && add->op == M65_ADC &&
            add->mode == AM_IMM && add->src.kind == MOP_IMM && !add->src.sym && first && second &&
            ((first->op == M65_CLC && second->op == M65_TXA) ||
             (first->op == M65_TXA && second->op == M65_CLC))) {
            step = inst->prev->src.imm;
            ++steps;
        } else if (((inst->defs | inst->clobbers) & MR_X) || inst->op == MP_RAW) {
            return 0;
        }
    }

    return steps == 1 && step > 0 && end_value > start_value && end_value - start_value < 0x8000 &&
           (end_value - start_value) % step == 0;
}

// Clear carry once before a counted loop whose back edge leaves carry clear
static void hoist_loop_carry_clear(MirFunc *mf)
{
    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *loop = mf->blocks[bi];
        MirBlock *pre = mf->blocks[bi - 1u];
        MirInst *branch = NULL;
        MirInst *compare;
        MirInst *clear = NULL;
        MirInst *start = NULL;
        int back_edges = 0;

        // The back edge may sit before the block's exit code
        for (MirInst *inst = loop->first; inst; inst = inst->next) {
            if (mir_op_is_branch(inst->op) && (inst->src.kind != MOP_LABEL || inst->src.label_block == loop->id)) {
                branch = inst;
                ++back_edges;
            }
        }

        compare = branch ? branch->prev : NULL;

        if (!compare || back_edges != 1 || (branch->op != M65_BNE && branch->op != M65_BCC) ||
            branch->src.kind != MOP_LABEL ||
            loop->pred_count != 2u || (pre->last && mir_op_is_terminator(pre->last->op)) ||
            (pre->last && mir_op_is_branch(pre->last->op))) {
            continue;
        }

        // The first carry access in the loop must be the clear
        for (MirInst *inst = loop->first; inst; inst = inst->next) {
            if (inst->op == M65_CLC) {
                clear = inst;
                break;
            }

            if (((inst->uses | inst->defs | inst->clobbers) & MR_C) || inst->op == MP_RAW) {
                break;
            }
        }

        if (!clear) {
            continue;
        }

        if (branch->op == M65_BNE) {
            if (compare->op != M65_CPX) {
                continue;
            }

            for (MirInst *inst = pre->last; inst; inst = inst->prev) {
                if (inst->op == M65_LDX) {
                    start = inst;
                    break;
                }

                if (((inst->defs | inst->clobbers) & MR_X) || inst->op == MP_RAW) {
                    break;
                }
            }

            // Every pass before the last ends below the bound, so bcc agrees with bne
            if (!start || !steps_index_exactly_to(loop, start, compare)) {
                continue;
            }

            branch->op = M65_BCC;
            mir_inst_compute_effects(branch);
        } else if (compare->op != M65_CPX && compare->op != M65_CPY && compare->op != M65_CMP) {
            continue;
        }

        mir_block_remove(loop, clear);
        mir_block_append(pre, clear);
    }
}

// Stores to scratch slots that nothing reads afterwards, as left once their reloads are gone
static void drop_dead_dp_stores(MirFunc *mf)
{
    MirLiveInfo li;

    compute_liveness(mf, &li);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        uint64_t live = li.dp_out[bi];

        for (MirInst *inst = block->last; inst;) {
            MirInst *prev = inst->prev;
            uint64_t defs;
            uint64_t uses;
            uint32_t d;
            uint32_t u;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block < mf->block_count) {
                live |= li.dp_in[inst->src.label_block];
            } else {
                uint32_t live_regs = 0;

                merge_jtab_liveness(mf, &li, inst, &live_regs, &live, NULL);
            }

            inst_liveness_du(mf, inst, &d, &u);
            dp_liveness_bytes(inst, d, u, &defs, &uses);

            if (inst->mode == AM_DP && defs && !(defs & live) &&
                (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) &&
                inst_can_delete_if_dead(mf, inst)) {
                mir_block_remove(block, inst);
            } else {
                live = (live & ~defs) | uses;
            }

            inst = prev;
        }
    }

    free_liveness(&li);
}

// ldx z:s; ...; ldx z:s  ->  ldx z:s; ..., when nothing between changes X or scratch memory. A word lda or sta
// of z:s leaves A holding s, and tax or tay passes that on, so sta z:s; tax; ...; ldx z:s drops the reload too
static void drop_repeated_index_reloads(MirFunc *mf)
{
    MirLiveInfo li = {0};
    int have_liveness = 0;
    int removed = 0;

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        const MirInst *held[2] = {NULL, NULL}; // scratch slot each of X and Y holds
        const MirInst *held_a = NULL; // scratch slot the whole 16-bit A holds

        for (MirInst *inst = block->first; inst;) {
            MirInst *next = inst->next;
            int is_x = inst->op == M65_LDX || inst->op == M65_STX;
            int index = is_x ? 0 : 1;

            if ((inst->op == M65_LDA || inst->op == M65_STA) && !inst->is_volatile && inst->mode == AM_DP &&
                inst->src.kind == MOP_DP_SLOT && inst->width_req == MW_A16) {
                // A store may overwrite the slot either index register holds
                if (inst->op == M65_STA) {
                    held[0] = NULL;
                    held[1] = NULL;
                }

                held_a = inst;
                inst = next;
                continue;
            }

            // With 16-bit index registers, tax and tay copy all of C whatever the accumulator width
            if (inst->op == M65_TAX || inst->op == M65_TAY) {
                held[inst->op == M65_TAX ? 0 : 1] = held_a;
                inst = next;
                continue;
            }

            if ((inst->op == M65_TXA || inst->op == M65_TYA) && inst->width_req == MW_A16) {
                held_a = held[inst->op == M65_TXA ? 0 : 1];
                inst = next;
                continue;
            }

            if ((is_x || inst->op == M65_LDY || inst->op == M65_STY) && !inst->is_volatile &&
                inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT) {
                const MirInst *same = held[index];

                if ((inst->op == M65_LDX || inst->op == M65_LDY) && same &&
                    opnd_equal(&same->src, &inst->src)) {
                    if (!have_liveness) {
                        compute_liveness(mf, &li);
                        have_liveness = 1;
                    }

                    if (load_flags_unused(mf, &li, block, next)) {
                        mir_block_remove(block, inst);
                        free_liveness(&li);
                        have_liveness = 0;
                        removed = 1;
                        inst = next;
                        continue;
                    }
                }

                // A store may overwrite the slot the other register or A holds
                if (inst->op == M65_STX || inst->op == M65_STY) {
                    held[1 - index] = NULL;
                    held_a = NULL;
                }

                held[index] = inst;
                inst = next;
                continue;
            }

            if (inst->op == MP_RAW || inst->op == M65_JSR || inst->op == M65_JSL ||
                mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) ||
                ((inst->defs | inst->clobbers) & MR_ALL_DP)) {
                held[0] = NULL;
                held[1] = NULL;
                held_a = NULL;
            }

            if ((inst->defs | inst->clobbers) & MR_A_ALL) {
                held_a = NULL;
            }

            if ((inst->defs | inst->clobbers) & MR_X) {
                held[0] = NULL;
            }

            if ((inst->defs | inst->clobbers) & MR_Y) {
                held[1] = NULL;
            }

            inst = next;
        }
    }

    if (have_liveness) {
        free_liveness(&li);
    }

    if (removed) {
        drop_dead_dp_stores(mf);
    }
}

// lda z:d; asl a; tax, the doubled word index of a scratch slot
static int is_doubled_index(const MirInst *load)
{
    const MirInst *shift = load ? load->next : NULL;
    const MirInst *copy = shift ? shift->next : NULL;

    return copy && load->op == M65_LDA && load->mode == AM_DP && load->src.kind == MOP_DP_SLOT &&
           load->width_req == MW_A16 && !load->is_volatile &&
           shift->op == M65_ASL && shift->mode == AM_ACC && shift->width_req == MW_A16 &&
           copy->op == M65_TAX && copy->width_req == MW_A16;
}

// A second doubled index while X still holds the first one  ->  nothing, or txa when A is read
static void drop_repeated_index_doubles(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        const MirInst *held = NULL;

        for (MirInst *inst = block->first; inst;) {
            if (is_doubled_index(inst)) {
                MirInst *shift = inst->next;
                MirInst *copy = shift->next;
                MirInst *next = copy->next;

                if (held && opnd_equal(&held->src, &inst->src)) {
                    MirLiveInfo li;
                    uint32_t live;

                    compute_liveness(mf, &li);
                    live = live_after_inst(mf, &li, block, copy);
                    free_liveness(&li);
                    mir_block_remove(block, inst);
                    mir_block_remove(block, shift);

                    // txa leaves the same A and flags as the copy did
                    if (live & (MR_A_ALL | MR_NZ)) {
                        copy->op = M65_TXA;
                        mir_inst_compute_effects(copy);
                    } else {
                        mir_block_remove(block, copy);
                    }
                } else {
                    held = inst;
                }

                inst = next;
                continue;
            }

            if (inst->op == MP_RAW || inst->op == M65_JSR || inst->op == M65_JSL ||
                mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) ||
                ((inst->defs | inst->clobbers) & (MR_ALL_DP | MR_X))) {
                held = NULL;
            }

            inst = inst->next;
        }
    }
}

static int is_word_asl(const MirInst *inst)
{
    return inst && inst->op == M65_ASL && inst->mode == AM_ACC && inst->width_req == MW_A16;
}

// When both a computed address and an indexed load scale the same word, keep the scaled index in X
static void keep_shifted_index(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *copy = block->first; copy; copy = copy->next) {
            MirInst *second = copy->prev;
            MirInst *first = second ? second->prev : NULL;
            MirInst *reload = first ? first->prev : NULL;
            MirInst *save;
            MirInst *scale;
            MirInst *next;
            MirLiveInfo live;
            uint32_t after;

            if (copy->op != M65_TAX || copy->width_req != MW_A16 ||
                !is_word_asl(first) || !is_word_asl(second) ||
                !reload || reload->op != M65_TXA || reload->width_req != MW_A16) {
                continue;
            }

            for (save = reload->prev; save; save = save->prev) {
                if (save->op == M65_TAX) {
                    break;
                }

                if (mir_op_is_branch(save->op) || mir_op_is_terminator(save->op) ||
                    save->op == M65_SEP || save->op == M65_REP || save->op == M65_PLP ||
                    save->op == MP_RAW || save->op == MP_CALL || save->op == M65_JSR ||
                    save->op == M65_JSL || ((save->uses | save->defs | save->clobbers) & MR_X)) {
                    break;
                }
            }

            if (!save || save->op != M65_TAX || save->width_req != MW_A16 ||
                !is_word_asl(save->next) || !is_word_asl(save->next->next) ||
                save->next->next->next == reload) {
                continue;
            }

            compute_liveness(mf, &live);
            after = live_after_inst(mf, &live, block, copy);
            free_liveness(&live);

            if (after & (MR_A_ALL | MR_NZ | MR_C)) {
                continue;
            }

            scale = save->next->next;
            next = copy->next;

            mir_block_remove(block, save);
            mir_block_insert_after(block, scale, save);
            mir_block_remove(block, reload);
            mir_block_remove(block, first);
            mir_block_remove(block, second);
            mir_block_remove(block, copy);
            copy = next ? next->prev : block->last;
        }
    }
}

// Walk back from a step to lda g; sta t with A, g and t untouched since, across single-entry blocks
static const MirInst *guarded_step_source(const MirFunc *mf, const MirBlock *block, const MirInst *step,
                                          const MirInst *save_slot)
{
    const MirInst *inst = step->prev;
    uint32_t hops = 0;

    while (hops < 4u) {
        for (; inst; inst = inst->prev) {
            // Without a scratch copy, X holds the old value straight from ldx g
            if (!save_slot && inst->op == M65_LDX) {
                return !inst->is_volatile && (inst->mode == AM_ABS || inst->mode == AM_DP) ? inst : NULL;
            }

            if (save_slot && inst->op == M65_STA && opnd_equal(&inst->src, &save_slot->src) &&
                inst->mode == AM_DP && inst->width_req == MW_A16) {
                const MirInst *load = inst->prev;

                return load && load->op == M65_LDA && load->width_req == MW_A16 && !load->is_volatile &&
                       (load->mode == AM_ABS || load->mode == AM_DP) ? load : NULL;
            }

            // Only compares and branches may sit between the copy and the step
            if (inst->op != M65_CMP && inst->op != M65_CPX && inst->op != M65_CPY &&
                !mir_op_is_branch(inst->op)) {
                return NULL;
            }
        }

        if (block->pred_count != 1u || block->preds[0] >= mf->block_count) {
            return NULL;
        }

        block = mf->blocks[block->preds[0]];
        inst = block->last;
        ++hops;
    }

    return NULL;
}

// lda g; sta t; [cmp; bcs]; inc a; sta g; lda t  ->  lda g; sta t; [cmp; bcs]; inc g
static void step_guarded_counters_in_memory(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *step = block->first; step; step = step->next) {
            MirInst *store = step->next;
            MirInst *reload = store ? store->next : NULL;
            const MirInst *load;
            MirLiveInfo li;
            uint32_t live;

            MirInst *copy = step->prev;

            if ((step->op != M65_INC && step->op != M65_DEC) || step->mode != AM_ACC ||
                step->width_req != MW_A16 || !store || store->op != M65_STA || store->is_volatile ||
                store->width_req != MW_A16 || (store->mode != AM_ABS && store->mode != AM_DP) || !reload) {
                continue;
            }

            // txa; inc a; sta g; txa with X still holding the old g  ->  inc g; txa
            if (copy && copy->op == M65_TXA && copy->width_req == MW_A16 &&
                reload->op == M65_TXA && reload->width_req == MW_A16) {
                load = guarded_step_source(mf, block, copy, NULL);

                if (load && load->mode == store->mode && opnd_equal(&load->src, &store->src)) {
                    store->op = step->op;
                    mir_inst_compute_effects(store);
                    mir_block_remove(block, copy);
                    mir_block_remove(block, step);
                    step = reload;
                }

                continue;
            }

            if (reload->op != M65_LDA || !is_private_word(reload)) {
                continue;
            }

            load = guarded_step_source(mf, block, step, reload);

            if (!load || load->mode != store->mode || !opnd_equal(&load->src, &store->src)) {
                continue;
            }

            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, reload);
            free_liveness(&li);

            // The memory step leaves its own flags, not those of the old value
            if (live & MR_NZ) {
                continue;
            }

            store->op = step->op;
            mir_inst_compute_effects(store);
            mir_block_remove(block, step);
            mir_block_remove(block, reload);
            step = store;
        }
    }
}

// sta z:d; lda #k; tsb z:d  ->  ora #k; sta z:d, and a later reload of z:d goes too
static void set_bits_in_accumulator(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *store = block->first; store; store = store->next) {
            MirInst *mask = store->next;
            MirInst *set = mask ? mask->next : NULL;
            MirLiveInfo li;
            uint32_t live;

            if (!is_private_word(store) || store->op != M65_STA || !mask || mask->op != M65_LDA ||
                mask->mode != AM_IMM || mask->width_req != MW_A16 || !set || set->op != M65_TSB ||
                set->mode != AM_DP || set->width_req != MW_A16 || !opnd_equal(&set->src, &store->src)) {
                continue;
            }

            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, set);

            // A ends up holding the result instead of the mask, and tsb's Z means something else
            if (live & (MR_A_ALL | MR_NZ)) {
                free_liveness(&li);
                continue;
            }

            mir_block_remove(block, set);
            mask->op = M65_ORA;
            mir_inst_compute_effects(mask);
            mir_block_remove(block, store);

            // Nothing reads the slot after the old tsb, so the combined value only stays in A
            if (!(live & store->defs & MR_ALL_DP)) {
                free_liveness(&li);
                store = mask;
                continue;
            }

            mir_block_insert_before(block, mask->next, store);

            free_liveness(&li);
        }
    }
}

// sta z:d; <A and z:d untouched>; lda z:d  ->  the reload goes, and the store too when only it read z:d
static void drop_parked_reloads(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirLiveInfo li;
        int have_li = 0;

        for (MirInst *store = block->first; store; store = store->next) {
            uint32_t slot;
            int read_between = 0;

            if (store->op != M65_STA || !is_private_word(store) || store->width_req != MW_A16) {
                continue;
            }

            slot = store->defs & MR_ALL_DP;

            for (MirInst *inst = store->next; inst; inst = inst->next) {
                if (inst->op == M65_LDA && inst->mode == AM_DP && opnd_equal(&inst->src, &store->src) &&
                    inst->width_req == MW_A16 && !inst->is_volatile) {
                    uint32_t after;

                    if (!have_li) {
                        compute_liveness(mf, &li);
                        have_li = 1;
                    }

                    after = live_after_inst(mf, &li, block, inst);

                    if (after & MR_NZ) {
                        break;
                    }

                    mir_block_remove(block, inst);

                    // The reload was the only reader, so the slot never needed the value
                    if (slot && !read_between && !(after & slot)) {
                        MirInst *keep = store->prev;

                        mir_block_remove(block, store);
                        store = keep ? keep : block->first;
                    }

                    // Liveness is now stale for this block
                    free_liveness(&li);
                    have_li = 0;
                    break;
                }

                if (inst->uses & slot) {
                    read_between = 1;
                }

                if (((inst->defs | inst->clobbers) & (MR_A_ALL | MR_ALL_DP)) || inst->op == MP_RAW ||
                    inst->op == M65_SEP || inst->op == M65_REP || mir_op_is_branch(inst->op) ||
                    inst->op == M65_JSR || inst->op == M65_JSL) {
                    break;
                }
            }

            if (!store) {
                break;
            }
        }

        if (have_li) {
            free_liveness(&li);
        }
    }
}

// tay; tya  ->  tay, and the copy goes too when nothing reads Y or the flags
static void drop_round_trip_copies(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *copy = block->first; copy; copy = copy->next) {
            MirInst *back = copy->next;
            MirLiveInfo li;
            uint32_t live;
            uint32_t reg;

            if (back && back->next && back->next->width_req == MW_A16 &&
                ((copy->op == M65_TXY && (back->op == M65_INY || back->op == M65_DEY) &&
                  back->next->op == M65_TYA) ||
                 (copy->op == M65_TYX && (back->op == M65_INX || back->op == M65_DEX) &&
                  back->next->op == M65_TXA))) {
                MirInst *restore = back->next;
                int increment = back->op == M65_INY || back->op == M65_INX;

                compute_liveness(mf, &li);
                live = live_after_inst(mf, &li, block, restore);
                free_liveness(&li);
                reg = copy->op == M65_TXY ? MR_Y : MR_X;

                if (!(live & reg)) {
                    copy->op = copy->op == M65_TXY ? M65_TXA : M65_TYA;
                    copy->width_req = MW_A16;
                    mir_inst_compute_effects(copy);
                    back->op = increment ? M65_INC : M65_DEC;
                    back->mode = AM_ACC;
                    back->width_req = MW_A16;
                    mir_inst_compute_effects(back);
                    mir_block_remove(block, restore);
                }

                continue;
            }

            if (back && back->width_req == MW_A16 &&
                ((copy->op == M65_TYX && back->op == M65_TXA) ||
                 (copy->op == M65_TXY && back->op == M65_TYA))) {
                compute_liveness(mf, &li);
                live = live_after_inst(mf, &li, block, back);
                free_liveness(&li);
                reg = copy->op == M65_TYX ? MR_X : MR_Y;

                if (!(live & reg)) {
                    back->op = copy->op == M65_TYX ? M65_TYA : M65_TXA;
                    mir_inst_compute_effects(back);
                    mir_block_remove(block, copy);
                    copy = back;
                }

                continue;
            }

            if (!back || copy->width_req != MW_A16 || back->width_req != MW_A16 ||
                !((copy->op == M65_TAY && back->op == M65_TYA) || (copy->op == M65_TAX && back->op == M65_TXA))) {
                continue;
            }

            reg = copy->op == M65_TAY ? MR_Y : MR_X;
            mir_block_remove(block, back);
            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, copy);
            free_liveness(&li);

            if (!(live & (reg | MR_NZ))) {
                MirInst *prev = copy->prev;

                mir_block_remove(block, copy);
                copy = prev ? prev : block->first;

                if (!copy) {
                    break;
                }
            }
        }
    }
}

// sep #$20; lda m; [cmp #k;] rep #$20  ->  lda m; and #$00FF; [cmp #k], when only Z and C are read
// How many ways a block reaches target, since one predecessor may branch there mid-block and fall through too
static uint32_t block_edges_to(const MirFunc *mf, const MirBlock *block, uint32_t target)
{
    uint32_t edges = 0;
    const MirInst *last = block->last;

    for (const MirInst *inst = block->first; inst; inst = inst->next) {
        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block == target) {
            ++edges;
        }
    }

    // The next block is reached by falling off the end unless the block ends in a jump or return
    if (target < mf->block_count && mf->blocks[target] != block && target > 0u && mf->blocks[target - 1u] == block &&
        (!last || (last->op != M65_BRA && last->op != M65_BRL && last->op != M65_JMP && !mir_op_is_terminator(last->op)))) {
        ++edges;
    }

    return edges;
}

static void test_bytes_in_word_mode(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *narrow = block->first; narrow; narrow = narrow->next) {
            MirInst *load = narrow->next;
            MirInst *compare = load ? load->next : NULL;
            MirInst *widen;
            MirLiveInfo li;
            uint32_t decrements = 0;

            while (compare && compare->op == M65_DEC && compare->mode == AM_ACC &&
                   compare->width_req == MW_A8 && decrements < 2u) {
                compare = compare->next;
                ++decrements;
            }

            widen = compare && compare->op == M65_CMP ? compare->next : compare;
            uint32_t live;

            if (narrow->op != M65_SEP || narrow->src.kind != MOP_IMM || narrow->src.imm != 0x20 ||
                !load || load->op != M65_LDA || load->width_req != MW_A8 || load->is_volatile ||
                (load->mode != AM_ABS && load->mode != AM_ABS_X && load->mode != AM_ABS_Y &&
                 load->mode != AM_DP && load->mode != AM_LONG && load->mode != AM_LONG_X &&
                 load->mode != AM_STACK && load->mode != AM_IND_DP && load->mode != AM_IND_DP_Y &&
                 load->mode != AM_IND_LONG && load->mode != AM_IND_LONG_Y && load->mode != AM_IND_STACK_Y) ||
                !widen || widen->op != M65_REP || widen->src.kind != MOP_IMM || widen->src.imm != 0x20) {
                continue;
            }

            // The extra byte is masked away, so only a read with side effects could notice it
            // Volatile reads were skipped above, and a constant raw address may be a hardware register
            if ((load->mode == AM_ABS || load->mode == AM_LONG) && (!load->src.sym || load->src.sym[0] == '$')) {
                continue;
            }

            if (decrements && (compare == widen || compare->src.imm > 0xff - (int32_t)decrements)) {
                continue;
            }

            if (compare != widen &&
                (compare->mode != AM_IMM || compare->src.kind != MOP_IMM || compare->src.sym ||
                 compare->src.imm < 0 || compare->src.imm > 0xff)) {
                continue;
            }

            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, widen);
            free_liveness(&li);

            // The word form clears N and the high byte, and a plain load leaves C alone
            if ((live & (MR_N | MR_V | MR_A_HI)) || (compare == widen && (live & MR_C)) ||
                (decrements && (live & MR_A_ALL))) {
                continue;
            }

            load->width_req = MW_A16;
            load->src.ignored_read_byte = MIR_IGNORE_HIGH;
            mir_inst_compute_effects(load);
            mir_block_remove(block, narrow);
            widen->op = M65_AND;
            widen->mode = AM_IMM;
            widen->width_req = MW_A16;
            widen->src = mop_imm(0xff);
            mir_inst_compute_effects(widen);

            // Mask before subtracting. Underflow stays above the compare limit in either width
            if (compare != widen) {
                mir_block_remove(block, widen);
                mir_block_insert_after(block, load, widen);
                compare->width_req = MW_A16;
                mir_inst_compute_effects(compare);

                for (MirInst *dec = widen->next; dec != compare; dec = dec->next) {
                    dec->width_req = MW_A16;
                    mir_inst_compute_effects(dec);
                }
            }

            // A following mask inside the low byte already gives the same value and flags
            MirInst *again = widen->next;

            if (again && again->op == M65_AND && again->mode == AM_IMM && again->src.kind == MOP_IMM &&
                !again->src.sym && again->src.imm >= 0 && again->src.imm <= 0xff && again->width_req == MW_A16) {
                mir_block_remove(block, widen);
                widen = again;
            }

            // A now arrives already masked where a successor would mask it again
            for (MirInst *inst = widen->next; inst; inst = inst->next) {
                uint32_t target = UINT32_MAX;

                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
                    target = inst->src.label_block;
                } else if (!inst->next && !mir_op_is_terminator(inst->op)) {
                    target = bi + 1u;
                }

                if (target < mf->block_count && target != bi) {
                    MirBlock *succ = mf->blocks[target];
                    MirInst *mask = succ->first;

                    if (succ->pred_count == 1u && block_edges_to(mf, block, target) == 1u &&
                        mask && mask->op == M65_AND && mask->mode == AM_IMM &&
                        mask->src.kind == MOP_IMM && !mask->src.sym && mask->src.imm == 0xff &&
                        mask->width_req == MW_A16 && mask->next &&
                        !(mask->next->uses & MR_NZ) && (mask->next->defs & MR_NZ) == MR_NZ) {
                        mir_block_remove(succ, mask);
                    }
                }

                if (((inst->defs | inst->clobbers) & MR_A_ALL) || mir_op_is_terminator(inst->op)) {
                    break;
                }
            }

            if (compare && compare->op == M65_CMP) {
                fold_masked_equality(compare, live);
            }

            narrow = widen;
        }
    }
}

// A word read from a stack argument whose address is never taken
static int is_private_stack_word(const MirFunc *mf, const MirInst *inst)
{
    if (!inst || inst->op != M65_LDA || inst->mode != AM_STACK || inst->width_req != MW_A16 ||
        inst->is_volatile || (inst->src.kind != MOP_IMM && inst->src.kind != MOP_STACK_SLOT) || inst->src.sym) {
        return 0;
    }

    // Lowered frames name stack words by offset, so no slot may have its address taken
    for (uint32_t i = 0; i < mf->slot_count; ++i) {
        if (mf->slots[i].addr_taken) {
            return 0;
        }
    }

    return 1;
}

// lda n,s; sta z:d again while z:d still holds that stack word  ->  drop the copy
static void drop_repeated_stack_staging(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        const MirInst *held[8]; // load whose word each staged slot holds
        uint8_t slot[8];
        uint32_t count = 0;

        for (MirInst *inst = block->first; inst;) {
            MirInst *store = inst->next;
            MirInst *next = store ? store->next : NULL;
            uint32_t k;


            if (is_private_stack_word(mf, inst) && store && store->op == M65_STA &&
                store->mode == AM_DP && store->src.kind == MOP_DP_SLOT &&
                store->width_req == MW_A16 && !store->is_volatile) {
                for (k = 0; k < count; ++k) {
                    if (slot[k] == store->src.dp_addr && opnd_equal(&held[k]->src, &inst->src)) {
                        break;
                    }
                }

                if (k < count) {
                    MirLiveInfo li;
                    uint32_t live;

                    mir_block_remove(block, store);
                    compute_liveness(mf, &li);
                    live = live_after_inst(mf, &li, block, inst);
                    free_liveness(&li);

                    // The reload itself goes too when nothing reads A or its flags
                    if (!(live & (MR_A_ALL | MR_NZ))) {
                        mir_block_remove(block, inst);
                    }

                    inst = next;
                    continue;
                }

                // The word store replaces whatever overlapped these two bytes
                for (k = 0; k < count;) {
                    if (slot[k] + 1u >= store->src.dp_addr && slot[k] <= store->src.dp_addr + 1u) {
                        held[k] = held[count - 1u];
                        slot[k] = slot[count - 1u];
                        --count;
                    } else {
                        ++k;
                    }
                }

                if (count < 8u) {
                    held[count] = inst;
                    slot[count] = store->src.dp_addr;
                    ++count;
                }

                inst = next;
                continue;
            }

            if (inst->op == MP_RAW || inst->op == M65_JSR || inst->op == M65_JSL ||
                mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) ||
                ((inst->defs | inst->clobbers) & (MR_ALL_DP | MR_S)) ||
                (inst->mode == AM_STACK && inst->op != M65_LDA && inst->op != M65_LDX &&
                 inst->op != M65_LDY && inst->op != M65_CMP && inst->op != M65_ADC &&
                 inst->op != M65_SBC && inst->op != M65_AND && inst->op != M65_ORA &&
                 inst->op != M65_EOR)) {
                count = 0;
            }

            inst = store;
        }
    }
}

// Registers and flags live right after one instruction of a block
static uint32_t live_after_inst(MirFunc *mf, const MirLiveInfo *li, const MirBlock *block, const MirInst *stop)
{
    uint32_t live = li->reg_out[block->id];

    for (const MirInst *inst = block->last; inst && inst != stop; inst = inst->prev) {
        uint32_t defs, uses;

        if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
            inst->src.label_block < mf->block_count) {
            live |= li->reg_in[inst->src.label_block];
        } else {
            merge_jtab_liveness(mf, li, inst, &live, NULL, NULL);
        }

        inst_liveness_du(mf, inst, &defs, &uses);
        live = (live & ~defs) | uses;
    }

    return live;
}

// cmp #$FFFF; beq  ->  inc a; beq, when the stepped register is not read again
static void test_all_ones_with_increment(MirFunc *mf)
{
    MirLiveInfo li = {0};
    int have_liveness = 0;

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *compare = block->first; compare; compare = compare->next) {
            MirInst *branch = compare->next;
            MirInst *copy = compare->prev;
            MirOp step = M65_NOP;
            uint32_t live;
            uint32_t reg;

            if ((compare->op != M65_CMP && compare->op != M65_CPX && compare->op != M65_CPY) ||
                compare->mode != AM_IMM || compare->src.kind != MOP_IMM || compare->src.sym ||
                (compare->src.imm & 0xffff) != 0xffff ||
                (compare->op == M65_CMP && compare->width_req != MW_A16) ||
                !branch || (branch->op != M65_BEQ && branch->op != M65_BNE)) {
                continue;
            }

            if (!have_liveness) {
                compute_liveness(mf, &li);
                have_liveness = 1;
            }

            live = live_after_inst(mf, &li, block, compare);
            reg = compare->op == M65_CMP ? MR_A : compare->op == M65_CPX ? MR_X : MR_Y;

            // Only Z may be read afterwards, since the step sets N and keeps C
            if (live & (MR_N | MR_C)) {
                continue;
            }

            if (!(live & reg)) {
                step = compare->op == M65_CMP ? M65_INC : compare->op == M65_CPX ? M65_INX : M65_INY;
            } else if (copy && !(live & MR_A) && copy->width_req == MW_A16 &&
                       ((copy->op == M65_TAX && compare->op == M65_CPX) ||
                        (copy->op == M65_TAY && compare->op == M65_CPY))) {
                // A still holds the copied word, so step A instead
                step = M65_INC;
            }

            if (step == M65_NOP) {
                continue;
            }

            compare->op = step;
            compare->mode = step == M65_INC ? AM_ACC : AM_IMP;
            compare->width_req = step == M65_INC ? MW_A16 : MW_ANY;
            compare->src = mop_none();
            mir_inst_compute_effects(compare);
            free_liveness(&li);
            have_liveness = 0;
        }
    }

    if (have_liveness) {
        free_liveness(&li);
    }
}

// pha x n; sta k,s; txa; sta j,s  ->  pushes that already leave A and X in those slots
// Turns the earliest frame reads of the top word before release into pulls, up to size bytes,
// and returns how many bytes of the frame are still left for the release to drop
static int32_t pop_frame_reads(MirInst *release, int32_t size)
{
    MirInst *first = NULL;

    // Walk back over stack reads and stores that leave S alone, to the earliest lda 1,s
    for (MirInst *inst = release->prev; inst; inst = inst->prev) {
        if (inst->op == M65_LDA && inst->mode == AM_STACK && inst->width_req == MW_A16 &&
            !inst->is_volatile && !inst->src.sym && inst->src.imm == 1) {
            first = inst;
        }

        if (inst->op == MP_RAW || mir_op_is_branch(inst->op) || inst->op == M65_JSR ||
            inst->op == M65_JSL || inst->op == M65_SEP || inst->op == M65_REP ||
            ((inst->defs | inst->clobbers) & MR_S) ||
            ((inst->uses & MR_S) && inst->mode != AM_STACK)) {
            break;
        }
    }

    while (first && size >= 2) {
        MirInst *next_first = NULL;
        int fits = 1;

        // A later access to the popped word itself would read freed stack
        for (MirInst *inst = first->next; inst != release; inst = inst->next) {
            if (inst->mode == AM_STACK && inst->src.imm < 3) {
                fits = 0;
            }
        }

        if (!fits) {
            break;
        }

        // Each later stack offset moves down by the popped word
        for (MirInst *inst = first->next; inst != release; inst = inst->next) {
            if (inst->mode == AM_STACK) {
                inst->src.imm -= 2;
            }
        }

        first->op = M65_PLA;
        first->mode = AM_IMP;
        first->src = (MirOpnd){0};
        mir_inst_compute_effects(first);
        size -= 2;

        for (MirInst *inst = first->next; inst != release; inst = inst->next) {
            if (inst->op == M65_LDA && inst->mode == AM_STACK && inst->width_req == MW_A16 &&
                !inst->is_volatile && !inst->src.sym && inst->src.imm == 1) {
                next_first = inst;
                break;
            }
        }

        first = next_first;
    }

    return size;
}

// lda 1,s; ...; tsc; clc; adc #n; tcs  ->  pla; ...; tsc; clc; adc #n-2; tcs
// lda 1,s; ...; plx; plx  ->  pla; ...; plx
// A frame word read last pops for the same cost, and the release shrinks or goes away
static void pop_frame_words_on_release(MirFunc *mf)
{
    if (mf->is_interrupt || mf->uses_y_frame) {
        return;
    }

    // A popped word sits below S where an interrupt may overwrite it, so nothing may still
    // reach the frame through a pointer or a copied frame base
    for (uint32_t i = 0; i < mf->slot_count; ++i) {
        if (mf->slots[i].addr_taken) {
            return;
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            const MirInst *carry = inst->next;
            const MirInst *step = carry ? carry->next : NULL;

            // Any tsc other than one that grows or shrinks the frame hands out a frame address
            if (inst->op == M65_TSC &&
                (!carry || (carry->op != M65_CLC && carry->op != M65_SEC) || !step ||
                 (step->op != M65_ADC && step->op != M65_SBC) || step->mode != AM_IMM ||
                 !step->next || step->next->op != M65_TCS)) {
                return;
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *move = block->first; move; move = move->next) {
            MirInst *add = move->next ? move->next->next : NULL;
            MirInst *set = add ? add->next : NULL;
            MirLiveInfo li;
            uint32_t live;
            int32_t size;

            // A run of plx that only drops frame words, with X and the flags unused after it
            if (move->op == M65_PLX && (!move->prev || move->prev->op != M65_PLX)) {
                MirInst *last = move;
                int32_t pulls = 1;

                while (last->next && last->next->op == M65_PLX) {
                    last = last->next;
                    ++pulls;
                }

                compute_liveness(mf, &li);
                live = live_after_inst(mf, &li, block, last);
                free_liveness(&li);

                if (live & (MR_X | MR_NZ)) {
                    move = last;
                    continue;
                }

                size = pop_frame_reads(move, 2 * pulls);

                while (size < 2 * pulls) {
                    MirInst *drop = move;

                    move = move->next;
                    mir_block_remove(block, drop);
                    --pulls;
                }

                if (!move) {
                    break;
                }

                continue;
            }

            if (move->op != M65_TSC || !move->next || move->next->op != M65_CLC || !add ||
                add->op != M65_ADC || add->mode != AM_IMM || add->src.kind != MOP_IMM || add->src.sym ||
                !set || set->op != M65_TCS || add->src.imm < 2 || (add->src.imm & 1)) {
                continue;
            }

            size = pop_frame_reads(move, add->src.imm);

            if (size == add->src.imm) {
                continue;
            }

            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, set);
            free_liveness(&li);

            // The release left A, C and the flags changed, and nothing reads them after
            if (size == 0 && !(live & (MR_A_ALL | MR_NZ | MR_C))) {
                mir_block_remove(block, move->next);
                mir_block_remove(block, add);
                mir_block_remove(block, set);
                mir_block_remove(block, move);
                break;
            }

            if (size == 2 && !(live & (MR_A_ALL | MR_NZ | MR_C))) {
                mir_block_remove(block, move->next);
                mir_block_remove(block, add);
                mir_block_remove(block, set);
                move->op = M65_PLA;
                mir_inst_compute_effects(move);
                continue;
            }

            add->src.imm = size;
            mir_inst_compute_effects(add);
        }
    }
}

static MirBlock *insert_block_at(MirFunc *mf, uint32_t pos, const char *name);

// Recheck a loaded guard at the latch so a taken iteration needs only one branch
static void rotate_loaded_guard_loop(MirFunc *mf)
{
    for (uint32_t hi = 0; hi + 1u < mf->block_count; ++hi) {
        MirBlock *head = mf->blocks[hi];
        MirInst *load = head->first;
        MirInst *exit = load ? load->next : NULL;
        MirInst *work = exit ? exit->next : NULL;
        MirInst *jump = head->last;
        MirInst *reload;
        MirBlock *body;
        int index_guard;
        int waits_for_interrupt;

        if (!head->loop_depth || head->entry_m8 != head->exit_m8 || !load ||
            (load->mode != AM_ABS && load->mode != AM_DP) ||
            !exit || (exit->op != M65_BEQ && exit->op != M65_BNE) ||
            exit->src.kind != MOP_LABEL || exit->src.label_block != hi + 1u ||
            !jump || jump == exit->next || jump->op != M65_BRA ||
            jump->src.kind != MOP_LABEL || jump->src.label_block != hi ||
            has_branch_before(head, jump, hi)) {
            continue;
        }

        index_guard = (load->op == M65_LDX || load->op == M65_LDY) && !load->is_volatile;
        waits_for_interrupt = load->op == M65_LDA && load->width_req == MW_A8 && load->is_volatile &&
            work && work->next == jump && work->op == MP_RAW && work->text && !strcmp(work->text, "    wai");

        if (!index_guard && !waits_for_interrupt) {
            continue;
        }

        body = insert_block_at(mf, hi + 1u, "loop_body");
        body->entry_m8 = head->entry_m8;
        body->exit_m8 = head->exit_m8;
        body->loop_depth = head->loop_depth;

        while (exit->next) {
            MirInst *inst = exit->next;

            mir_block_remove(head, inst);
            mir_block_append(body, inst);
        }

        reload = mir_inst_create(mf, load->op, load->mode, load->width_req, load->src);
        reload->is_volatile = load->is_volatile;
        mir_inst_compute_effects(reload);
        mir_block_insert_before(body, jump, reload);
        jump->op = invert_cond_branch(exit->op);
        jump->src.label_block = body->id;
        mir_inst_compute_effects(jump);
        mir_func_rebuild_cfg(mf);
    }
}

// latch: ...; sta m; bra head | head: lda m; cmp n; bcs exit; body...
//   ->  latch: ...; sta m; cmp n; bcs exit; bra body
// A still holds m after the store, so the one back edge runs the exit test itself and skips the reload
static void test_loop_exit_at_latch(MirFunc *mf)
{
    for (uint32_t hi = 0; hi + 1u < mf->block_count; ++hi) {
        MirBlock *head = mf->blocks[hi];
        MirInst *load = head->first;
        MirInst *compare = load ? load->next : NULL;
        MirInst *exit = compare ? compare->next : NULL;
        MirBlock *latch = NULL;
        MirBlock *body;
        MirInst *jump;
        uint32_t latches = 0;

        if (!head->loop_depth || head->entry_m8 || !load || load->op != M65_LDA ||
            load->width_req != MW_A16 || load->is_volatile || (load->mode != AM_DP && load->mode != AM_ABS) ||
            !compare || compare->op != M65_CMP || compare->is_volatile || !exit || !is_cond_branch(exit->op) ||
            exit->src.kind != MOP_LABEL || exit->src.label_block == hi) {
            continue;
        }

        // Exactly one later block in the loop stores m and jumps back to the test
        for (uint32_t li = hi + 1u; li < mf->block_count; ++li) {
            MirBlock *candidate = mf->blocks[li];
            MirInst *last = candidate->last;
            MirInst *store = last ? last->prev : NULL;

            if (!last || last->op != M65_BRA || last->src.kind != MOP_LABEL || last->src.label_block != hi) {
                continue;
            }

            ++latches;

            if (store && store->op == M65_STA && store->width_req == MW_A16 && !store->is_volatile &&
                store->mode == load->mode && opnd_equal(&store->src, &load->src) && !candidate->exit_m8 &&
                candidate->loop_depth >= head->loop_depth) {
                latch = candidate;
            }
        }

        if (latches != 1u || !latch) {
            continue;
        }

        // The body needs its own label, so split the head right after its exit branch
        if (exit->next) {
            body = insert_block_at(mf, hi + 1u, "loop_body");
            head = mf->blocks[hi];
            latch = NULL;

            while (exit->next) {
                MirInst *inst = exit->next;

                mir_block_remove(head, inst);
                mir_block_append(body, inst);
            }

            body->entry_m8 = head->entry_m8;
            body->exit_m8 = head->exit_m8;
            body->loop_depth = head->loop_depth;
            head->exit_m8 = head->entry_m8;

            for (uint32_t li = hi + 2u; li < mf->block_count && !latch; ++li) {
                MirInst *last = mf->blocks[li]->last;

                if (last && last->op == M65_BRA && last->src.kind == MOP_LABEL && last->src.label_block == hi) {
                    latch = mf->blocks[li];
                }
            }

            if (!latch) {
                mir_func_rebuild_cfg(mf);
                continue;
            }
        } else {
            body = mf->blocks[hi + 1u];
        }

        jump = latch->last;
        mir_block_insert_before(latch, jump,
                                mir_inst_create(mf, compare->op, compare->mode, compare->width_req, compare->src));
        mir_block_insert_before(latch, jump, mir_inst_create(mf, exit->op, exit->mode, exit->width_req, exit->src));
        jump->src.label_block = body->id;
        mir_inst_compute_effects(jump);
        mir_func_rebuild_cfg(mf);
    }
}

static void store_arguments_by_frame_pushes(MirFunc *mf)
{
    MirBlock *entry = mf->blocks[0];
    MirInst *pushes[16];
    uint32_t count = 0;
    uint32_t written = 0; // slots that no longer hold the pushed value
    MirInst *inst = entry->first;
    int a_changed = 0;

    if (mf->is_interrupt || entry->entry_m8) {
        return;
    }

    while (inst && inst->op == M65_PHY) {
        inst = inst->next;
    }

    for (; inst && inst->op == M65_PHA && count < 16u; inst = inst->next) {
        pushes[count++] = inst;
    }

    while (inst && count) {
        MirInst *next = inst->next;
        int slot = -1;

        if (inst->op == M65_STA && inst->mode == AM_STACK && inst->width_req == MW_A16 &&
            !inst->is_volatile && !inst->src.sym &&
            inst->src.imm >= 1 && inst->src.imm < (int32_t)(2u * count) && (inst->src.imm & 1)) {
            slot = (int)(count - 1u - (uint32_t)(inst->src.imm - 1) / 2u);
        }

        if (slot >= 0 && !(written & (1u << slot)) && !a_changed) {
            // Every pha pushed A, so this slot already holds it
            mir_block_remove(entry, inst);
            inst = next;
            continue;
        }

        if (inst->op == M65_TXA && inst->width_req == MW_A16 && next && next->op == M65_STA &&
            next->mode == AM_STACK && next->width_req == MW_A16 && !next->is_volatile &&
            !next->src.sym && next->src.imm >= 1 &&
            next->src.imm < (int32_t)(2u * count) && (next->src.imm & 1)) {
            uint32_t push = count - 1u - (uint32_t)(next->src.imm - 1) / 2u;

            // Push X there instead, since X has not changed since the pushes
            if (!(written & (1u << push))) {
                MirInst *reload;

                pushes[push]->op = M65_PHX;
                mir_inst_compute_effects(pushes[push]);
                written |= 1u << push;
                mir_block_remove(entry, next);
                reload = inst->next;

                while (reload && (reload->op == M65_CLC || reload->op == M65_SEC)) {
                    reload = reload->next;
                }

                // A reload of a slot that still holds the incoming A makes the copy and the reload moot
                if (!a_changed && reload && reload->op == M65_LDA && reload->mode == AM_STACK &&
                    reload->width_req == MW_A16 && !reload->src.sym &&
                    reload->src.imm >= 1 && reload->src.imm < (int32_t)(2u * count) && (reload->src.imm & 1) &&
                    !(written & (1u << (count - 1u - (uint32_t)(reload->src.imm - 1) / 2u))) &&
                    reload->next && !(reload->next->uses & MR_NZ) &&
                    (reload->next->defs & MR_NZ) == MR_NZ) {
                    next = inst->next;
                    mir_block_remove(entry, inst);
                    mir_block_remove(entry, reload);
                    inst = next;
                    continue;
                }

                a_changed = 1;
                inst = inst->next;
                continue;
            }
        }

        if (inst->op == MP_RAW || mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) ||
            inst->op == M65_JSR || inst->op == M65_JSL ||
            ((inst->defs | inst->clobbers) & (MR_X | MR_S)) ||
            (inst->mode == AM_STACK && inst->op != M65_LDA && inst->op != M65_CMP &&
             inst->op != M65_ADC && inst->op != M65_SBC)) {
            break;
        }

        if ((inst->defs | inst->clobbers) & MR_A_ALL) {
            a_changed = 1;
        }

        inst = next;
    }
}

// Add an empty block at layout position pos and renumber the labels behind it
static MirBlock *insert_block_at(MirFunc *mf, uint32_t pos, const char *name)
{
    MirBlock *block = mir_func_add_block(mf, name);
    uint32_t last = mf->block_count - 1u;

    for (uint32_t k = last; k > pos; --k) {
        mf->blocks[k] = mf->blocks[k - 1u];
        mf->blocks[k]->id = k;
    }

    mf->blocks[pos] = block;
    block->id = pos;

    for (uint32_t k = 0; k < mf->block_count; ++k) {
        for (MirInst *inst = mf->blocks[k]->first; inst; inst = inst->next) {
            if (inst->src.kind != MOP_LABEL) {
                continue;
            }

            if (inst->src.label_block == last) {
                inst->src.label_block = pos;
            } else if (inst->src.label_block >= pos && inst->src.label_block < last) {
                ++inst->src.label_block;
            }
        }
    }

    return block;
}

// bxx big; small...; bra join; big: ...; join:  ->  b!xx small; big: ...; bra join; small: ...; join:
// The arm laid out first pays the bra too, which weighs least on the arm with more work
// A small arm that only loads a default value is the common no-else path, so it keeps its place
static void lead_diamonds_with_larger_arm(MirFunc *mf)
{
    for (uint32_t bi = 0; bi + 2u < mf->block_count; ++bi) {
        MirBlock *head = mf->blocks[bi];
        MirBlock *big = mf->blocks[bi + 1u];
        MirBlock *join = mf->blocks[bi + 2u];
        MirInst *exit = head->last;
        MirInst *branch = NULL;
        MirBlock *small;
        uint32_t small_count = 0;
        int small_stores = 0;
        int plain = 1;

        if (!exit || exit->op != M65_BRA || exit->src.kind != MOP_LABEL || exit->src.label_block != join->id ||
            big->pred_count != 1u || join->pred_count != 2u || big->loop_depth ||
            (big->last && (mir_op_is_branch(big->last->op) || mir_op_is_terminator(big->last->op))) ||
            big->exit_m8 != head->exit_m8) {
            continue;
        }

        // The small arm runs from the branch to big up to the bra, with no other branch
        for (MirInst *inst = exit->prev; inst; inst = inst->prev) {
            if (mir_op_is_branch(inst->op)) {
                branch = inst;
                break;
            }

            if (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) {
                small_stores = 1;
            }

            ++small_count;
        }

        if (!branch || !is_cond_branch(branch->op) || branch->src.kind != MOP_LABEL ||
            branch->src.label_block != big->id || !small_count || !small_stores ||
            big->inst_count <= small_count + 1u) {
            continue;
        }

        for (MirInst *inst = head->first; inst != branch; inst = inst->next) {
            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                (inst->src.label_block == big->id || inst->src.label_block == join->id)) {
                plain = 0;
            }
        }

        if (!plain) {
            continue;
        }

        small = insert_block_at(mf, bi + 2u, "small_arm");
        small->entry_m8 = big->entry_m8;
        small->exit_m8 = head->exit_m8;

        while (branch->next != exit) {
            MirInst *inst = branch->next;

            mir_block_remove(head, inst);
            mir_block_append(small, inst);
        }

        mir_block_remove(head, exit);
        mir_block_append(big, exit);
        head->exit_m8 = big->entry_m8;
        branch->op = invert_cond_branch(branch->op);
        branch->src.label_block = small->id;
        mir_inst_compute_effects(branch);
        mir_func_rebuild_cfg(mf);
        bi += 2u;
    }
}

// Let a second guard fall through to the work when either guard takes the same short return
static void fall_through_paired_guards(MirFunc *mf)
{
    for (uint32_t bi = 0; bi + 2u < mf->block_count; ++bi) {
        MirBlock *head = mf->blocks[bi];
        MirBlock *small = mf->blocks[bi + 1u];
        MirBlock *work = mf->blocks[bi + 2u];
        MirInst *last = head->last;
        unsigned distance = 0;
        int shared_exit = 0;

        if (head->loop_depth || head->succ_count != 2u ||
            !last || !is_cond_branch(last->op) || last->src.kind != MOP_LABEL ||
            last->src.label_block != work->id || small->pred_count != 1u ||
            work->pred_count != 1u || small->preds[0] != bi || work->preds[0] != bi ||
            small->succ_count || work->succ_count || small->entry_m8 != work->entry_m8 ||
            !small->last || !work->last || small->last->op != M65_RTS || work->last->op != M65_RTS ||
            small->inst_count > 4u || work->inst_count <= small->inst_count) {
            continue;
        }

        for (const MirInst *inst = head->first; inst && inst != last; inst = inst->next) {
            if (is_cond_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block == small->id) {
                shared_exit = 1;
            }

            distance += layout_inst_bytes(inst);
        }

        for (const MirInst *inst = work->first; inst; inst = inst->next) {
            distance += layout_inst_bytes(inst);
        }

        if (!shared_exit || distance > 116u) {
            continue;
        }

        mf->blocks[bi + 1u] = work;
        mf->blocks[bi + 2u] = small;
        work->id = bi + 1u;
        small->id = bi + 2u;

        for (uint32_t k = 0; k < mf->block_count; ++k) {
            for (MirInst *inst = mf->blocks[k]->first; inst; inst = inst->next) {
                if (inst->src.kind == MOP_LABEL && inst->src.label_block == work->id) {
                    inst->src.label_block = small->id;
                } else if (inst->src.kind == MOP_LABEL && inst->src.label_block == small->id) {
                    inst->src.label_block = work->id;
                }
            }
        }

        last->op = invert_cond_branch(last->op);
        last->src.label_block = small->id;
        mir_inst_compute_effects(last);
        mir_func_rebuild_cfg(mf);
    }
}

// Recover the low byte of a biased guard input in A instead of loading it again from the stack
static void reuse_biased_guard_byte(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 0; bi + 1u < mf->block_count; ++bi) {
        MirBlock *head = mf->blocks[bi];
        MirBlock *body = mf->blocks[bi + 1u];
        MirInst *branch = head->last;
        MirInst *compare = branch ? branch->prev : NULL;
        MirInst *add = compare ? compare->prev : NULL;
        MirInst *source = add ? add->prev : NULL;
        MirInst *narrow = body->first;
        MirInst *load = narrow ? narrow->next : NULL;
        MirLiveInfo live;
        const int unchanged = -2;
        int carry = unchanged;
        uint32_t after;

        if (!source || !load || pinned[body->id] || body->pred_count != 1u || body->preds[0] != bi ||
            block_edges_to(mf, head, body->id) != 1u ||
            branch->op != M65_BCS || branch->src.kind != MOP_LABEL || branch->src.label_block == body->id ||
            compare->op != M65_CMP || compare->mode != AM_IMM || compare->width_req != MW_A16 ||
            add->op != M65_ADC || add->mode != AM_IMM || add->width_req != MW_A16 ||
            add->src.sym || add->src.imm <= 0 || add->src.imm > 255 ||
            source->op != M65_LDA || source->mode != AM_STACK || source->width_req != MW_A16 ||
            source->is_volatile || load->is_volatile || load->op != M65_LDA || load->mode != AM_STACK ||
            load->width_req != MW_A8 || !opnd_equal(&load->src, &source->src) ||
            narrow->op != M65_SEP || narrow->mode != AM_IMM || narrow->src.imm != 0x20) {
            continue;
        }

        // The original add and the inverse on the guard's fallthrough both start with carry clear
        for (const MirInst *inst = source->prev; inst && carry == unchanged; inst = inst->prev) {
            carry = carry_on_fallthrough(inst, unchanged);
        }

        if (carry != 0) {
            continue;
        }

        compute_liveness(mf, &live);
        after = live_after_inst(mf, &live, body, load);
        free_liveness(&live);

        if (after & (MR_C | MR_V)) {
            continue;
        }

        load->op = M65_SBC;
        load->mode = AM_IMM;
        load->src = mop_imm(add->src.imm - 1);
        load->is_frame_access = 0;
        mir_inst_compute_effects(load);
    }
}

// Each arm can use its immediate directly instead of passing it through a scratch word
static void apply_selected_immediates(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *join = mf->blocks[bi];
        MirInst *clear = join->first;
        MirInst *base = clear ? clear->next : NULL;
        MirInst *add = base ? base->next : NULL;
        MirInst *stores[2];
        MirLiveInfo li;
        uint64_t live;

        if (pinned[bi] || join->pred_count != 2u || !is_private_word(add) ||
            !((add->op == M65_ADC && clear->op == M65_CLC) ||
              (add->op == M65_SBC && clear->op == M65_SEC)) ||
            !(base->op == M65_TXA || base->op == M65_TYA ||
              (base->op == M65_LDA && is_private_word(base) &&
               !(dp_operand_bytes(&base->src, 2u) & dp_operand_bytes(&add->src, 2u)))) ||
            base->width_req != MW_A16) {
            continue;
        }

        for (uint32_t i = 0; i < 2u; ++i) {
            MirInst *store = NULL;
            const MirInst *load;

            if (join->preds[i] != bi) {
                store = join_value_producer(mf, join->preds[i], bi, 0);
            }

            load = store ? store->prev : NULL;
            stores[i] = NULL;

            if (is_private_word(store) && store->op == M65_STA && opnd_equal(&store->src, &add->src) &&
                load && load->op == M65_LDA && load->mode == AM_IMM && load->width_req == MW_A16 &&
                load->src.kind == MOP_IMM && !load->src.sym && !load->is_volatile) {
                stores[i] = store;
            }
        }

        if (!stores[0] || !stores[1]) {
            continue;
        }

        compute_liveness(mf, &li);
        live = dp_live_after(mf, join, add, &li);
        free_liveness(&li);

        if (live & dp_operand_bytes(&add->src, 2u)) {
            continue;
        }

        for (uint32_t i = 0; i < 2u; ++i) {
            MirBlock *arm = mf->blocks[join->preds[i]];
            MirInst *store = stores[i];
            MirInst *load = store->prev;

            mir_block_insert_before(arm, load, mir_inst_create(mf, clear->op, AM_IMP, MW_ANY, mop_none()));
            mir_block_insert_before(arm, load, mir_inst_create(mf, base->op, base->mode, MW_A16, base->src));
            load->op = add->op;
            mir_inst_compute_effects(load);
            mir_block_remove(arm, store);
        }

        mir_block_remove(join, clear);
        mir_block_remove(join, base);
        mir_block_remove(join, add);
    }
}

// Test a few bits without moving the full index out of A and back
static void keep_masked_index_in_a(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *test = block->first; test; test = test->next) {
            MirInst *save = test->prev;
            MirInst *mask = save ? save->prev : NULL;
            MirInst *skip = test->next;
            MirInst *reload = skip ? skip->next : NULL;
            MirLiveInfo live;
            uint32_t after;
            uint32_t on_skip;

            if (test->op != M65_AND || test->mode != AM_IMM || test->width_req != MW_A16 ||
                test->src.sym || !save || save->op != M65_TAX || save->width_req != MW_A16 ||
                !reload || reload->op != M65_TXA || reload->width_req != MW_A16 ||
                skip->op != M65_BEQ || skip->src.kind != MOP_LABEL) {
                continue;
            }

            compute_liveness(mf, &live);
            after = live_after_inst(mf, &live, block, reload);
            on_skip = live.reg_in[skip->src.label_block];
            free_liveness(&live);

            if ((after & (MR_X | MR_NZ)) || (on_skip & (MR_A_ALL | MR_N | MR_X))) {
                continue;
            }

            test->op = M65_BIT;
            mir_inst_compute_effects(test);
            mir_block_remove(block, save);
            mir_block_remove(block, reload);

            if (mask && mask->op == M65_AND && mask->mode == AM_IMM &&
                mask->width_req == MW_A16 && !mask->src.sym &&
                !(test->src.imm & ~mask->src.imm)) {
                mir_block_remove(block, mask);
                mir_block_insert_after(block, skip, mask);
            }
        }
    }
}

// Save and restore X only inside the guarded arm that replaces it
static void sink_guarded_spill(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 0; bi + 1u < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        MirBlock *join = mf->blocks[bi + 1u];
        MirInst *save = block->first;
        MirInst *reload = join->first;
        MirInst *guard = NULL;
        MirLiveInfo live;
        uint64_t bytes;
        uint32_t after;
        int changes_x = 0;

        if (!save || !reload || pinned[join->id] || join->pred_count != 1u ||
            join->preds[0] != bi || block_edges_to(mf, block, join->id) != 2u ||
            save->op != M65_STX || save->mode != AM_DP || save->src.kind != MOP_DP_SLOT ||
            save->src.dp_addr < 2u || save->src.dp_addr > 32u || (save->src.dp_addr & 1u) ||
            save->is_volatile || reload->op != M65_LDX || reload->mode != AM_DP ||
            reload->is_volatile || !opnd_equal(&save->src, &reload->src)) {
            continue;
        }

        for (MirInst *inst = save->next; inst; inst = inst->next) {
            uint32_t effects = inst->defs | inst->clobbers;

            if (inst->op == MP_RAW || inst->op == MP_CALL || inst->op == M65_JSR || inst->op == M65_JSL ||
                mir_op_is_terminator(inst->op) || ((effects | inst->uses) & (save->defs & MR_ALL_DP))) {
                guard = NULL;
                break;
            }

            if (mir_op_is_branch(inst->op)) {
                if (guard || !is_cond_branch(inst->op) || inst->src.kind != MOP_LABEL ||
                    inst->src.label_block != join->id || changes_x) {
                    guard = NULL;
                    break;
                }

                guard = inst;
            }

            changes_x |= (effects & MR_X) != 0u;
        }

        if (!guard || !changes_x) {
            continue;
        }

        compute_liveness(mf, &live);
        after = live_after_inst(mf, &live, join, reload);
        bytes = dp_live_after(mf, join, reload, &live);
        free_liveness(&live);

        if ((after & MR_NZ) || (bytes & dp_operand_bytes(&save->src, 2u))) {
            continue;
        }

        mir_block_remove(block, save);
        mir_block_insert_after(block, guard, save);
        mir_block_remove(join, reload);
        mir_block_append(block, reload);
    }
}

// With a known first index, branch directly from the latch instead of jumping to a top test
static void rotate_fixed_index_test(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 1; bi + 2u < mf->block_count; ++bi) {
        MirBlock *entry = mf->blocks[bi - 1u];
        MirBlock *head = mf->blocks[bi];
        MirInst *seed = entry->last;
        MirInst *compare = head->first;
        MirInst *guard = compare ? compare->next : NULL;
        MirBlock *latch;
        MirInst *jump;
        uint32_t done;

        if (!guard || !seed || !head->loop_depth || pinned[bi] ||
            head->pred_count != 2u || block_edges_to(mf, entry, bi) != 1u ||
            seed->op != M65_LDX || seed->mode != AM_IMM || seed->src.kind != MOP_IMM ||
            seed->src.sym || compare->op != M65_CPX || compare->mode != AM_IMM ||
            compare->src.kind != MOP_IMM || compare->src.sym ||
            (uint16_t)seed->src.imm >= (uint16_t)compare->src.imm ||
            guard->op != M65_BCS || guard->src.kind != MOP_LABEL) {
            continue;
        }

        done = guard->src.label_block;

        if (done <= bi + 1u || done >= mf->block_count) {
            continue;
        }

        latch = mf->blocks[done - 1u];
        jump = latch->last;

        if (!jump || latch->loop_depth != head->loop_depth || latch->exit_m8 != head->entry_m8 ||
            jump->op != M65_BRA || jump->src.kind != MOP_LABEL ||
            jump->src.label_block != bi || block_edges_to(mf, latch, bi) != 1u) {
            continue;
        }

        // Both incoming edges run the same compare, so the first body instruction sees the same flags
        mir_block_insert_before(latch, jump,
                               mir_inst_create(mf, compare->op, compare->mode, compare->width_req, compare->src));
        jump->op = M65_BCC;
        mir_inst_compute_effects(jump);
        mir_block_remove(head, guard);
        mir_block_remove(head, compare);
        mir_block_append(entry, compare);
        mir_func_rebuild_cfg(mf);
    }
}

// The unsigned entry test must bound the very same word we double in Y
static MirInst *guarded_word_start(const MirFunc *mf, const MirBlock *pre, const MirInst *limit, uint64_t slot)
{
    const MirBlock *guard = mf->blocks[pre->id - 1u];
    const MirInst *skip = guard->last;
    MirInst *test = skip ? skip->prev : NULL;
    const MirInst *load = pre->last;

    if (!test || skip->op != M65_BCS || skip->src.kind != MOP_LABEL ||
        skip->src.label_block <= pre->id || skip->src.label_block >= mf->block_count ||
        test->op != M65_CMP || test->mode != AM_IMM ||
        test->width_req != MW_A16 || !opnd_equal(&test->src, &limit->src) ||
        pre->pred_count != 1u || block_edges_to(mf, guard, pre->id) != 1u) {
        return NULL;
    }

    for (const MirInst *inst = load->prev; inst; inst = inst->prev) {
        if (inst->op != M65_PHY && !(is_private_word(inst) && inst->op == M65_STZ &&
            !(dp_operand_bytes(&inst->src, 2u) & slot))) {
            return NULL;
        }
    }

    for (MirInst *inst = test->prev; inst; inst = inst->prev) {
        if (inst->op == M65_STA && is_private_word(inst) && opnd_equal(&inst->src, &load->src)) {
            return inst;
        }

        if (inst->op != M65_STX || inst->mode != AM_DP || inst->src.kind != MOP_DP_SLOT ||
            (dp_operand_bytes(&inst->src, 2u) & slot)) {
            break;
        }
    }

    return NULL;
}

// Every path must carry Y unchanged to the step, with no other use of the old counter
static int word_index_survives(MirFunc *mf, MirBlock *head, MirBlock *latch,
                               const uint8_t *pinned, uint64_t slot)
{
    for (uint32_t bi = head->id; bi <= latch->id; ++bi) {
        MirBlock *block = mf->blocks[bi];

        if (pinned[bi]) {
            return 0;
        }

        for (uint32_t i = 0; i < block->pred_count; ++i) {
            uint32_t pred = block->preds[i];

            if (bi == head->id ? (pred != bi - 1u && pred != latch->id) :
                (pred < head->id || pred >= bi)) {
                return 0;
            }
        }

        if (block == latch) {
            break;
        }

        for (MirInst *inst = block->first; inst; inst = inst->next) {
            uint32_t defs, uses;
            uint64_t written, read;

            if (inst == head->first->next) {
                continue;
            }

            inst_liveness_du(mf, inst, &defs, &uses);
            dp_liveness_bytes(inst, defs, uses, &written, &read);

            if ((defs & MR_Y) || ((written | read) & slot) || inst->op == MP_RAW ||
                inst->op == MP_CALL || inst->op == M65_JSR || inst->op == M65_JSL ||
                mir_op_is_terminator(inst->op) || (mir_op_is_branch(inst->op) &&
                (inst->src.kind != MOP_LABEL || inst->src.label_block <= bi ||
                 inst->src.label_block > latch->id))) {
                return 0;
            }
        }
    }

    return 1;
}

// Count bytes in Y instead of reloading and doubling a word index on every trip
static void step_word_index_in_y(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 3; bi < mf->block_count; ++bi) {
        MirBlock *latch = mf->blocks[bi];
        MirInst *step = latch->first;
        MirInst *load = step ? step->next : NULL;
        MirInst *limit = load ? load->next : NULL;
        MirInst *back = limit ? limit->next : NULL;
        MirLiveInfo live;
        int usable;

        if (!back || back->op != M65_BCC || back->src.kind != MOP_LABEL ||
            back->src.label_block < 2u || back->src.label_block >= bi ||
            !is_private_word(step) || step->op != M65_INC || !is_private_word(load) ||
            load->op != M65_LDA || !opnd_equal(&step->src, &load->src) ||
            limit->op != M65_CMP || limit->width_req != MW_A16 || limit->mode != AM_IMM ||
            limit->src.kind != MOP_IMM || limit->src.sym || limit->src.imm <= 0 || limit->src.imm > 32767) {
            continue;
        }

        MirBlock *head = mf->blocks[back->src.label_block];
        MirBlock *pre = mf->blocks[head->id - 1u];
        MirBlock *guard = mf->blocks[pre->id - 1u];
        MirInst *seed;
        MirInst *shift = head->first;
        MirInst *save = shift ? shift->next : NULL;
        uint64_t slot = dp_operand_bytes(&step->src, 2u);

        if (!save || shift->op != M65_ASL || shift->mode != AM_ACC || shift->width_req != MW_A16 ||
            save->op != M65_TAY || !save->next || save->next->op != M65_TYX ||
            !save->next->next || save->next->next->op != M65_LDA || save->next->next->width_req != MW_A16 ||
            pinned[pre->id] || !is_private_word(pre->last) || pre->last->op != M65_LDA ||
            !opnd_equal(&pre->last->src, &step->src)) {
            continue;
        }

        compute_liveness(mf, &live);
        seed = guarded_word_start(mf, pre, limit, slot);
        usable = seed && !(live.dp_in[guard->last->src.label_block] & slot) &&
                 word_index_survives(mf, head, latch, pinned, slot) &&
                 !(live_after_inst(mf, &live, latch, back) & (MR_A_ALL | MR_Y | MR_NZ)) &&
                 !(dp_live_after(mf, latch, back, &live) & slot);
        free_liveness(&live);

        if (!usable) {
            continue;
        }

        mir_block_remove(guard, seed);
        mir_block_remove(pre, pre->last);
        mir_block_remove(head, shift);
        mir_block_remove(head, save);
        mir_block_append(pre, shift);
        mir_block_append(pre, save);
        mir_block_insert_before(latch, step, mir_inst_create(mf, M65_INY, AM_IMP, MW_ANY, mop_none()));
        mir_block_insert_before(latch, step, mir_inst_create(mf, M65_INY, AM_IMP, MW_ANY, mop_none()));
        mir_block_remove(latch, step);
        mir_block_remove(latch, load);
        limit->op = M65_CPY;
        limit->width_req = MW_ANY;
        limit->src.imm *= 2;
        mir_inst_compute_effects(limit);
    }
}

// Keep the outer cursor in Y and spill it only when the inner copy changes Y
static void retain_outer_copy_cursor(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 1; bi + 4u < mf->block_count; ++bi) {
        MirBlock *pre = mf->blocks[bi - 1u];
        MirBlock *head = mf->blocks[bi];
        MirBlock *copy = mf->blocks[bi + 1u];
        MirBlock *restore = mf->blocks[bi + 2u];
        MirBlock *skip = mf->blocks[bi + 3u];
        MirBlock *latch = mf->blocks[bi + 4u];
        MirInst *read = head->first;
        MirInst *cursor = head->last;
        MirInst *join = restore->last;
        MirInst *advance = latch->first;
        MirInst *reload = advance ? advance->next : NULL;
        MirInst *compare = reload ? reload->next : NULL;
        MirInst *branch = compare ? compare->next : NULL;
        MirInst *seed = NULL;
        MirLiveInfo live;
        uint64_t slot;
        int usable = 1;

        if (!head->loop_depth || copy->loop_depth <= head->loop_depth ||
            pinned[bi] || pinned[copy->id] || pinned[restore->id] ||
            pinned[skip->id] || pinned[latch->id] || head->pred_count != 2u ||
            pre->succ_count != 1u || block_edges_to(mf, pre, bi) != 1u ||
            head->succ_count != 2u || block_edges_to(mf, head, copy->id) != 1u ||
            !block_edges_to(mf, head, skip->id) || copy->pred_count != 2u ||
            copy->succ_count != 2u || block_edges_to(mf, copy, copy->id) != 1u ||
            block_edges_to(mf, copy, restore->id) != 1u || !copy->first || copy->first->op != M65_TYX ||
            restore->pred_count != 1u || restore->succ_count != 1u || !join ||
            join->op != M65_BRA || join->src.kind != MOP_LABEL || join->src.label_block != latch->id ||
            skip->pred_count != 1u || skip->succ_count != 1u || block_edges_to(mf, skip, latch->id) != 1u ||
            latch->pred_count != 2u || !branch || branch->op != M65_BNE ||
            branch->src.kind != MOP_LABEL || branch->src.label_block != bi ||
            block_edges_to(mf, latch, bi) != 1u || !cursor ||
            cursor->op != M65_LDY || cursor->mode != AM_DP || cursor->is_volatile ||
            !is_private_word(advance) || advance->op != M65_INC ||
            !is_private_word(reload) || reload->op != M65_LDA ||
            !opnd_equal(&advance->src, &cursor->src) || !opnd_equal(&reload->src, &cursor->src) ||
            compare->op != M65_CMP || compare->mode != AM_IMM || compare->width_req != MW_A16) {
            continue;
        }

        if (read && read->op == M65_SEP) {
            read = read->next;
        }

        if (!read || read->op != M65_LDA || read->mode != AM_IND_DP || read->width_req != MW_A8 ||
            read->is_volatile || !opnd_equal(&read->src, &cursor->src)) {
            continue;
        }

        slot = dp_operand_bytes(&cursor->src, 2u);

        for (MirInst *scan = pre->last; scan; scan = scan->prev) {
            if (is_private_word(scan) && scan->op == M65_STA && opnd_equal(&scan->src, &cursor->src)) {
                seed = scan;
                break;
            }

            if ((scan->uses | inst_extra_reg_uses(mf, scan) | inst_all_reg_defs(scan)) & MR_Y ||
                scan->op == MP_RAW || mir_op_is_branch(scan->op)) {
                break;
            }
        }

        if (!seed || !seed->prev || seed->prev->op != M65_LDA ||
            seed->prev->mode != AM_IMM || seed->prev->width_req != MW_A16 ||
            has_branch_before(pre, seed, bi)) {
            continue;
        }

        // The cursor slot has no other readers, and Y is free on the outer path
        for (uint32_t b = pre->id; b <= latch->id && usable; ++b) {
            for (const MirInst *scan = mf->blocks[b]->first; scan; scan = scan->next) {
                uint32_t defs, uses;
                uint64_t def_bytes, use_bytes;

                if (scan == seed || scan == read || scan == cursor || scan == advance || scan == reload) {
                    continue;
                }

                if (b == latch->id && scan == branch) {
                    break;
                }

                inst_liveness_du(mf, scan, &defs, &uses);
                dp_liveness_bytes(scan, defs, uses, &def_bytes, &use_bytes);

                if (((def_bytes | use_bytes) & slot) || scan->op == MP_RAW ||
                    ((b == bi || b == skip->id) && ((defs | uses) & MR_Y))) {
                    usable = 0;
                    break;
                }
            }
        }

        if (!usable) {
            continue;
        }

        compute_liveness(mf, &live);
        usable = !(live_after_inst(mf, &live, latch, branch) & (MR_A_ALL | MR_Y)) &&
                 !(dp_live_after(mf, latch, branch, &live) & slot);
        free_liveness(&live);

        if (!usable) {
            continue;
        }

        seed->op = M65_TAY;
        seed->mode = AM_IMP;
        seed->src = mop_none();
        mir_inst_compute_effects(seed);

        read->mode = AM_ABS_Y;
        read->src = mop_sym("$0000", 0, 0, 0);
        mir_inst_compute_effects(read);

        cursor->op = M65_STY;
        mir_inst_compute_effects(cursor);
        mir_block_insert_before(restore, join, mir_inst_create(mf, M65_LDY, AM_DP, MW_ANY, cursor->src));

        advance->op = M65_INY;
        advance->mode = AM_IMP;
        advance->width_req = MW_ANY;
        advance->src = mop_none();
        mir_inst_compute_effects(advance);
        mir_block_remove(latch, reload);
        compare->op = M65_CPY;
        compare->width_req = MW_ANY;
        mir_inst_compute_effects(compare);
    }
}

// Use the incoming value before checking the quota for work in the inner loop
static void delay_loop_quota_check(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 1; bi < mf->block_count; ++bi) {
        MirBlock *head = mf->blocks[bi];
        MirBlock *entry = mf->blocks[bi - 1u];
        MirInst *quota = head->first;
        MirInst *limit = quota ? quota->next : NULL;
        MirInst *full = limit ? limit->next : NULL;
        MirInst *reload = full ? full->next : NULL;
        MirInst *compare = reload ? reload->next : NULL;
        MirInst *skip = compare ? compare->next : NULL;
        MirInst *advance = skip ? skip->next : NULL;
        MirInst *back = head->last;
        MirInst *save = entry->last;
        MirLiveInfo live;
        uint64_t bytes;
        int dead_on_exit;

        if (pinned[bi] || head->loop_depth < 2u || head->pred_count != 2u || !advance || !back ||
            (head->preds[0] != bi && head->preds[1] != bi) ||
            block_edges_to(mf, entry, bi) != 1u || has_branch_before(entry, save, bi) ||
            !is_private_word(save) || save->op != M65_STA ||
            !is_private_word(quota) || quota->op != M65_LDA ||
            limit->op != M65_CMP || limit->mode != AM_IMM || limit->width_req != MW_A16 ||
            limit->src.kind != MOP_IMM || limit->src.sym || limit->src.imm <= 0 || limit->src.imm > 255 ||
            full->op != M65_BCS || full->src.kind != MOP_LABEL ||
            !is_private_word(reload) || reload->op != M65_LDA || !opnd_equal(&reload->src, &save->src) ||
            !is_private_word(compare) || compare->op != M65_CMP ||
            skip->op != M65_BCS || skip->src.kind != MOP_LABEL ||
            skip->src.label_block != full->src.label_block || skip->src.label_block == bi ||
            skip->src.label_block >= mf->block_count ||
            !is_private_word(advance) || advance->op != M65_INC || !opnd_equal(&advance->src, &quota->src) ||
            back->op != M65_BRA || back->src.kind != MOP_LABEL || back->src.label_block != bi ||
            block_edges_to(mf, head, bi) != 1u) {
            continue;
        }

        bytes = dp_operand_bytes(&save->src, 2u);

        if (bytes & (dp_operand_bytes(&quota->src, 2u) | dp_operand_bytes(&compare->src, 2u))) {
            continue;
        }

        compute_liveness(mf, &live);
        // Both taken branches set carry and both passing checks clear it
        dead_on_exit = !(live.dp_in[skip->src.label_block] & bytes) &&
                       !(live.reg_in[skip->src.label_block] & (MR_A_ALL | MR_NZ)) &&
                       !(live_after_inst(mf, &live, head, skip) & (MR_A_ALL | MR_NZ));
        free_liveness(&live);

        if (!dead_on_exit) {
            continue;
        }

        // The common exit can compare A directly and skips both the spill and the quota check
        mir_block_remove(entry, save);
        mir_block_remove(head, reload);
        mir_block_remove(head, compare);
        mir_block_remove(head, skip);
        mir_block_insert_before(head, quota, compare);
        mir_block_insert_before(head, quota, skip);
        mir_block_insert_before(head, quota, save);
        mir_block_insert_before(head, back, reload);
    }
}

// Compare the same loaded coordinate against both private bounds without parking or reloading it
static void keep_word_between_bounds(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 0; bi + 1u < mf->block_count; ++bi) {
        MirBlock *first = mf->blocks[bi];
        MirBlock *second = mf->blocks[bi + 1u];
        MirInst *minimum_store = first->last;
        MirInst *minimum_branch = minimum_store ? minimum_store->prev : NULL;
        MirInst *minimum_compare = minimum_branch ? minimum_branch->prev : NULL;
        MirInst *park = minimum_compare ? minimum_compare->prev : NULL;
        MirInst *load = second->first;
        MirInst *compare = load ? load->next : NULL;
        MirInst *branch = compare ? compare->next : NULL;
        MirInst *reload = branch ? branch->next : NULL;
        MirInst *store = reload ? reload->next : NULL;
        MirInst *back = store ? store->next : NULL;
        MirLiveInfo live;
        uint32_t successor;
        uint32_t registers;
        uint64_t bytes;

        if (!park || !back || back != second->last || !first->loop_depth || pinned[second->id] ||
            second->pred_count != 1u || second->preds[0] != bi ||
            block_edges_to(mf, first, second->id) != 2u ||
            !is_private_word(minimum_store) || minimum_store->op != M65_STA ||
            minimum_branch->op != M65_BCS || minimum_branch->src.kind != MOP_LABEL ||
            minimum_branch->src.label_block != second->id ||
            !is_private_word(minimum_compare) || minimum_compare->op != M65_CMP ||
            !opnd_equal(&minimum_compare->src, &minimum_store->src) ||
            !is_private_word(park) || park->op != M65_STA ||
            !is_private_word(load) || load->op != M65_LDA ||
            !is_private_word(compare) || compare->op != M65_CMP ||
            branch->op != M65_BCS || branch->src.kind != MOP_LABEL ||
            !is_private_word(reload) || reload->op != M65_LDA ||
            !is_private_word(store) || store->op != M65_STA ||
            back->op != M65_BRA || back->src.kind != MOP_LABEL ||
            back->src.label_block != branch->src.label_block || back->src.label_block > bi ||
            !opnd_equal(&load->src, &store->src) || !opnd_equal(&park->src, &compare->src) ||
            !opnd_equal(&park->src, &reload->src) ||
            opnd_equal(&park->src, &minimum_store->src) || opnd_equal(&park->src, &store->src)) {
            continue;
        }

        compute_liveness(mf, &live);
        successor = back->src.label_block;
        registers = live.reg_in[successor];
        bytes = live.dp_in[successor];
        free_liveness(&live);

        if ((registers & (MR_A_ALL | MR_FLAGS)) || (bytes & dp_operand_bytes(&park->src, 2u))) {
            continue;
        }

        // On a tie, storing the same value in the private maximum slot has no observable effect
        compare->src = load->src;
        branch->op = M65_BCC;
        mir_inst_compute_effects(compare);
        mir_inst_compute_effects(branch);
        mir_block_remove(first, park);
        mir_block_remove(second, load);
        mir_block_remove(second, reload);
    }
}

// bne arm; rts; arm: ...; rts  ->  beq done; arm: ...; done: rts
// The guarded work falls through like the source, and one return byte goes away
static void fall_into_final_guarded_arm(MirFunc *mf)
{
    uint32_t n = mf->block_count;
    MirBlock *block;
    MirBlock *arm;
    MirBlock *done;
    MirInst *ret;
    MirInst *guard;
    MirInst *arm_ret;

    if (n < 2u) {
        return;
    }

    block = mf->blocks[n - 2u];
    arm = mf->blocks[n - 1u];
    ret = block->last;
    guard = ret ? ret->prev : NULL;
    arm_ret = arm->last;

    if (!guard || (ret->op != M65_RTS && ret->op != M65_RTL) || !is_cond_branch(guard->op) ||
        guard->src.kind != MOP_LABEL || guard->src.label_block != arm->id ||
        arm->pred_count != 1u || arm->preds[0] != block->id ||
        !arm_ret || arm_ret->op != ret->op || arm_ret == arm->first ||
        block->exit_m8 != arm->exit_m8) {
        return;
    }

    done = mir_func_add_block(mf, "guard_done");
    done->entry_m8 = arm->exit_m8;
    done->exit_m8 = arm->exit_m8;
    mir_block_remove(arm, arm_ret);
    mir_block_append(done, arm_ret);
    mir_block_remove(block, ret);
    guard->op = invert_cond_branch(guard->op);
    guard->src.label_block = done->id;
    mir_inst_compute_effects(guard);
    mir_func_rebuild_cfg(mf);
}

// A guarded update can keep its word in A through the store, bit test, and step
static int keep_guarded_step_in_a(MirFunc *mf, MirBlock *block, MirInst *copy)
{
    MirInst *save = copy->next;
    MirInst *test = save ? save->next : NULL;
    MirInst *branch = test ? test->next : NULL;
    MirInst *step = branch ? branch->next : NULL;
    MirInst *write = step;
    MirLiveInfo li;

    if (copy->op != M65_TAX || copy->width_req != MW_A16 || !save || save->op != M65_STA ||
        save->width_req != MW_A16 || (save->mode != AM_DP && save->mode != AM_ABS) ||
        !test || test->op != M65_BIT || test->mode != AM_IMM || test->width_req != MW_A16 ||
        !branch || (branch->op != M65_BNE && branch->op != M65_BEQ) ||
        branch->src.kind != MOP_LABEL || branch->src.label_block >= mf->block_count ||
        branch->src.label_block == block->id ||
        !step || step->op != M65_INX) {
        return 0;
    }

    while (write && write->op == M65_INX) {
        write = write->next;
    }

    MirInst *compare = write ? write->next : NULL;

    if (!write || write->op != M65_STX || write->mode != save->mode ||
        !opnd_equal(&write->src, &save->src) || !compare || compare->op != M65_CPX ||
        compare->mode != AM_IMM) {
        return 0;
    }

    compute_liveness(mf, &li);
    uint32_t live = live_after_inst(mf, &li, block, compare);
    uint32_t taken = li.reg_in[branch->src.label_block];
    free_liveness(&li);

    if ((live & (MR_A_ALL | MR_X)) || (taken & (MR_X | MR_N))) {
        return 0;
    }

    for (MirInst *inst = step; inst != write; inst = inst->next) {
        inst->op = M65_INC;
        inst->mode = AM_ACC;
        inst->width_req = MW_A16;
        mir_inst_compute_effects(inst);
    }

    write->op = M65_STA;
    write->width_req = MW_A16;
    compare->op = M65_CMP;
    compare->width_req = MW_A16;
    mir_inst_compute_effects(write);
    mir_inst_compute_effects(compare);
    mir_block_remove(block, copy);
    return 1;
}

// The private index can be loaded without disturbing the byte mask already in A
static void use_parked_mask_in_a(MirBlock *block, MirInst *logic)
{
    MirInst *load = logic->prev;
    MirInst *index = load ? load->prev : NULL;
    MirInst *store = index ? index->prev : NULL;

    if ((logic->op != M65_AND && logic->op != M65_ORA && logic->op != M65_EOR) ||
        logic->width_req != MW_A8 || logic->mode != AM_DP || logic->src.kind != MOP_DP_SLOT ||
        logic->is_volatile || !load || load->op != M65_LDA || load->mode != AM_ABS_X ||
        load->width_req != MW_A8 || load->is_volatile || !index || index->op != M65_LDX ||
        !store || store->op != M65_STA || store->mode != AM_DP || store->src.kind != MOP_DP_SLOT ||
        !mir_dp_access_mask(&store->src, 1u) || store->width_req != MW_A8 || store->is_volatile ||
        !opnd_equal(&logic->src, &store->src)) {
        return;
    }

    logic->mode = load->mode;
    logic->src = load->src;
    mir_inst_compute_effects(logic);
    mir_block_remove(block, load);
}

// Park both words for later use without copying an index through A to test them
static void combine_saved_registers(MirBlock *block, MirInst *logic)
{
    MirInst *index_store = logic->prev;
    MirInst *copy = index_store ? index_store->prev : NULL;
    MirInst *a_store = copy ? copy->prev : NULL;

    if ((logic->op != M65_ORA && logic->op != M65_AND && logic->op != M65_EOR) ||
        !is_private_word(logic) || !is_private_word(a_store) || a_store->op != M65_STA ||
        !opnd_equal(&logic->src, &a_store->src) || !is_private_word(index_store) ||
        index_store->op != M65_STA || (copy->op != M65_TXA && copy->op != M65_TYA) ||
        copy->width_req != MW_A16 ||
        (dp_operand_bytes(&a_store->src, 2u) & dp_operand_bytes(&index_store->src, 2u))) {
        return;
    }

    index_store->op = copy->op == M65_TXA ? M65_STX : M65_STY;
    index_store->width_req = MW_ANY;
    logic->src = index_store->src;
    mir_inst_compute_effects(index_store);
    mir_inst_compute_effects(logic);
    mir_block_remove(block, copy);
}

// Read through one index into the other before advancing the source cursor
static void load_stepped_index(MirFunc *mf, MirBlock *block, MirInst *reload)
{
    MirInst *store = reload->prev;
    MirInst *load;
    MirLiveInfo li;
    uint32_t live;
    unsigned steps = 0;

    if (reload->op != M65_LDX || reload->mode != AM_DP || reload->src.kind != MOP_DP_SLOT ||
        reload->is_volatile) {
        return;
    }

    while (store && store->op == M65_INY && steps < 4u) {
        ++steps;
        store = store->prev;
    }

    load = store ? store->prev : NULL;

    if (!steps || !load || load->op != M65_LDA || load->mode != AM_ABS_Y ||
        load->width_req != MW_A16 || load->is_volatile || store->op != M65_STA ||
        !is_private_word(store) || !opnd_equal(&reload->src, &store->src)) {
        return;
    }

    compute_liveness(mf, &li);
    live = live_after_inst(mf, &li, block, reload);
    free_liveness(&li);

    if (live & (MR_A_ALL | MR_NZ)) {
        return;
    }

    load->op = M65_LDX;
    load->width_req = MW_ANY;
    store->op = M65_STX;
    store->width_req = MW_ANY;
    mir_inst_compute_effects(load);
    mir_inst_compute_effects(store);
    mir_block_remove(block, reload);
}

// DEY has already set the word flags if nothing new can enter before the test
static void reuse_y_step_flags(MirFunc *mf, MirBlock *block, MirInst *copy)
{
    const MirInst *step = copy->prev;
    const MirInst *test = copy->next;
    MirLiveInfo li;
    uint32_t live;

    if (copy->op != M65_TYA || copy->width_req != MW_A16 ||
        !test || (test->op != M65_BEQ && test->op != M65_BNE)) {
        return;
    }

    if (!step && block->id && block->pred_count == 1u && block->preds[0] + 1u == block->id) {
        const MirBlock *pre = mf->blocks[block->id - 1u];

        if (!has_branch_before(pre, NULL, block->id) && !block_is_branch_target(mf, block->id)) {
            step = pre->last;
        }
    }

    if (!step || step->op != M65_DEY) {
        return;
    }

    compute_liveness(mf, &li);
    live = live_after_inst(mf, &li, block, copy);
    free_liveness(&li);

    if (!(live & MR_A_ALL)) {
        mir_block_remove(block, copy);
    }
}

// Publish the low word before computing the bank while its carry is still set up
static void store_low_before_bank(MirFunc *mf, MirBlock *block, MirInst *reload)
{
    MirInst *store_low = reload->prev;
    MirInst *copy = store_low ? store_low->prev : NULL;
    MirInst *save = copy ? copy->prev : NULL;
    MirInst *mask = save ? save->prev : NULL;
    MirInst *carry = mask ? mask->prev : NULL;
    MirInst *bank = carry ? carry->prev : NULL;
    MirInst *index = bank ? bank->prev : NULL;
    MirInst *narrow = reload->next;
    MirInst *store_bank = narrow ? narrow->next : NULL;
    MirLiveInfo li;
    uint64_t bytes;
    uint32_t after;

    if (!index || index->op != M65_TAX || index->width_req != MW_A16 ||
        bank->op != M65_LDA || bank->mode != AM_IMM || bank->width_req != MW_A16 ||
        carry->op != M65_ADC || carry->mode != AM_IMM || carry->width_req != MW_A16 ||
        carry->src.kind != MOP_IMM || carry->src.sym || carry->src.imm != 0 ||
        mask->op != M65_AND || mask->mode != AM_IMM || mask->width_req != MW_A16 ||
        mask->src.kind != MOP_IMM || mask->src.sym || mask->src.imm != 0xff ||
        save->op != M65_STA || !is_private_word(save) || copy->op != M65_TXA ||
        copy->width_req != MW_A16 || store_low->op != M65_STA || store_low->mode != AM_LONG ||
        store_low->width_req != MW_A16 || reload->op != M65_LDA || !is_private_word(reload) ||
        !opnd_equal(&save->src, &reload->src) || !narrow || narrow->op != M65_SEP ||
        narrow->src.kind != MOP_IMM || narrow->src.imm != 0x20 || !store_bank ||
        store_bank->op != M65_STA || store_bank->mode != AM_LONG || store_bank->width_req != MW_A8) {
        return;
    }

    // Limit this to the adjacent hardware registers of a split address
    if (!store_low->is_volatile || !store_bank->is_volatile ||
        store_low->src.kind != MOP_IMM || store_bank->src.kind != MOP_IMM ||
        store_low->src.sym || store_bank->src.sym ||
        store_low->src.imm < 0x4302 || store_low->src.imm > 0x4372 ||
        (store_low->src.imm & 15) != 2 || store_bank->src.imm != store_low->src.imm + 2) {
        return;
    }

    compute_liveness(mf, &li);
    after = live_after_inst(mf, &li, block, store_bank);
    bytes = dp_live_after(mf, block, reload, &li);
    free_liveness(&li);

    if ((after & MR_X) || (bytes & dp_operand_bytes(&save->src, 2u))) {
        return;
    }

    mir_block_remove(block, store_low);
    mir_block_insert_before(block, bank, store_low);
    mir_block_remove(block, index);
    mir_block_remove(block, save);
    mir_block_remove(block, copy);
    mir_block_remove(block, reload);
}

// Keep carry from one bounded word addition for the next addition in the same block
static void reuse_bounded_add_carry(MirFunc *mf)
{
    // The bound on binary ADC does not hold after an unknown change to decimal mode
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == MP_RAW || inst->op == M65_SED || inst->op == M65_PLP ||
                (inst->op == M65_SEP && (inst->src.sym || (inst->src.imm & 8)))) {
                return;
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];
        uint32_t upper = UINT16_MAX;
        int carry_clear = 0;

        for (MirInst *inst = block->first; inst;) {
            MirInst *next = inst->next;
            uint32_t effects = inst->defs | inst->clobbers;
            int word_immediate = inst->width_req == MW_A16 && inst->mode == AM_IMM &&
                                 inst->src.kind == MOP_IMM && !inst->src.sym;
            uint32_t value = (uint16_t)inst->src.imm;

            if (inst->op == M65_CLC) {
                if (carry_clear) {
                    mir_block_remove(block, inst);
                }

                carry_clear = 1;
            } else if (inst->op == M65_ADC && word_immediate && carry_clear && upper + value <= UINT16_MAX) {
                upper += value;
            } else {
                if (word_immediate && inst->op == M65_AND) {
                    if (value < upper) {
                        upper = value;
                    }
                } else if (word_immediate && inst->op == M65_LDA) {
                    upper = value;
                } else if (inst->op == M65_XBA) {
                    upper = ((upper < UINT8_MAX ? upper : UINT8_MAX) << 8) | (upper >> 8);
                } else if (inst->op == M65_LSR && inst->mode == AM_ACC && inst->width_req == MW_A16) {
                    upper >>= 1;
                } else if (effects & MR_A) {
                    upper = UINT16_MAX;
                }

                if ((effects & MR_C) || inst->op == M65_SEP || inst->op == M65_REP) {
                    carry_clear = 0;
                }
            }

            inst = next;
        }
    }
}

// Materialize an unchanging far base before a two-block scan
static void hoist_scan_base(MirFunc *mf, const uint8_t *pinned)
{
    for (uint32_t bi = 1; bi + 1u < mf->block_count; ++bi) {
        MirBlock *pre = mf->blocks[bi - 1u];
        MirBlock *head = mf->blocks[bi];
        MirBlock *tail = mf->blocks[bi + 1u];
        MirInst *low = tail->first;
        MirInst *low_store = low ? low->next : NULL;
        MirInst *high = low_store ? low_store->next : NULL;
        MirInst *high_store = high ? high->next : NULL;
        MirInst *read = high_store ? high_store->next : NULL;
        MirLiveInfo li;
        uint64_t bytes;
        uint32_t live;
        int safe = 1;

        if (pinned[bi] || pinned[bi + 1u] || !head->loop_depth ||
            head->pred_count != 2u || head->preds[0] != pre->id || head->preds[1] != tail->id ||
            head->succ_count != 1u || head->succs[0] != tail->id ||
            tail->pred_count != 1u || tail->preds[0] != head->id ||
            !pre->last || pre->last->width_req != MW_A16 ||
            mir_op_is_terminator(pre->last->op) || has_branch_before(pre, NULL, bi) ||
            !is_private_word(low_store) || low_store->op != M65_STA ||
            !is_private_word(high_store) || high_store->op != M65_STA ||
            high_store->src.dp_addr != low_store->src.dp_addr + 2u ||
            low->op != M65_LDA || low->mode != AM_IMM || low->width_req != MW_A16 ||
            high->op != M65_LDA || high->mode != AM_IMM || high->width_req != MW_A16 ||
            !read || read->op != M65_LDA || read->mode != AM_IND_LONG_Y || read->width_req != MW_A16 ||
            !opnd_equal(&read->src, &low_store->src)) {
            continue;
        }

        bytes = dp_operand_bytes(&low_store->src, 4u);

        for (const MirInst *inst = head->first; inst; inst = inst->next) {
            uint64_t defs;
            uint64_t uses;

            dp_liveness_bytes(inst, inst->defs | inst->clobbers, inst->uses, &defs, &uses);

            if ((bytes & (defs | uses)) || inst->op == M65_PLD || inst->op == M65_TCD ||
                (((inst->defs | inst->clobbers) & MR_MEM) && may_write_private_word(inst))) {
                safe = 0;
                break;
            }
        }

        for (const MirInst *inst = read; safe && inst; inst = inst->next) {
            uint64_t defs;
            uint64_t uses;

            dp_liveness_bytes(inst, inst->defs | inst->clobbers, inst->uses, &defs, &uses);

            if ((bytes & defs) || inst->op == MP_RAW || inst->op == M65_PLD || inst->op == M65_TCD ||
                (((inst->defs | inst->clobbers) & MR_MEM) && may_write_private_word(inst))) {
                safe = 0;
            }
        }

        if (!safe) {
            continue;
        }

        compute_liveness(mf, &li);
        live = li.reg_in[bi];
        free_liveness(&li);

        if (live & (MR_A_ALL | MR_NZ)) {
            continue;
        }

        while (tail->first != read) {
            MirInst *inst = tail->first;

            mir_block_remove(tail, inst);
            mir_block_append(pre, inst);
        }
    }
}

// Schedule two independent word offsets so the second one is still in A when read
static void schedule_word_offset_reload(MirFunc *mf, MirBlock *block, MirInst *reload)
{
    MirInst *before = reload->prev;
    MirInst *store = NULL;
    unsigned distance = 0;

    if (reload->op != M65_LDA || !is_private_word(reload) || !before) {
        return;
    }

    // Leave the final carry setup next to its original consumer
    if (before->op != M65_SEC && before->op != M65_CLC) {
        before = reload;
    }

    for (MirInst *inst = before->prev; inst && distance < 9u; inst = inst->prev, ++distance) {
        if (inst->op == M65_STA && is_private_word(inst) && opnd_equal(&inst->src, &reload->src)) {
            store = inst;
            break;
        }

        if (inst->op != M65_SEC && inst->op != M65_CLC && inst->op != M65_TXA &&
            !((inst->op == M65_ADC || inst->op == M65_SBC) && inst->mode == AM_IMM &&
              inst->width_req == MW_A16) &&
            !((inst->op == M65_LSR || inst->op == M65_ASL) && inst->mode == AM_ACC &&
              inst->width_req == MW_A16) &&
            !((inst->op == M65_LDA || inst->op == M65_STA) && is_private_word(inst))) {
            return;
        }
    }

    if (!store || !distance) {
        return;
    }

    MirInst *alu = store->prev;
    MirInst *middle = alu ? alu->prev : NULL;
    MirInst *start = middle ? middle->prev : NULL;

    if (!start || !middle || alu->width_req != MW_A16 || alu->mode != AM_IMM ||
        !((alu->op == M65_ADC && start->op == M65_LDA && start->width_req == MW_A16 &&
           !start->is_volatile && start->src.kind == MOP_SYM &&
           (start->mode == AM_ABS || start->mode == AM_DP) && middle->op == M65_CLC) ||
          (alu->op == M65_SBC && start->op == M65_SEC && middle->op == M65_TXA &&
           middle->width_req == MW_A16))) {
        return;
    }

    uint32_t killed = 0;
    uint32_t slot = store->defs & MR_ALL_DP;

    for (MirInst *inst = store->next; inst != before; inst = inst->next) {
        if (inst->uses & ((MR_A_ALL | MR_FLAGS) & ~killed) || inst->uses & slot) {
            return;
        }

        killed |= inst->defs;
    }

    MirLiveInfo li;
    compute_liveness(mf, &li);
    uint32_t live = live_after_inst(mf, &li, block, reload);
    free_liveness(&li);

    if (live & (before == reload ? MR_C | MR_V : MR_V)) {
        return;
    }

    MirInst *gap = store->next;

    while (start != gap) {
        MirInst *next = start->next;

        mir_block_remove(block, start);
        mir_block_insert_before(block, before, start);
        start = next;
    }

    mir_block_remove(block, reload);
}

// Undo a constant toggle in A instead of saving and reloading its original byte
static int undo_parked_xor(MirFunc *mf, MirBlock *block, MirInst *reload)
{
    MirInst *write = reload->prev;
    MirInst *toggle = write ? write->prev : NULL;
    MirInst *save = toggle ? toggle->prev : NULL;
    uint64_t slot;
    MirLiveInfo li;

    if (reload->op != M65_LDA || reload->width_req != MW_A8 || reload->mode != AM_DP ||
        reload->is_volatile || reload->src.kind != MOP_DP_SLOT || !write || write->op != M65_STA ||
        write->width_req != MW_A8 || write->is_volatile ||
        (write->mode != AM_ABS && write->mode != AM_DP) ||
        (write->src.kind != MOP_SYM && write->src.kind != MOP_DP_SLOT) ||
        !toggle || toggle->op != M65_EOR || toggle->mode != AM_IMM || toggle->width_req != MW_A8 ||
        !save || save->op != M65_STA || save->mode != AM_DP || save->width_req != MW_A8 ||
        save->is_volatile || !opnd_equal(&reload->src, &save->src)) {
        return 0;
    }

    slot = dp_operand_bytes(&save->src, 1u);

    if (!slot || (dp_operand_bytes(&write->src, 1u) & slot)) {
        return 0;
    }

    compute_liveness(mf, &li);
    uint64_t live = dp_live_after(mf, block, reload, &li);
    free_liveness(&li);

    if (live & slot) {
        return 0;
    }

    reload->op = M65_EOR;
    reload->mode = AM_IMM;
    reload->src = toggle->src;
    mir_inst_compute_effects(reload);
    mir_block_remove(block, save);
    return 1;
}

// Store an immediate already held in X when the second load's A and flags are dead
static int store_immediate_from_x(MirFunc *mf, MirBlock *block, MirInst *load)
{
    MirInst *store = load->next;
    const MirInst *index = load->prev;
    MirLiveInfo li;

    if (load->op != M65_LDA || load->mode != AM_IMM || load->width_req != MW_A16 ||
        !store || store->op != M65_STA || store->width_req != MW_A16 || store->is_volatile ||
        (store->mode != AM_ABS && store->mode != AM_DP)) {
        return 0;
    }

    for (unsigned i = 0; index && i < 8u; ++i) {
        if (index->op != M65_STA && index->op != M65_STZ &&
            !(index->op == M65_LDA && index->mode == AM_IMM)) {
            break;
        }

        index = index->prev;
    }

    if (!index || index->op != M65_LDX || index->mode != AM_IMM || !opnd_equal(&index->src, &load->src)) {
        return 0;
    }

    compute_liveness(mf, &li);
    uint32_t live = live_after_inst(mf, &li, block, store);
    free_liveness(&li);

    if (live & (MR_A_ALL | MR_NZ)) {
        return 0;
    }

    store->op = M65_STX;
    store->width_req = MW_ANY;
    mir_inst_compute_effects(store);
    mir_block_remove(block, load);
    return 1;
}

void mir_fold_near_tail_calls(MirFunc *mf, const Parser *p)
{
    int changed = 0;

    if (mf->is_interrupt || mf->is_long_return) {
        return;
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *call = block->first; call; call = call->next) {
            MirInst *next = call->next;
            const char *target;
            int tail = 0;

            if (call->op != MP_CALL) {
                continue;
            }

            target = call->text ? call->text : call->src.sym;

            if (!target || is_long_call_sym(p, target, call->is_long_call)) {
                continue;
            }

            if (next && next->op == M65_RTS) {
                tail = 1;
            } else if (!next || (!next->next && next->op == M65_BRA && next->mode == AM_REL &&
                                 next->src.kind == MOP_LABEL && next->src.label_block == bi + 1u)) {
                // Emission drops a branch to the following block and preserves its shared return
                for (uint32_t j = bi + 1u; j < mf->block_count; ++j) {
                    const MirBlock *following = mf->blocks[j];

                    if (following->entry_m8 || following->first) {
                        tail = !following->entry_m8 && following->first->op == M65_RTS;
                        break;
                    }
                }
            }

            if (tail) {
                call->op = MP_TAILCALL;
                mir_inst_compute_effects(call);

                if (next) {
                    mir_block_remove(block, next);
                }

                changed = 1;
            }
        }
    }

    if (changed) {
        mir_func_rebuild_cfg(mf);
    }
}

// Three PHX pushes pay for loading X once, and the next LDX replaces X and N/Z
static void push_repeated_words(MirFunc *mf, MirBlock *block, MirInst *first)
{
    MirInst *end = first;
    MirInst *overwrite;
    unsigned count = 0;

    if (first->mode != AM_IMM || first->src.kind != MOP_IMM || first->src.sym) {
        return;
    }

    while (end && end->op == M65_PEA && end->mode == AM_IMM &&
           opnd_equal(&first->src, &end->src)) {
        ++count;
        end = end->next;
    }

    if (count < 3) {
        return;
    }

    overwrite = end;

    while (overwrite && overwrite->op == M65_PEA) {
        overwrite = overwrite->next;
    }

    if (!overwrite || overwrite->op != M65_LDX || overwrite->mode != AM_IMM) {
        return;
    }

    mir_block_insert_before(block, first, mir_inst_create(mf, M65_LDX, AM_IMM, MW_ANY, first->src));

    for (MirInst *push = first; push != end; push = push->next) {
        push->op = M65_PHX;
        push->mode = AM_IMP;
        push->src = mop_none();
        mir_inst_compute_effects(push);
    }
}

// Keep unrolled stores in order. Two cheaper TXAs pay for saving the word in X
static void reuse_store_constant(MirFunc *mf, MirBlock *block, MirInst *first)
{
    MirInst *last = NULL;
    unsigned repeats = 0;
    MirLiveInfo li;
    uint32_t live;

    if (first->mode != AM_IMM || first->width_req != MW_A16 || first->src.sym) {
        return;
    }

    for (MirInst *at = first->next; at; at = at->next) {
        if ((at->op != M65_STA && at->op != M65_LDA && at->op != M65_SEP && at->op != M65_REP) ||
            (at->uses & MR_X)) {
            break;
        }

        if (at->op == M65_LDA && at->width_req == MW_A16 && at->mode == AM_IMM &&
            opnd_equal(&first->src, &at->src)) {
            last = at;
            ++repeats;
        }
    }

    if (repeats < 2) {
        return;
    }

    compute_liveness(mf, &li);
    live = live_after_inst(mf, &li, block, last);
    free_liveness(&li);

    if (live & MR_X) {
        return;
    }

    for (MirInst *at = first->next; at != last->next; at = at->next) {
        if (at->op == M65_LDA && at->width_req == MW_A16 && at->mode == AM_IMM &&
            opnd_equal(&first->src, &at->src)) {
            at->op = M65_TXA;
            at->mode = AM_IMP;
            at->src = mop_none();
            mir_inst_compute_effects(at);
        }
    }

    mir_block_insert_after(block, first, mir_inst_create(mf, M65_TAX, AM_IMP, MW_A16, mop_none()));
}

static void compact_final_words(MirFunc *mf, MirBlock *block)
{
    for (MirInst *inst = block->first; inst; inst = inst->next) {
        MirInst *prev = inst->prev;
        MirInst *next = inst->next;

        if (inst->op == M65_PEA) {
            push_repeated_words(mf, block, inst);
        } else if (inst->op == M65_LDA) {
            reuse_store_constant(mf, block, inst);

            if (masked_scratch_step(inst)) {
                inst->src.ignored_read_byte = MIR_IGNORE_HIGH;
            }
        }

        // The mask removes bit 7, the only extra low bit from shifting a word
        if (inst->op == M65_LSR && inst->mode == AM_ACC && inst->width_req == MW_A8 &&
            prev && prev->op == M65_SEP && prev->src.imm == 0x20 &&
            next && next->op == M65_REP && next->src.imm == 0x20) {
            MirInst *mask = next->next;

            if (mask && mask->op == M65_AND && mask->mode == AM_IMM &&
                mask->width_req == MW_A16 && !mask->src.sym && (unsigned)mask->src.imm < 128u) {
                inst->width_req = MW_A16;
                mir_inst_compute_effects(inst);
                mir_block_remove(block, prev);
                mir_block_remove(block, next);
            }
        }

        // A byte store ignores the high byte, and the next word load replaces A and N/Z
        if (inst->op == M65_SEP && inst->src.imm == 0x20 && prev && prev->op == M65_AND &&
            prev->mode == AM_IMM && prev->width_req == MW_A16 && !prev->src.sym &&
            prev->src.imm == 0xFF && next && next->op == M65_STA && next->width_req == MW_A8 &&
            next->next && next->next->op == M65_REP && next->next->src.imm == 0x20 &&
            next->next->next && next->next->next->op == M65_LDA &&
            next->next->next->width_req == MW_A16) {
            mir_block_remove(block, prev);
        }

        // A store preserves N/Z. If the reload refreshes them, a spare X can do that too
        if (inst->op == M65_LDA && prev && prev->op == M65_STA &&
            !inst->is_volatile && !prev->is_volatile && inst->mode == prev->mode &&
            (inst->mode == AM_STACK || is_private_word(inst)) &&
            inst->width_req == MW_A16 && prev->width_req == MW_A16 &&
            opnd_equal(&inst->src, &prev->src)) {
            MirLiveInfo li;
            uint32_t live;

            compute_liveness(mf, &li);
            live = live_after_inst(mf, &li, block, inst);
            free_liveness(&li);

            if (!(live & MR_NZ) || (prev->prev && prev_sets_nz_from_a(prev->prev, MW_A16))) {
                mir_block_remove(block, inst);
                inst = prev;
            } else if (!(live & MR_X)) {
                inst->op = M65_TAX;
                inst->mode = AM_IMP;
                inst->src = mop_none();
                mir_inst_compute_effects(inst);
            }
        }
    }
}

void mir_peephole_post(MirFunc *mf, const Parser *p)
{
    uint32_t bi;
    int can_tailcall;
    MirInst *entry;
    uint8_t *pinned;

    if (!mf || mf->block_count == 0) {
        return;
    }

    if (p && p->no_line_passes) {
        return;
    }

    // Frame lowering can introduce a fresh check of the incoming accumulator
    entry = mf->blocks[0]->first;

    if (entry && entry->op == M65_ORA && entry->mode == AM_IMM && entry->width_req == MW_A16 &&
        !entry->src.sym && entry->src.imm == 0 && !mf->is_interrupt) {
        MirLiveInfo li;

        compute_liveness(mf, &li);

        if (!(li.reg_in[0] & MR_X)) {
            entry->op = M65_TAX;
            entry->mode = AM_IMP;
            entry->src = mop_none();
            mir_inst_compute_effects(entry);
        }

        free_liveness(&li);
    }

    mir_mmio_addressing(mf);
    merge_stack_releases(mf);
    fold_frame_accesses(mf);
    narrow_index_byte_tests(mf);
    remove_equal_index_copies(mf);
    share_indexed_read_paths(mf);
    fold_optional_word_mask(mf);
    share_immediate_frame_returns(mf);
    remove_repeated_private_zeros(mf);

    if (!p || !p->no_register_loops) {
        reuse_loop_header_word(mf);

        if (!mf->uses_y_frame) {
            for (bi = 0; bi < mf->block_count; ++bi) {
                if (retain_backward_byte_cursor(mf, mf->blocks[bi])) {
                    mir_func_rebuild_cfg(mf);
                }
            }
        }
    }

    can_tailcall = !mf->uses_y_frame && !mf->borrows_dp0 && !mf->is_interrupt;

    // A callee can still read an address passed or published from this frame
    for (uint32_t slot = 0; can_tailcall && slot < mf->slot_count; ++slot) {
        if (mf->slots[slot].addr_taken) {
            can_tailcall = 0;
        }
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;
        const MirInst *immediate_load = NULL;

        while (inst) {
            MirInst *next = inst->next;

            if (inst->op == M65_ADC) {
                index_row_sum_in_y(b, inst);
            }

            // Share equal return words after frame lowering has found early returns
            if (inst->op == M65_LDA && inst->mode == AM_IMM && inst->width_req == MW_A16 &&
                inst->src.kind == MOP_IMM && (uint32_t)inst->src.imm <= UINT8_MAX &&
                next && (next->op == M65_RTS || next->op == M65_RTL) &&
                inst->prev && inst->prev->op == M65_LDX && inst->prev->mode == AM_IMM &&
                opnd_equal(&inst->src, &inst->prev->src)) {
                inst->op = M65_TXA;
                inst->mode = AM_IMP;
                inst->src = mop_none();
                mir_inst_compute_effects(inst);
            }

            // Stores leave the accumulator and its flags intact, even for hardware registers
            if (inst->op == M65_LDA && inst->mode == AM_IMM && !inst->is_volatile) {
                if (immediate_load && immediate_load->width_req == inst->width_req &&
                    opnd_equal(&immediate_load->src, &inst->src)) {
                    mir_block_remove(b, inst);
                    inst = next;
                    continue;
                }

                immediate_load = inst;
            } else if (inst->op != M65_STA && inst->op != M65_STZ) {
                immediate_load = NULL;
            }

            // Loading X and switching to byte mode keep the low accumulator byte
            if (inst->op == M65_TYA && inst->width_req == MW_A8 &&
                next && next->op == M65_CMP && next->width_req == MW_A8 &&
                inst->prev && inst->prev->op == M65_SEP && inst->prev->mode == AM_IMM &&
                !inst->prev->src.sym && inst->prev->src.imm == 0x20 &&
                inst->prev->prev && inst->prev->prev->op == M65_LDX &&
                inst->prev->prev->prev && inst->prev->prev->prev->op == M65_TAY) {
                mir_block_remove(b, inst);
                inst = next;
                continue;
            }

            // A branch preserves the flags from an identical index comparison
            if ((inst->op == M65_CPX || inst->op == M65_CPY) && !inst->is_volatile &&
                inst->prev && is_cond_branch(inst->prev->op) && inst->prev->prev) {
                const MirInst *prior = inst->prev->prev;

                if (prior->op == inst->op && !prior->is_volatile && prior->mode == inst->mode &&
                    prior->width_req == inst->width_req && opnd_equal(&prior->src, &inst->src)) {
                    mir_block_remove(b, inst);
                    inst = next;
                    continue;
                }
            }

            // Installing a computed stack pointer leaves its word and flags in A
            if (inst->op == M65_TSC && inst->prev && inst->prev->op == M65_TCS &&
                inst->prev->prev && prev_sets_nz_from_a(inst->prev->prev, MW_A16)) {
                mir_block_remove(b, inst);
                inst = next;
                continue;
            }

            // The final mask discards the next scratch byte when the load starts one byte higher
            if (inst->op == M65_XBA && !inst->is_volatile && is_private_word(inst->prev) &&
                inst->prev->op == M65_LDA && inst->prev->src.dp_addr < 32u) {
                const MirInst *mask = next;

                if (mask && (mask->op == M65_INC || mask->op == M65_DEC) &&
                    mask->mode == AM_ACC && mask->width_req == MW_A16) {
                    mask = mask->next;
                }

                if (mask && mask->op == M65_AND && mask->width_req == MW_A16 && mask->mode == AM_IMM &&
                    !mask->src.sym && (uint32_t)mask->src.imm <= 255u) {
                    MirInst *load = inst->prev;

                    ++load->src.dp_addr;
                    load->src.ignored_read_byte = MIR_IGNORE_HIGH;
                    mir_inst_compute_effects(load);
                    mir_block_remove(b, inst);
                    inst = next;
                    continue;
                }
            }

            // Clear the hidden high byte without switching width around the index transfer
            if ((!p || !p->no_byte_shuffles) &&
                inst->op == M65_REP && inst->mode == AM_IMM && inst->src.kind == MOP_IMM &&
                inst->src.imm == 0x20 && inst->prev && inst->prev->width_req == MW_A8 &&
                next && next->op == M65_AND &&
                next->width_req == MW_A16 && next->mode == AM_IMM && next->src.kind == MOP_IMM &&
                next->src.imm == 0xFF && next->next &&
                (next->next->op == M65_TAX || next->next->op == M65_TAY) &&
                next->next->width_req == MW_A16 && next->next->next &&
                next->next->next->op == M65_SEP && next->next->next->mode == AM_IMM &&
                next->next->next->src.kind == MOP_IMM && next->next->next->src.imm == 0x20) {
                MirInst *transfer = next->next;
                MirInst *narrow = transfer->next;

                mir_block_insert_before(b, next, mir_inst_create(mf, M65_XBA, AM_IMP, MW_ANY, mop_none()));
                mir_block_insert_before(b, transfer, mir_inst_create(mf, M65_XBA, AM_IMP, MW_ANY, mop_none()));
                next->op = M65_LDA;
                next->width_req = MW_A8;
                next->src = mop_imm(0);
                transfer->width_req = MW_A8;
                mir_inst_compute_effects(next);
                mir_inst_compute_effects(transfer);
                mir_block_remove(b, narrow);
                mir_block_remove(b, inst);
                inst = transfer->next;
                continue;
            }

            // Swap the loaded byte up while still in byte mode, then clear only the low byte
            if (inst->op == M65_REP && inst->mode == AM_IMM && !inst->src.sym &&
                inst->src.imm == 0x20 && inst->prev && inst->prev->op == M65_LDA &&
                inst->prev->width_req == MW_A8 && next && next->op == M65_AND &&
                next->width_req == MW_A16 && next->mode == AM_IMM && !next->src.sym &&
                next->src.imm == 0xFF && next->next && next->next->op == M65_XBA) {
                MirInst *swap = next->next;

                mir_block_remove(b, swap);
                mir_block_insert_before(b, inst, swap);
                mir_block_remove(b, next);
                next->op = M65_LDA;
                next->width_req = MW_A8;
                next->src = mop_imm(0);
                mir_inst_compute_effects(next);
                mir_block_insert_before(b, inst, next);
                inst = inst->next;
                continue;
            }

            // Turn tail calls to external noreturn functions (exit/abort) into direct jumps
            if (inst->op == MP_CALL) {
                const char *target = inst->text ? inst->text : inst->src.sym;

                if (target &&
                    (strcmp(target, "exit") == 0 || strcmp(target, "abort") == 0 ||
                     strcmp(target, "__builtin_abort") == 0 || strcmp(target, "_Exit") == 0)) {
                    int defined_in_tu = 0;

                    if (p) {
                        for (const Function *fn = p->functions; fn; fn = fn->next) {
                            if (fn->symbol && strcmp(fn->symbol->asm_name, target) == 0) {
                                defined_in_tu = 1;
                                break;
                            }
                        }
                    }

                    if (!defined_in_tu) {
                        MirInst *scan = inst->prev;
                        int x_live = (strcmp(target, "exit") == 0 || strcmp(target, "_Exit") == 0);

                        while (inst->next) {
                            mir_block_remove(b, inst->next);
                        }

                        // Drop dead stack-argument cleanup right before a noreturn jump
                        while (scan) {
                            MirInst *sprev = scan->prev;

                            if (x_live && scan->op == M65_LDX && scan->mode == AM_IMM) {
                                x_live = 0;
                                scan = sprev;
                                continue;
                            }

                            if (scan->op == M65_PLA || scan->op == M65_PLY ||
                                (scan->op == M65_PLX && !x_live)) {
                                mir_block_remove(b, scan);
                                scan = sprev;
                                continue;
                            }

                            if (scan->op == M65_TCS && sprev && sprev->op == M65_ADC &&
                                sprev->mode == AM_IMM && sprev->prev && sprev->prev->op == M65_CLC &&
                                sprev->prev->prev && sprev->prev->prev->op == M65_TSC) {
                                MirInst *p_adc = sprev;
                                MirInst *p_clc = p_adc->prev;
                                MirInst *p_tsc = p_clc->prev;
                                MirInst *before = p_tsc->prev;

                                mir_block_remove(b, scan);
                                mir_block_remove(b, p_adc);
                                mir_block_remove(b, p_clc);
                                mir_block_remove(b, p_tsc);
                                scan = before;
                                continue;
                            }

                            break;
                        }

                        b->succ_count = 0;
                        inst->op = MP_TAILCALL;
                        inst = NULL;
                        continue;
                    }
                }
            }

            // Drop redundant lda #imm; tsb __fp_exceptions when the entry block already set the same bits
            if (inst->op == M65_TSB && inst->mode == AM_ABS && inst->src.kind == MOP_SYM &&
                inst->src.sym && strcmp(inst->src.sym, "__fp_exceptions") == 0 &&
                inst->prev && inst->prev->op == M65_LDA && inst->prev->mode == AM_IMM) {
                int32_t mask = inst->prev->src.imm;
                int already_set = 0;
                const MirBlock *eb = mf->blocks[0];

                for (const MirInst *ei = eb->first; ei && ei != inst->prev; ei = ei->next) {
                    if (ei->op == MP_CALL || ei->op == MP_TAILCALL) {
                        already_set = 0;
                    } else if (ei->op == M65_TSB && ei->mode == AM_ABS && ei->src.kind == MOP_SYM &&
                               ei->src.sym && strcmp(ei->src.sym, "__fp_exceptions") == 0 &&
                               ei->prev && ei->prev->op == M65_LDA && ei->prev->mode == AM_IMM &&
                               (ei->prev->src.imm & mask) == mask) {
                        already_set = 1;
                    }
                }

                if (already_set) {
                    int has_calls = 0;

                    for (uint32_t obi = 0; obi < mf->block_count; ++obi) {
                        for (const MirInst *oi = mf->blocks[obi]->first; oi; oi = oi->next) {
                            if (oi->op == MP_CALL) {
                                const char *ot = oi->text ? oi->text : oi->src.sym;

                                if (!ot || (strcmp(ot, "exit") != 0 && strcmp(ot, "abort") != 0 &&
                                            strcmp(ot, "__builtin_abort") != 0 &&
                                            strcmp(ot, "_Exit") != 0)) {
                                    has_calls = 1;
                                    break;
                                }
                            }
                        }
                    }

                    if (!has_calls) {
                        MirInst *p_lda = inst->prev;

                        mir_block_remove(b, p_lda);
                        mir_block_remove(b, inst);
                        inst = next;
                        continue;
                    }
                }
            }

            if (can_tailcall && inst->op == MP_CALL && forward_tail_stack_words(mf, b, inst, p)) {
                inst = inst->next;
                continue;
            }

            add_to_saved_word(b, inst);

            // Restore the caller's stack and Y before jumping to a tail call
            if (can_tailcall && inst->op == MP_CALL && next) {
                MirInst *adjust = mf->frame_bytes ? tailcall_frame_adjustment(mf, inst) : NULL;
                MirInst *restore = adjust ? adjust->next : next;
                MirInst *ret_inst = NULL;

                if ((!mf->frame_bytes || adjust) && restore) {
                    ret_inst = mf->saves_y && restore->op == M65_PLY ? restore->next : restore;
                }

                if (ret_inst && (!mf->saves_y || ret_inst != restore) &&
                    (ret_inst->op == M65_RTS || ret_inst->op == M65_RTL)) {
                    const char *target = inst->text ? inst->text : inst->src.sym;
                    int call_long = is_long_call_sym(p, target, inst->is_long_call);
                    int ret_long = (ret_inst->op == M65_RTL);

                    if (call_long == ret_long) {
                        while (inst->next != ret_inst) {
                            MirInst *cleanup = inst->next;

                            mir_block_remove(b, cleanup);
                            mir_block_insert_before(b, inst, cleanup);
                        }

                        inst->op = MP_TAILCALL;
                        mir_block_remove(b, ret_inst);
                        inst = inst->next;
                        continue;
                    }
                }
            }

            // Drop M8 wrap around (txa|tya); clc; adc #imm8 when immediately masked with and #$00FF in M16
            if (inst->op == M65_SEP && inst->mode == AM_IMM && !inst->src.sym &&
                inst->src.imm == 0x20 && next &&
                (next->op == M65_TYA || next->op == M65_TXA) &&
                next->next && next->next->op == M65_CLC &&
                next->next->next && next->next->next->op == M65_ADC &&
                next->next->next->mode == AM_IMM && !next->next->next->src.sym &&
                next->next->next->next && next->next->next->next->op == M65_REP &&
                next->next->next->next->mode == AM_IMM &&
                next->next->next->next->src.imm == 0x20 &&
                next->next->next->next->next &&
                next->next->next->next->next->op == M65_AND &&
                next->next->next->next->next->mode == AM_IMM &&
                !next->next->next->next->next->src.sym &&
                next->next->next->next->next->src.imm == 0xFF) {
                MirInst *xfer = next;
                MirInst *add_i = xfer->next->next;
                MirInst *rep_i = add_i->next;

                xfer->width_req = MW_A16;
                add_i->width_req = MW_A16;
                add_i->src.imm &= 0xFF;
                mir_inst_compute_effects(xfer);
                mir_inst_compute_effects(add_i);
                mir_block_remove(b, rep_i);
                mir_block_remove(b, inst);
                inst = xfer;
                continue;
            }

            // Drop immediately cancelling sep #$20; rep #$20 (or rep #$20; sep #$20)
            if (next &&
                ((inst->op == M65_SEP && next->op == M65_REP) ||
                 (inst->op == M65_REP && next->op == M65_SEP)) &&
                inst->mode == AM_IMM && next->mode == AM_IMM &&
                inst->src.imm == 0x20 && next->src.imm == 0x20) {
                MirInst *after = next->next;

                mir_block_remove(b, next);
                mir_block_remove(b, inst);
                inst = after;
                continue;
            }

            if (inst->op == M65_CLC) {
                MirInst *widen = inst->prev;

                // TXA and TYA leave carry unchanged
                if (widen && (widen->op == M65_TXA || widen->op == M65_TYA)) {
                    widen = widen->prev;
                }

                // A width switch right after the clear can clear carry itself
                if (!(widen && widen->op == M65_REP && widen->mode == AM_IMM &&
                      widen->src.kind == MOP_IMM && widen->src.imm == 0x20)) {
                    widen = next;
                }

                if (widen && widen->op == M65_REP && widen->mode == AM_IMM &&
                    widen->src.kind == MOP_IMM && widen->src.imm == 0x20) {
                    widen->src.imm = 0x21;
                    mir_inst_compute_effects(widen);
                    mir_block_remove(b, inst);
                }
            }

            inst = next;
        }
    }

    // Re-compact unreachable blocks after noreturn truncation and drop dead PHY/PLY if Y is unused
    compact_unreachable_blocks(mf);

    if (mf->saves_y) {
        int y_modified = 0;

        for (bi = 0; bi < mf->block_count && !y_modified; ++bi) {
            for (const MirInst *mi = mf->blocks[bi]->first; mi; mi = mi->next) {
                if (mi->op == M65_PHY) {
                    continue;
                }

                if (mi->op == M65_PLY && mi->next &&
                    (mi->next->op == M65_RTS || mi->next->op == M65_RTL ||
                     mi->next->op == M65_RTI)) {
                    continue;
                }

                if (mi->defs & MR_Y) {
                    y_modified = 1;
                    break;
                }
            }
        }

        if (!y_modified) {
            for (bi = 0; bi < mf->block_count; ++bi) {
                MirBlock *b = mf->blocks[bi];

                for (MirInst *mi = b->first; mi;) {
                    MirInst *nxt = mi->next;

                    if (mi->op == M65_PHY || mi->op == M65_PLY) {
                        mir_block_remove(b, mi);
                    }

                    mi = nxt;
                }
            }

            mf->saves_y = 0;
        }
    }

    remove_redundant_product_waits(mf);
    store_arguments_by_frame_pushes(mf);
    pop_frame_words_on_release(mf);
    lead_diamonds_with_larger_arm(mf);
    fall_into_final_guarded_arm(mf);
    drop_repeated_index_reloads(mf);
    drop_repeated_stack_staging(mf);
    drop_repeated_index_doubles(mf);
    keep_shifted_index(mf);
    drop_round_trip_copies(mf);
    set_bits_in_accumulator(mf);
    drop_parked_reloads(mf);
    test_bytes_in_word_mode(mf);
    step_guarded_counters_in_memory(mf);
    test_all_ones_with_increment(mf);
    hoist_loop_carry_clear(mf);
    test_loop_exit_at_latch(mf);
    rotate_loaded_guard_loop(mf);
    fall_through_paired_guards(mf);
    keep_masked_index_in_a(mf);
    reuse_bounded_add_carry(mf);

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *inst = block->first; inst;) {
            MirInst *next = inst->next;

            if (!keep_guarded_step_in_a(mf, block, inst) && !store_immediate_from_x(mf, block, inst) &&
                !undo_parked_xor(mf, block, inst)) {
                use_parked_mask_in_a(block, inst);
                combine_saved_registers(block, inst);
                schedule_word_offset_reload(mf, block, inst);

                if (!sink_parked_word(mf, block, inst, 0) && inst->op == M65_LDA) {
                    store_low_before_bank(mf, block, inst);
                } else if (inst->op == M65_LDX) {
                    load_stepped_index(mf, block, inst);
                } else if (inst->op == M65_TYA) {
                    reuse_y_step_flags(mf, block, inst);
                }
            }

            inst = next;
        }
    }

    pinned = calloc(mf->block_count, sizeof *pinned);

    if (pinned) {
        mark_pinned_blocks(mf, pinned);
        reuse_biased_guard_byte(mf, pinned);
        sink_guarded_spill(mf, pinned);
        rotate_fixed_index_test(mf, pinned);
        delay_loop_quota_check(mf, pinned);
        keep_word_between_bounds(mf, pinned);
        apply_selected_immediates(mf, pinned);

        if (!p || !p->no_register_loops) {
            step_word_index_in_y(mf, pinned);
            retain_outer_copy_cursor(mf, pinned);
            hoist_scan_base(mf, pinned);
        }

        free(pinned);
    }

    advance_cursor_during_divide(mf);
    mask_scratch_during_divide(mf);
    load_parked_low_byte_directly(mf);
    carry_division_remainder_in_a(mf);
    park_masked_store_in_y(mf);

    for (bi = 0; bi < mf->block_count; ++bi) {
        compact_final_words(mf, mf->blocks[bi]);
    }
}
