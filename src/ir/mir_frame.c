// MIR stack slot resolution, Y-frame fallback, interrupt wrappers, and prologue/epilogue

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

static int func_returns_32bit(const MirFunc *mf)
{
    if (!mf->ir_func) {
        return 0;
    }

    return ir_type_bytes(mf->ir_func->ret_type) == 4u;
}

static int func_returns_64bit(const MirFunc *mf)
{
    if (!mf->ir_func) {
        return 0;
    }

    return ir_type_bytes(mf->ir_func->ret_type) == 8u;
}

static int entry_block_uses_a(const MirFunc *mf, const MirBlock *entry)
{
    const MirInst *inst;

    if (mf->is_interrupt) {
        return 0;
    }

    // A carries the second argument at function entry, but a guard may load A before a delayed frame
    if (entry->id == 0u && mf->ir_func && mf->ir_func->ast_func && mf->ir_func->ast_func->symbol &&
        !mf->ir_func->ast_func->symbol->variadic &&
        ir_abi_param_count(mf->ir_func) < 2) {
        return 0;
    }

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst->uses & MR_A) {
            return 1;
        }

        if ((inst->defs & MR_A) && inst->width_req != MW_A8) {
            return 0;
        }

        // M8 LDA overwrites A_LO; if followed by SEP/REP and a branch without reading A, safe
        if (entry->id == 0u && inst->op == M65_LDA && inst->width_req == MW_A8) {
            const MirInst *scan = inst->next;

            while (scan && (scan->op == M65_SEP || scan->op == M65_REP)) {
                scan = scan->next;
            }

            if (scan && (scan->op == M65_BEQ || scan->op == M65_BNE ||
                         scan->op == M65_BMI || scan->op == M65_BPL)) {
                return 0;
            }
        }

        if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
            mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op)) {
            if ((inst->op == M65_RTS || inst->op == M65_RTL) &&
                mf->ir_func && mf->ir_func->ret_type == IR_VOID) {
                return 0;
            }

            return 1;
        }
    }

    // A may pass through an empty continuation to a successor
    return entry->id != 0u;
}

// Check whether one flag bit (N, Z, C or V) can be read before being overwritten from a block's entry
static int flag_live_at_block_entry(const MirFunc *mf, uint32_t start_bid, uint32_t flag)
{
    uint8_t *seen;
    uint32_t *stack;
    uint32_t sp = 0;
    int live = 0;

    if (start_bid >= mf->block_count) {
        return 1;
    }

    seen = calloc(mf->block_count, sizeof *seen);
    stack = malloc(mf->block_count * sizeof *stack);

    if (!seen || !stack) {
        free(seen);
        free(stack);
        return 1;
    }

    seen[start_bid] = 1;
    stack[sp++] = start_bid;

    while (sp > 0u && !live) {
        uint32_t bid = stack[--sp];
        const MirBlock *b = mf->blocks[bid];
        const MirInst *inst;
        int killed = 0;

        for (inst = b->first; inst; inst = inst->next) {
            if ((inst->uses & flag) != 0u || inst->op == MP_RAW) {
                live = 1;
                break;
            }

            if (((inst->defs | inst->clobbers) & flag) != 0u ||
                inst->op == M65_RTS || inst->op == M65_RTL || inst->op == M65_RTI ||
                inst->op == MP_UNREACHABLE) {
                killed = 1;
                break;
            }

            if ((mir_op_is_branch(inst->op) || inst->op == M65_BRL) &&
                inst->src.kind == MOP_LABEL && inst->src.label_block < mf->block_count) {
                uint32_t sid = inst->src.label_block;

                if (!seen[sid]) {
                    seen[sid] = 1;
                    stack[sp++] = sid;
                }

                if (mir_op_is_terminator(inst->op)) {
                    killed = 1;
                    break;
                }
            } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                       inst->src.kind == MOP_IMM &&
                       (uint32_t)inst->src.imm < mf->jump_table_count) {
                const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                for (uint32_t ei = 0; ei < jt->count; ++ei) {
                    uint32_t sid = jt->targets[ei]->id;

                    if (sid < mf->block_count && !seen[sid]) {
                        seen[sid] = 1;
                        stack[sp++] = sid;
                    }
                }

                killed = 1;
                break;
            } else if (mir_op_is_terminator(inst->op)) {
                live = 1;
                break;
            }
        }

        if (!live && !killed && bid + 1u < mf->block_count && !seen[bid + 1u]) {
            seen[bid + 1u] = 1;
            stack[sp++] = bid + 1u;
        }
    }

    free(seen);
    free(stack);
    return live;
}

// Check each requested flag bit separately so writing one flag does not hide a live read of another
static int flags_live_at_block_entry(const MirFunc *mf, uint32_t bid, uint32_t mask)
{
    static const uint32_t flags[4] = {MR_N, MR_Z, MR_C, MR_V};

    for (unsigned i = 0; i < 4u; ++i) {
        if ((mask & flags[i]) && flag_live_at_block_entry(mf, bid, flags[i])) {
            return 1;
        }
    }

    return 0;
}

#define PUSHED_FRAME_MAX 8u // four pushes cost less than saving A around a stack pointer subtract

static void insert_prologue(MirFunc *mf, MirBlock *entry, MirOp frame_push)
{
    MirInst *first = entry->first;
    uint32_t frame = mf->frame_bytes;

    // Interrupt handlers save all touched DP scratch words ($02..$21) before their frame
    if (mf->is_interrupt && mf->dp_used_mask != 0u) {
        int word;

        for (word = 0; word < 16; ++word) {
            if (mf->dp_used_mask & (1u << word)) {
                mir_block_insert_before(entry, first,
                                        mir_inst_create(mf, M65_PEI, AM_IND_DP, MW_ANY,
                                                        mop_dp((uint8_t)(2 + word * 2))));
            }
        }
    }

    if (frame == 0 && !mf->saves_y) {
        return;
    }

    if (mf->uses_y_frame) {
        int save_a = entry_block_uses_a(mf, entry);
        int saved_on_stack = save_a && (frame == 2u || frame == 4u);

        if (save_a && !saved_on_stack) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_STA, AM_DP, MW_A16, mop_dp(0x06)));
            mf->dp_used_mask |= (1u << 2);
        }

        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_PHY, AM_IMP, MW_ANY, mop_none()));

        if (frame == 2u || frame == 4u) {
            uint32_t n;

            for (n = 0; n < frame; n += 2u) {
                mir_block_insert_before(entry, first,
                                        mir_inst_create(mf, M65_PHA, AM_IMP, MW_A16, mop_none()));
            }
        }

        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_TSC, AM_IMP, MW_A16, mop_none()));

        if (frame > 4u) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_SEC, AM_IMP, MW_ANY, mop_none()));
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_SBC, AM_IMM, MW_A16,
                                                    mop_imm((int32_t)frame)));
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_TCS, AM_IMP, MW_A16, mop_none()));
        }

        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_TAY, AM_IMP, MW_A16, mop_none()));

        if (saved_on_stack) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_LDA, AM_STACK, MW_A16, mop_imm(1)));
        } else if (save_a) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, mop_dp(0x06)));
        }

        return;
    }

    if (mf->saves_y) {
        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_PHY, AM_IMP, MW_ANY, mop_none()));
    }

    if (frame == 0) {
        return;
    }

    // Pushes keep A and all flags, so for a small frame they beat TSC/SBC/TCS when A or delayed-entry flags are live
    if (frame <= 4u ||
        (frame <= PUSHED_FRAME_MAX &&
         (entry_block_uses_a(mf, entry) ||
          (entry->id != 0u && flags_live_at_block_entry(mf, entry->id, MR_FLAGS))))) {
        uint32_t n;

        for (n = 0; n < frame; n += 2u) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, frame_push, AM_IMP, MW_A16, mop_none()));
        }

        return;
    }

    {
        int save_a = entry_block_uses_a(mf, entry);

        if (save_a) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_STA, AM_DP, MW_A16, mop_dp(0x06)));
            mf->dp_used_mask |= (1u << 2);
        }

        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_TSC, AM_IMP, MW_A16, mop_none()));
        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_SEC, AM_IMP, MW_ANY, mop_none()));
        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_SBC, AM_IMM, MW_A16,
                                                mop_imm((int32_t)frame)));
        mir_block_insert_before(entry, first,
                                mir_inst_create(mf, M65_TCS, AM_IMP, MW_A16, mop_none()));

        if (save_a) {
            mir_block_insert_before(entry, first,
                                    mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, mop_dp(0x06)));
        }
    }
}

static int func_returns_void(const MirFunc *mf)
{
    if (!mf->ir_func) {
        return 0;
    }

    return mf->ir_func->ret_type == IR_VOID;
}

static void insert_epilogue_before(MirFunc *mf, MirBlock *b, MirInst *ret_inst)
{
    uint32_t frame = mf->frame_bytes;
    int ret32 = func_returns_32bit(mf);
    int ret64 = func_returns_64bit(mf);
    int ret_void = func_returns_void(mf);
    MirInst *constant = ret_inst->prev;

    // Load a known return word after the stack adjustment has finished using A
    if (frame && (ret32 || mf->uses_y_frame || frame > 4u) && !mf->is_interrupt &&
        !ret64 && !ret_void && constant && constant->op == M65_LDA &&
        !constant->is_volatile && constant->mode == AM_IMM && constant->width_req == MW_A16) {
        mir_block_remove(b, constant);
    } else {
        constant = NULL;
    }

    if (frame > 0) {
        if (frame <= 4u && (!ret32 || constant || mf->saves_y)) {
            MirOp pop = ret32 ? (constant ? M65_PLA : M65_PLY) : M65_PLX;
            MirWidthReq width = pop == M65_PLA ? MW_A16 : MW_ANY;

            for (uint32_t n = 0; n < frame; n += 2u) {
                mir_block_insert_before(b, ret_inst, mir_inst_create(mf, pop, AM_IMP, width, mop_none()));
            }
        } else if (constant || ret64 || (ret_void && !mf->is_interrupt)) {
            // Wider returns live in direct page and a deferred constant needs no save
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TSC, AM_IMP, MW_A16, mop_none()));

            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_CLC, AM_IMP, MW_ANY, mop_none()));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_ADC, AM_IMM, MW_A16,
                                                    mop_imm((int32_t)frame)));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TCS, AM_IMP, MW_A16, mop_none()));
        } else if (ret32) {
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_STA, AM_DP, MW_A16, mop_dp(0x02)));

            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TSC, AM_IMP, MW_A16, mop_none()));

            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_CLC, AM_IMP, MW_ANY, mop_none()));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_ADC, AM_IMM, MW_A16,
                                                    mop_imm((int32_t)frame)));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TCS, AM_IMP, MW_A16, mop_none()));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, mop_dp(0x02)));
            mf->dp_used_mask |= (1u << 0);
        } else {
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TAX, AM_IMP, MW_A16, mop_none()));

            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TSC, AM_IMP, MW_A16, mop_none()));

            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_CLC, AM_IMP, MW_ANY, mop_none()));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_ADC, AM_IMM, MW_A16,
                                                    mop_imm((int32_t)frame)));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TCS, AM_IMP, MW_A16, mop_none()));
            mir_block_insert_before(b, ret_inst,
                                    mir_inst_create(mf, M65_TXA, AM_IMP, MW_A16, mop_none()));
        }
    }

    if (constant) {
        mir_block_insert_before(b, ret_inst, constant);
    }

    if (mf->saves_y || mf->uses_y_frame) {
        mir_block_insert_before(b, ret_inst,
                                mir_inst_create(mf, M65_PLY, AM_IMP, MW_ANY, mop_none()));
    }

    if (mf->is_interrupt && mf->dp_used_mask != 0u) {
        int word;

        for (word = 15; word >= 0; --word) {
            if (mf->dp_used_mask & (1u << word)) {
                mir_block_insert_before(b, ret_inst,
                                        mir_inst_create(mf, M65_PLA, AM_IMP, MW_A16, mop_none()));
                mir_block_insert_before(b, ret_inst,
                                        mir_inst_create(mf, M65_STA, AM_DP, MW_A16,
                                                        mop_dp((uint8_t)(2 + word * 2))));
            }
        }
    }
}

static int block_is_frameless_safe_ex(const MirFunc *mf, const MirBlock *b,
                                      const MirInst *ignore_txy, const MirInst *ignore_sta)
{
    const MirInst *inst;

    for (inst = b->first; inst; inst = inst->next) {
        if (inst == ignore_txy || inst == ignore_sta) {
            continue;
        }

        if (inst->stack_delta != 0) {
            return 0;
        }

        if (inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id < mf->slot_count &&
            !mf->slots[inst->src.slot_id].is_param) {
            return 0;
        }

        if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
            inst->op == M65_JSR || inst->op == M65_JSL || inst->op == M65_JML ||
            inst->op == MP_RAW) {
            return 0;
        }

        if (mf->saves_y && ((inst->defs | inst->clobbers) & MR_Y)) {
            return 0;
        }
    }

    return 1;
}

static int block_is_frameless_safe(const MirFunc *mf, const MirBlock *b)
{
    return block_is_frameless_safe_ex(mf, b, NULL, NULL);
}

static int block_is_early_return(const MirFunc *mf, const MirBlock *b)
{
    if (!b->last || (b->last->op != M65_RTS && b->last->op != M65_RTL)) {
        return 0;
    }

    if (b->succ_count != 0) {
        return 0;
    }

    return block_is_frameless_safe(mf, b);
}

static uint32_t collect_region_dp_mask(const MirFunc *mf, const uint8_t *region,
                                       const MirInst *ignore_txy, const MirInst *ignore_sta)
{
    uint32_t mask = 0u;
    uint32_t bi;

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        if (!region[bi]) {
            continue;
        }

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst == ignore_txy || inst == ignore_sta) {
                continue;
            }

            mask |= ((inst->defs | inst->uses | inst->clobbers) & MR_ALL_DP) >> MR_DP_SHIFT;

            if (inst->src.kind == MOP_DP_SLOT &&
                inst->src.dp_addr >= 2u && inst->src.dp_addr < 34u) {
                uint32_t w = (uint32_t)(inst->src.dp_addr - 2u) / 2u;

                mask |= (1u << w);

                if ((inst->mode == AM_IND_LONG || inst->mode == AM_IND_LONG_Y) && w + 1u < 16u) {
                    mask |= (1u << (w + 1u));
                }
            }
        }
    }

    return mask;
}

static int register_needed_from(const MirInst *inst, uint32_t reg)
{
    for (; inst; inst = inst->next) {
        if ((inst->uses & reg) || (inst->op == M65_PHP && reg == MR_NZ)) {
            return 1;
        }

        if (((inst->defs | inst->clobbers) & reg) != 0u ||
            inst->op == M65_RTS || inst->op == M65_RTL || inst->op == M65_RTI) {
            return 0;
        }

        if (mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op)) {
            return 1;
        }
    }

    return 1;
}

static int region_allows_sunk_saves(const MirFunc *mf, const uint8_t *cand_pre,
                                    uint32_t prologue_bid,
                                    const MirInst *sunk_txy, const MirInst *sunk_sta)
{
    uint32_t bi;

    // Moving TXY changes where N and Z are set; both sides must replace those flags first
    if (sunk_txy && (register_needed_from(sunk_txy->next, MR_N) ||
                     register_needed_from(sunk_txy->next, MR_Z) ||
                     flags_live_at_block_entry(mf, prologue_bid, MR_NZ))) {
        return 0;
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        if (!cand_pre[bi]) {
            continue;
        }

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst == sunk_txy || inst == sunk_sta) {
                continue;
            }

            if (sunk_txy) {
                // Guards can read the saved argument directly from X until the delayed TXY
                if ((inst->defs | inst->clobbers) & MR_X) {
                    return 0;
                }

                if ((inst->uses & MR_Y) && inst->op != M65_TYA && inst->op != M65_CPY) {
                    return 0;
                }
            }

            if (sunk_sta) {
                // Local slot must not be read in guard
                if (inst->src.kind == MOP_STACK_SLOT &&
                    inst->src.slot_id == sunk_sta->src.slot_id) {
                    return 0;
                }
            }
        }
    }

    if (sunk_sta) {
        uint32_t pre_dp = collect_region_dp_mask(mf, cand_pre, sunk_txy, sunk_sta);

        if ((pre_dp & 0xFFFFu) == 0xFFFFu) {
            return 0;
        }

        // Reloading sunk_sta at prologue_bid clobbers A and N/Z before pb_first
        if (prologue_bid < mf->block_count &&
            (entry_block_uses_a(mf, mf->blocks[prologue_bid]) ||
             flags_live_at_block_entry(mf, prologue_bid, MR_NZ))) {
            return 0;
        }
    }

    return 1;
}

// Does nothing before the frame write A, apart from the saves that move past it?
static int region_keeps_a(const MirFunc *mf, const uint8_t *pre_frame,
                          const MirInst *sunk_txy, const MirInst *sunk_sta)
{
    uint32_t bi;

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        if (!pre_frame[bi]) {
            continue;
        }

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst != sunk_txy && inst != sunk_sta && ((inst->defs | inst->clobbers) & MR_A)) {
                return 0;
            }
        }
    }

    return 1;
}

static int mir_block_contains(const MirBlock *b, const MirInst *target)
{
    const MirInst *inst;

    for (inst = b->first; inst; inst = inst->next) {
        if (inst == target) {
            return 1;
        }
    }

    return 0;
}

// Test the incoming A before saving Y and copying stack arguments that only the body needs
static void defer_guarded_arguments(MirFunc *mf)
{
    MirBlock *entry = mf->blocks[0];
    MirInst *save = entry->first;
    MirInst *restore;
    MirInst *branch;
    MirInst *body;
    MirInst *scan;
    MirInst *last_store;
    MirInst *reload = NULL;
    MirBlock *early;
    int untouched = 1;

    if (entry->entry_m8 || !save || save->op != M65_TAY || save->width_req != MW_A16) {
        return;
    }

    restore = save->next;

    while (restore && restore->op == M65_LDA && !restore->is_volatile &&
           restore->mode == AM_STACK && restore->width_req == MW_A16 &&
           restore->src.kind == MOP_STACK_SLOT && restore->src.slot_id < mf->slot_count &&
           mf->slots[restore->src.slot_id].is_param) {
        MirInst *store = restore->next;

        if (!store || store->op != M65_STA || store->is_volatile || store->mode != AM_DP ||
            store->width_req != MW_A16 || store->src.kind != MOP_DP_SLOT ||
            !(store->defs & MR_ALL_DP) || (store->src.dp_addr & 1u)) {
            return;
        }

        restore = store->next;
    }

    if (!restore || restore == save->next || restore->op != M65_TYA || restore->width_req != MW_A16) {
        return;
    }

    branch = restore->next;

    if (!branch || branch->src.kind != MOP_LABEL || !branch->src.label_block ||
        branch->src.label_block >= mf->block_count) {
        return;
    }

    early = mf->blocks[branch->src.label_block];

    if (!block_is_early_return(mf, early) || func_returns_64bit(mf)) {
        return;
    }

    // This return only needs registers and its own constants
    for (scan = early->first; scan != early->last; scan = scan->next) {
        if ((scan->op != M65_LDA && scan->op != M65_LDX) || scan->mode != AM_IMM) {
            return;
        }
    }

    body = branch;

    while (body && (body->op == M65_BEQ || body->op == M65_BNE ||
                    body->op == M65_BMI || body->op == M65_BPL) &&
           body->src.kind == MOP_LABEL && body->src.label_block == early->id) {
        body = body->next;
    }

    if (!body || body == branch) {
        return;
    }

    // The delayed stack loads overwrite A and its flags before the body starts
    last_store = restore->prev;
    scan = body;

    while (scan && (scan->op == M65_STZ || scan->op == M65_STX || scan->op == M65_STY)) {
        if (scan->mode != AM_DP || scan->src.kind != MOP_DP_SLOT || (scan->src.dp_addr & 1u) ||
            (scan->defs & last_store->defs & MR_ALL_DP)) {
            untouched = 0;
        }

        scan = scan->next;
    }

    if (!scan || scan->op != M65_LDA || scan->width_req != MW_A16) {
        return;
    }

    if (untouched && scan->mode == AM_DP && scan->src.kind == MOP_DP_SLOT &&
        !scan->is_volatile && scan->src.dp_addr == last_store->src.dp_addr) {
        reload = scan;
    }

    mir_block_insert_before(entry, save, mir_inst_create(mf, M65_ORA, AM_IMM, MW_A16, mop_imm(0)));
    scan = save;

    while (scan != restore) {
        MirInst *next = scan->next;

        mir_block_remove(entry, scan);
        mir_block_insert_before(entry, body, scan);
        scan = next;
    }

    mir_block_remove(entry, restore);

    // The last argument is already in A on the way into this body
    if (reload) {
        MirInst *mask = reload->next;
        MirInst *store = mask ? mask->next : NULL;

        if (mask && mask->op == M65_AND && mask->mode == AM_IMM && mask->width_req == MW_A16 &&
            store && store->op == M65_STA && store->mode == AM_DP && store->width_req == MW_A16 &&
            store->src.kind == MOP_DP_SLOT && store->src.dp_addr == last_store->src.dp_addr) {
            mir_block_remove(entry, last_store);
        }

        mir_block_remove(entry, reload);
    }
}

static int guard_stack_word(const MirFunc *mf, const MirInst *inst, MirOp op)
{
    return inst && inst->op == op && !inst->is_volatile &&
           inst->mode == AM_STACK && inst->width_req == MW_A16 &&
           inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id < mf->slot_count &&
           !inst->src.offset && mf->slots[inst->src.slot_id].size == 2u &&
           !mf->slots[inst->src.slot_id].addr_taken;
}

// Guards on A and on a stack argument read in place test both with compares, so A still
// holds the first argument when either guard enters the body and its save can sink there
static void compare_in_place_argument_guards(MirFunc *mf)
{
    MirBlock *entry = mf->blocks[0];
    MirInst *save_a = entry->first;
    MirInst *save_x = save_a ? save_a->next : NULL;
    MirInst *test_a = save_x ? save_x->next : NULL;
    MirInst *branch_a = test_a ? test_a->next : NULL;
    MirInst *test_arg = branch_a ? branch_a->next : NULL;
    MirInst *branch_arg = test_arg ? test_arg->next : NULL;

    if (entry->entry_m8 || !guard_stack_word(mf, save_a, M65_STA) ||
        !mf->slots[save_a->src.slot_id].is_spill || !save_x || save_x->op != M65_TXY ||
        !guard_stack_word(mf, test_a, M65_LDA) || test_a->src.slot_id != save_a->src.slot_id ||
        !guard_stack_word(mf, test_arg, M65_LDA) || !mf->slots[test_arg->src.slot_id].is_param ||
        !branch_a || branch_a->op != M65_BNE || branch_a->src.kind != MOP_LABEL ||
        !branch_arg || branch_arg->op != M65_BNE || branch_arg->src.kind != MOP_LABEL ||
        branch_a->src.label_block != branch_arg->src.label_block ||
        branch_arg->next != entry->last || !entry->last || !mf->ir_func ||
        mf->ir_func->ret_type != IR_VOID ||
        (entry->last->op != M65_RTS && entry->last->op != M65_RTL)) {
        return;
    }

    // The second compare runs only when A is zero, so it tests the argument against zero
    test_a->op = M65_CMP;
    test_a->mode = AM_IMM;
    test_a->src = mop_imm(0);
    mir_inst_compute_effects(test_a);
    test_arg->op = M65_CMP;
    mir_inst_compute_effects(test_arg);
}

static void defer_two_argument_guard_spills(MirFunc *mf)
{
    MirBlock *entry = mf->blocks[0];
    MirInst *save_a = entry->first;
    MirInst *save_x = save_a ? save_a->next : NULL;
    MirInst *load_arg = save_x ? save_x->next : NULL;
    MirInst *save_arg = load_arg ? load_arg->next : NULL;
    MirInst *test_a = save_arg ? save_arg->next : NULL;
    MirInst *branch_a = test_a ? test_a->next : NULL;
    MirInst *test_arg = branch_a ? branch_a->next : NULL;
    MirInst *branch_arg = test_arg ? test_arg->next : NULL;
    MirBlock *body;
    MirInst *first;

    if (entry->entry_m8 || !guard_stack_word(mf, save_a, M65_STA) ||
        !mf->slots[save_a->src.slot_id].is_spill || !save_x || save_x->op != M65_TXY ||
        !guard_stack_word(mf, load_arg, M65_LDA) || !mf->slots[load_arg->src.slot_id].is_param ||
        !guard_stack_word(mf, save_arg, M65_STA) || !mf->slots[save_arg->src.slot_id].is_spill ||
        save_arg->src.slot_id == save_a->src.slot_id ||
        !guard_stack_word(mf, test_a, M65_LDA) || test_a->src.slot_id != save_a->src.slot_id ||
        !guard_stack_word(mf, test_arg, M65_LDA) || test_arg->src.slot_id != save_arg->src.slot_id ||
        !branch_a || branch_a->op != M65_BNE || branch_a->src.kind != MOP_LABEL ||
        !branch_arg || branch_arg->op != M65_BNE || branch_arg->src.kind != MOP_LABEL ||
        branch_a->src.label_block != branch_arg->src.label_block ||
        !branch_a->src.label_block || branch_a->src.label_block >= mf->block_count ||
        branch_arg->next != entry->last || !entry->last || !mf->ir_func ||
        mf->ir_func->ret_type != IR_VOID ||
        (entry->last->op != M65_RTS && entry->last->op != M65_RTL)) {
        return;
    }

    body = mf->blocks[branch_a->src.label_block];
    first = body->first;

    if (body->entry_m8 || body->pred_count != 1u || body->preds[0] != entry->id ||
        !first || first->op != M65_LDA || first->width_req != MW_A16) {
        return;
    }

    // The first store leaves A intact, and the second guard can read its incoming stack slot
    test_a->op = M65_ORA;
    test_a->mode = AM_IMM;
    test_a->src = mop_imm(0);
    mir_inst_compute_effects(test_a);
    test_arg->src = load_arg->src;
    mir_inst_compute_effects(test_arg);

    mir_block_remove(entry, load_arg);
    mir_block_remove(entry, save_arg);
    mir_block_insert_before(body, first, load_arg);
    mir_block_insert_before(body, first, save_arg);
}


static uint32_t find_guard_prologue_block(MirFunc *mf, uint8_t *pre_frame,
                                          MirInst **out_sunk_txy, MirInst **out_sunk_sta)
{
    uint32_t cur = 0;
    uint32_t prologue_bid = 0;
    MirInst *cand_txy = NULL;
    MirInst *cand_sta = NULL;
    int depth;

    *out_sunk_txy = NULL;
    *out_sunk_sta = NULL;

    if (mf->is_interrupt || mf->uses_y_frame || mf->block_count < 2u ||
        (mf->frame_bytes == 0 && !mf->saves_y)) {
        return 0;
    }

    defer_guarded_arguments(mf);
    defer_two_argument_guard_spills(mf);
    compare_in_place_argument_guards(mf);

    // Detect leading entry parameter/value saves (sta local_slot and/or txy) eligible for sinking
    {
        MirInst *inst = mf->blocks[0]->first;
        int checked = 0;

        while (inst && checked < 4) {
            if (!cand_txy && inst->op == M65_TXY && mf->saves_y) {
                cand_txy = inst;
            } else if (!cand_sta && inst->op == M65_STA && inst->mode == AM_STACK &&
                       inst->width_req == MW_A16 && inst->src.kind == MOP_STACK_SLOT &&
                       inst->src.slot_id < mf->slot_count &&
                       !mf->slots[inst->src.slot_id].is_param) {
                cand_sta = inst;
            } else if (inst->op == M65_STA && inst->mode == AM_DP && inst->width_req == MW_A16) {
                // Entry A save to DP scratch is already frameless-safe; keep scanning
            } else if (!cand_sta && inst->op == M65_LDA && inst->width_req == MW_A16 &&
                       (inst->mode == AM_DP || inst->mode == AM_ABS ||
                        (inst->mode == AM_STACK && inst->src.kind == MOP_STACK_SLOT &&
                         inst->src.slot_id < mf->slot_count &&
                         mf->slots[inst->src.slot_id].is_param))) {
                // Pure 16-bit load feeding an entry save (e.g. lda z:_m_path_build; sta 1,s)
            } else {
                break;
            }

            inst = inst->next;
            ++checked;
        }
    }

    // If mir_cfg_cleanup merged a fallthrough body into entry block 0 after a guard branch
    // targeting an early return, split block 0 right after that branch so guard sinking sees it
    if (mf->blocks[0]->entry_m8 == 0) {
        MirBlock *b0 = mf->blocks[0];
        MirInst *scan;
        int cur_m8 = 0;

        for (scan = b0->first; scan && scan->next; scan = scan->next) {
            if (scan->op == M65_SEP && scan->mode == AM_IMM && (scan->src.imm & 0x20)) {
                cur_m8 = 1;
            } else if (scan->op == M65_REP && scan->mode == AM_IMM && (scan->src.imm & 0x20)) {
                cur_m8 = 0;
            }

            if (scan == cand_txy || scan == cand_sta) {
                continue;
            }

            if (mir_op_is_branch(scan->op) && scan->op != M65_BRA &&
                scan->src.kind == MOP_LABEL && scan->src.label_block < mf->block_count &&
                scan->src.label_block != 0 && cur_m8 == 0 &&
                block_is_early_return(mf, mf->blocks[scan->src.label_block])) {
                MirBlock *tail_b = mir_func_add_block(mf, "guard_cont");
                MirInst *mv = scan->next;
                uint32_t old_count = mf->block_count;
                uint32_t k;

                // Keep consecutive exits to the same return on the frameless side
                while (mv && mv->next && mir_op_is_branch(mv->op) && mv->op != M65_BRA &&
                       mv->src.kind == MOP_LABEL && mv->src.label_block == scan->src.label_block) {
                    mv = mv->next;
                }

                tail_b->entry_m8 = 0;
                tail_b->exit_m8 = b0->exit_m8;
                b0->exit_m8 = 0;

                while (mv) {
                    MirInst *mn = mv->next;

                    mir_block_remove(b0, mv);
                    mir_block_append(tail_b, mv);
                    mv = mn;
                }

                // Place tail_b at index 1 so b0 still falls through to it directly
                for (k = old_count - 1u; k > 1u; --k) {
                    mf->blocks[k] = mf->blocks[k - 1u];
                    mf->blocks[k]->id = k;
                }

                mf->blocks[1] = tail_b;
                tail_b->id = 1u;

                // Remap branch targets >= 1 by +1 (except tail_b itself which didn't exist)
                for (k = 0; k < mf->block_count; ++k) {
                    MirInst *mi;

                    for (mi = mf->blocks[k]->first; mi; mi = mi->next) {
                        if (mir_op_is_branch(mi->op) && mi->src.kind == MOP_LABEL &&
                            mi->src.label_block >= 1u) {
                            mi->src.label_block += 1u;
                        }
                    }
                }

                mir_func_rebuild_cfg(mf);
                break;
            }

            if (scan->stack_delta != 0 ||
                (scan->src.kind == MOP_STACK_SLOT && scan->src.slot_id < mf->slot_count &&
                 !mf->slots[scan->src.slot_id].is_param) ||
                scan->op == MP_CALL || scan->op == MP_TAILCALL ||
                scan->op == M65_JSR || scan->op == M65_JSL || scan->op == M65_JML ||
                scan->op == MP_RAW ||
                (mf->saves_y && ((scan->defs | scan->clobbers) & MR_Y))) {
                break;
            }
        }
    }

    // Handle entry block with inline early return (mir_cfg_cleanup merged rts into b0):
    // b0 ends with `cond_br cont_id; [lda #imm;] rts` and has succ_count == 1
    if (mf->blocks[0]->entry_m8 == 0 && mf->blocks[0]->succ_count == 1u &&
        mf->blocks[0]->last &&
        (mf->blocks[0]->last->op == M65_RTS || mf->blocks[0]->last->op == M65_RTL) &&
        block_is_frameless_safe_ex(mf, mf->blocks[0], cand_txy, cand_sta)) {
        uint32_t cont_id = mf->blocks[0]->succs[0];
        const MirBlock *contb = mf->blocks[cont_id];

        if (cont_id != 0 && contb->entry_m8 == 0 &&
            contb->pred_count == 1u && contb->preds[0] == 0) {
            uint8_t *tmp = calloc(mf->block_count, sizeof *tmp);

            if (tmp) {
                tmp[0] = 1;

                if (region_allows_sunk_saves(mf, tmp, cont_id, cand_txy, cand_sta)) {
                    pre_frame[0] = 1;
                    *out_sunk_txy = cand_txy;
                    *out_sunk_sta = cand_sta;
                    free(tmp);
                    return cont_id;
                }

                free(tmp);
            }
        }
    }

    // Two short-circuit tests can share either the early return or the framed continuation
    if (mf->blocks[0]->entry_m8 == 0 && mf->blocks[0]->succ_count == 2u &&
        block_is_frameless_safe_ex(mf, mf->blocks[0], cand_txy, cand_sta)) {
        const MirBlock *entry = mf->blocks[0];

        for (uint32_t i = 0; i < 2u; ++i) {
            const MirBlock *check = mf->blocks[entry->succs[i]];
            const MirBlock *shared = mf->blocks[entry->succs[1u - i]];
            const MirBlock *other;
            const MirBlock *early;
            const MirBlock *body;

            if (check == entry || shared == entry || check->entry_m8 != 0 ||
                check->pred_count != 1u || check->succ_count != 2u || shared->pred_count != 2u ||
                (check->succs[0] != shared->id && check->succs[1] != shared->id) ||
                !block_is_frameless_safe(mf, check)) {
                continue;
            }

            other = mf->blocks[check->succs[check->succs[0] == shared->id ? 1u : 0u]];

            if (other == entry || other == check || other->pred_count != 1u) {
                continue;
            }

            if (block_is_early_return(mf, other)) {
                early = other;
                body = shared;
            } else if (block_is_early_return(mf, shared)) {
                early = shared;
                body = other;
            } else {
                continue;
            }

            if (body->entry_m8 != 0) {
                continue;
            }

            pre_frame[0] = 1;
            pre_frame[check->id] = 1;
            pre_frame[early->id] = 1;

            if (region_allows_sunk_saves(mf, pre_frame, body->id, cand_txy, cand_sta)) {
                *out_sunk_txy = cand_txy;
                *out_sunk_sta = cand_sta;
                return body->id;
            }

            pre_frame[0] = 0;
            pre_frame[check->id] = 0;
            pre_frame[early->id] = 0;
        }
    }

    for (depth = 0; depth < 4; ++depth) {
        const MirBlock *b = mf->blocks[cur];
        uint32_t early_id = UINT32_MAX;
        uint32_t cont_id;
        MirInst *use_txy = (cur == 0) ? cand_txy : NULL;
        MirInst *use_sta = (cur == 0) ? cand_sta : NULL;

        if (b->entry_m8 != 0 || !block_is_frameless_safe_ex(mf, b, use_txy, use_sta)) {
            break;
        }

        // A later guard can also end in a return folded into its own block
        if (b->succ_count == 1u && b->last &&
            (b->last->op == M65_RTS || b->last->op == M65_RTL)) {
            cont_id = b->succs[0];
        } else if (b->succ_count == 2u) {
            uint32_t s0 = b->succs[0];
            uint32_t s1 = b->succs[1];
            int early0 = block_is_early_return(mf, mf->blocks[s0]);
            int early1 = block_is_early_return(mf, mf->blocks[s1]);

            if (s0 == cur || s1 == cur || early0 == early1) {
                break;
            }

            early_id = early0 ? s0 : s1;
            cont_id = early0 ? s1 : s0;
        } else {
            break;
        }

        // Only sink if every pred of early_id is in pre_frame and cont_id has only cur as pred
        if (cont_id == cur || pre_frame[cont_id] || mf->blocks[cont_id]->pred_count != 1u ||
            mf->blocks[cont_id]->preds[0] != cur || mf->blocks[cont_id]->entry_m8 != 0) {
            break;
        }

        if (early_id != UINT32_MAX) {
            const MirBlock *eb = mf->blocks[early_id];
            uint32_t pi;
            int early_ok = 1;

            for (pi = 0; pi < eb->pred_count; ++pi) {
                uint32_t pid = eb->preds[pi];

                if (pid != cur && !pre_frame[pid]) {
                    early_ok = 0;
                    break;
                }
            }

            // If early_id is a tiny shared return block, clone a dedicated frameless copy for cur
            if (!early_ok && eb->inst_count <= 4u && early_id != cur + 1u) {
                MirInst *br_inst = NULL;
                MirInst *scan;
                int br_count = 0;

                for (scan = b->first; scan; scan = scan->next) {
                    if (mir_op_is_branch(scan->op) && scan->src.kind == MOP_LABEL &&
                        scan->src.label_block == early_id) {
                        br_inst = scan;
                        ++br_count;
                    }
                }

                if (br_count == 1 && br_inst) {
                    MirBlock *clone_b = mir_func_add_block(mf, "guard_ret");
                    const MirInst *ci;

                    clone_b->entry_m8 = eb->entry_m8;
                    clone_b->exit_m8 = eb->exit_m8;

                    for (ci = eb->first; ci; ci = ci->next) {
                        MirInst *dup = mir_inst_create(mf, ci->op, ci->mode, ci->width_req, ci->src);

                        dup->dst = ci->dst;
                        dup->is_volatile = ci->is_volatile;
                        dup->is_long_call = ci->is_long_call;
                        dup->is_frame_access = ci->is_frame_access;
                        dup->aux = ci->aux;
                        dup->text = ci->text;
                        mir_inst_compute_effects(dup);
                        mir_block_append(clone_b, dup);
                    }

                    br_inst->src.label_block = clone_b->id;
                    mir_func_rebuild_cfg(mf);
                    early_id = clone_b->id;
                    early_ok = 1;
                }
            }

            if (!early_ok) {
                break;
            }
        }

        pre_frame[cur] = 1;

        if (early_id != UINT32_MAX) {
            pre_frame[early_id] = 1;
        }

        if ((cur == 0 && (cand_txy || cand_sta)) || *out_sunk_txy || *out_sunk_sta) {
            MirInst *chk_txy = (cur == 0) ? cand_txy : *out_sunk_txy;
            MirInst *chk_sta = (cur == 0) ? cand_sta : *out_sunk_sta;

            if (!region_allows_sunk_saves(mf, pre_frame, cont_id, chk_txy, chk_sta)) {
                pre_frame[cur] = 0;

                if (early_id != UINT32_MAX) {
                    pre_frame[early_id] = 0;
                }

                break;
            }

            *out_sunk_txy = chk_txy;
            *out_sunk_sta = chk_sta;
        }

        prologue_bid = cont_id;
        cur = cont_id;
    }

    return prologue_bid;
}

static void insert_implied(MirFunc *mf, MirBlock *block, MirInst *before, MirOp op)
{
    mir_block_insert_before(block, before, mir_inst_create(mf, op, AM_IMP, MW_ANY, mop_none()));
}

// X can read the current stack address without touching the value being stored in A
static int32_t reload_frame_base(MirFunc *mf, MirBlock *block, MirInst *before)
{
    int save_flags = !(before->defs & MR_NZ) && register_needed_from(before->next, MR_NZ);

    if (save_flags) {
        insert_implied(mf, block, before, M65_PHP);
    }

    insert_implied(mf, block, before, M65_PHX);
    insert_implied(mf, block, before, M65_TSX);
    insert_implied(mf, block, before, M65_TXY);
    insert_implied(mf, block, before, M65_PLX);

    if (save_flags) {
        insert_implied(mf, block, before, M65_PLP);
    }

    return 2 + save_flags;
}

static void resolve_stack_offset(MirInst *inst, int32_t offset)
{
    uint8_t ignored = inst->src.ignored_read_byte;

    inst->src = mop_imm(offset);
    inst->src.ignored_read_byte = ignored;
}

// A stack operand may sit above the 8-bit N,S range while Y holds an array index
static void lower_deep_stack_operand(MirFunc *mf, MirBlock *block, MirInst *inst,
                                     int32_t offset)
{
    MirInst *after = inst->next;
    int need_nz = register_needed_from(inst->next, MR_NZ);
    int keep_flags = need_nz && (inst->op == M65_STA || inst->op == M65_CMP);

    if (keep_flags) {
        insert_implied(mf, block, inst, M65_PHP);
        ++offset;
    }

    insert_implied(mf, block, inst, M65_PHX);
    insert_implied(mf, block, inst, M65_TSX);
    resolve_stack_offset(inst, offset + 2);
    inst->mode = AM_ABS_X;
    mir_inst_compute_effects(inst);

    if (keep_flags && inst->op == M65_CMP) {
        // Copy the new status byte below saved X so PLX cannot overwrite the comparison flags
        insert_implied(mf, block, after, M65_PHP);
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20)));
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_PHA, AM_IMP, MW_A8, mop_none()));
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_LDA, AM_STACK, MW_A8, mop_imm(2)));
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_STA, AM_STACK, MW_A8, mop_imm(5)));
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_PLA, AM_IMP, MW_A8, mop_none()));
        insert_implied(mf, block, after, M65_PLP);
    }

    insert_implied(mf, block, after, M65_PLX);

    if (keep_flags) {
        insert_implied(mf, block, after, M65_PLP);

        if (inst->op == M65_CMP && inst->width_req == MW_A16) {
            mir_block_insert_before(block, after, mir_inst_create(mf, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20)));
        }
    } else if (need_nz) {
        // All other stack opcodes leave their result in A
        mir_block_insert_before(block, after, mir_inst_create(mf, M65_ORA, AM_IMM, inst->width_req, mop_imm(0)));
    }
}

static void read_guard_argument_from_x(MirFunc *mf, const uint8_t *pre_frame, const MirInst *save)
{
    const MirInst *copy = save->next;
    int keeps_a = copy && copy->op == M65_TYA && copy->width_req == MW_A16;

    // After the first full-width copy, each guard either keeps A or copies the same word again
    for (uint32_t bi = 0; keeps_a && bi < mf->block_count; ++bi) {
        if (pre_frame[bi]) {
            for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                if (((inst->defs | inst->clobbers) & MR_A) && inst->op != M65_TYA) {
                    keeps_a = 0;
                    break;
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        if (pre_frame[bi]) {
            for (MirInst *inst = block->first; inst;) {
                MirInst *next = inst->next;

                if (inst->op == M65_TYA) {
                    if (keeps_a && inst != copy && !register_needed_from(next, MR_NZ)) {
                        mir_block_remove(block, inst);
                    } else {
                        inst->op = M65_TXA;
                        mir_inst_compute_effects(inst);
                    }
                } else if (inst->op == M65_CPY) {
                    inst->op = M65_CPX;
                    mir_inst_compute_effects(inst);
                }

                inst = next;
            }
        }
    }
}

// A single spill word can hold incoming X until the first result needs the same space
static int share_guard_spill(MirFunc *mf, MirBlock *body, const uint8_t *pre_frame)
{
    MirInst *save = body->first;
    MirInst *first_read = save ? save->next : NULL;
    MirInst *store = NULL;
    MirInst *last_read = NULL;

    if (mf->frame_bytes != 2u || body->succ_count || !first_read ||
        save->op != M65_TXY || first_read->op != M65_TYX ||
        register_needed_from(first_read->next, MR_NZ)) {
        return 0;
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        if (bi != body->id && !pre_frame[bi]) {
            return 0;
        }
    }

    for (MirInst *inst = first_read->next; inst; inst = inst->next) {
        if (inst->op == MP_RAW || inst->is_frame_access || mir_op_is_branch(inst->op) ||
            (inst->mode != AM_STACK && ((inst->uses | inst->defs | inst->clobbers) & MR_S)) ||
            (inst->mode == AM_STACK && inst->src.kind != MOP_STACK_SLOT)) {
            return 0;
        }

        if (!last_read && inst->op == M65_TYX) {
            if (!store || inst->prev != store) {
                return 0;
            }

            last_read = inst;
        } else if ((inst->uses | inst->defs | inst->clobbers) & MR_Y) {
            return 0;
        }

        if (last_read) {
            continue;
        }

        if (inst->stack_delta != 0) {
            return 0;
        }

        if (inst->src.kind == MOP_STACK_SLOT && !mf->slots[inst->src.slot_id].is_param) {
            const MirStackSlot *slot = &mf->slots[inst->src.slot_id];

            if (store || !slot->is_spill || slot->addr_taken || slot->size != 2u ||
                slot->frame_offset || inst->src.offset || inst->is_volatile ||
                inst->op != M65_STA || inst->width_req != MW_A16 || inst->mode != AM_STACK) {
                return 0;
            }

            store = inst;
        }
    }

    if (!last_read) {
        return 0;
    }

    // PHX reserves the frame word. PLX retrieves the argument and PHA installs the result
    mir_block_remove(body, save);
    mir_block_remove(body, first_read);
    store->op = M65_PLX;
    store->mode = AM_IMP;
    store->width_req = MW_ANY;
    store->src = mop_none();
    mir_inst_compute_effects(store);
    last_read->op = M65_PHA;
    last_read->width_req = MW_A16;
    mir_inst_compute_effects(last_read);
    mf->saves_y = 0;
    return 1;
}

void mir_frame_lower(MirFunc *mf)
{
    uint32_t i;
    uint32_t bi;
    uint32_t offset = 0;
    int32_t max_param_end = 0;
    int writes_y = 0;
    int shares_y;
    int force_y_frame = mf->force_y_frame;
    uint32_t ret_bytes = (mf->is_long_return || !strcmp(mf->name, "main")) ? 3u : 2u;
    int32_t *block_sp_in;
    uint8_t *visited;
    uint8_t *pre_frame;
    MirOp frame_push = M65_PHA;
    uint32_t *work;
    uint32_t head = 0;
    uint32_t tail = 0;
    uint32_t prologue_bid = 0;
    MirInst *sunk_txy = NULL;
    MirInst *sunk_sta = NULL;
    MirOpnd sunk_sta_slot = mop_none();

    // Eliminate write-only non-volatile local stack slots (e.g. after constant PEA aggregate pushes)
    if (mf->slot_count > 0u) {
        uint8_t *slot_used = calloc(mf->slot_count, 1);

        if (slot_used) {
            for (bi = 0; bi < mf->block_count; ++bi) {
                for (MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                    if (inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id < mf->slot_count) {
                        int is_plain_store = (inst->op == M65_STA || inst->op == M65_STX ||
                                              inst->op == M65_STY || inst->op == M65_STZ) &&
                                             inst->mode == AM_STACK && !inst->is_volatile;

                        if (!is_plain_store) {
                            slot_used[inst->src.slot_id] = 1;
                        }
                    }

                    if (inst->dst.kind == MOP_STACK_SLOT && inst->dst.slot_id < mf->slot_count) {
                        slot_used[inst->dst.slot_id] = 1;
                    }
                }
            }

            for (i = 0; i < mf->slot_count; ++i) {
                MirStackSlot *s = &mf->slots[i];

                if (!s->is_param && !slot_used[i] && s->size > 0u) {
                    for (bi = 0; bi < mf->block_count; ++bi) {
                        MirInst *inst = mf->blocks[bi]->first;

                        while (inst) {
                            MirInst *next = inst->next;

                            if (inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id == i) {
                                MirInst *prev = inst->prev;

                                if (inst->op == M65_STA && prev && prev->op == M65_LDA &&
                                    prev->mode == AM_IMM && !prev->is_volatile) {
                                    MirInst *after = next;

                                    while (after && after->op == M65_PEA) {
                                        after = after->next;
                                    }

                                    if (after && after->op == M65_LDA && after->width_req == MW_A16) {
                                        mir_block_remove(mf->blocks[bi], prev);
                                    }
                                }

                                mir_block_remove(mf->blocks[bi], inst);
                            }

                            inst = next;
                        }
                    }

                    s->size = 0u;
                }
            }

            free(slot_used);
        }
    }

    // Assign packed even-aligned local offsets to all non-parameter stack slots
    for (i = 0; i < mf->slot_count; ++i) {
        MirStackSlot *s = &mf->slots[i];

        if (s->is_param || s->size == 0u) {
            continue;
        }

        // Ensure 2-byte aligned address-taken objects (structs/arrays) land on even stack addresses
        // (SP is even in main and JSR callees, and stack accesses add +1)
        if (s->addr_taken && s->align >= 2u && ((offset + 1u) & 1u)) {
            ++offset;
        }

        s->frame_offset = (int32_t)offset;
        offset += (s->size + 1u) & ~1u;
    }

    mf->frame_bytes = (offset + 1u) & ~1u;

    // Peepholes can remove the last write to Y after registers were assigned
    for (bi = 0; bi < mf->block_count; ++bi) {
        MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (((inst->defs | inst->clobbers) & MR_Y) != 0u) {
                writes_y = 1;
            }

            if (inst->src.kind == MOP_STACK_SLOT) {
                const MirStackSlot *slot = &mf->slots[inst->src.slot_id];

                if (slot->is_param) {
                    int32_t end = slot->param_offset + (int32_t)slot->size;

                    // A direct va_arg access can reach beyond the base slot for unnamed arguments
                    if (inst->mode == AM_STACK) {
                        int32_t access_end = slot->param_offset + inst->src.offset +
                                             (inst->width_req == MW_A8 ? 1 : 2);

                        if (access_end > end) {
                            end = access_end;
                        }
                    }

                    if (end > max_param_end) {
                        max_param_end = end;
                    }
                }
            }
        }
    }

    // An argument that was optimized away needs no frame of its own
    mf->uses_y_frame = (force_y_frame && (mf->frame_bytes || max_param_end)) ||
                       mf->frame_bytes + (uint32_t)max_param_end + ret_bytes + 32u > 250u;
    mf->saves_y = mf->uses_y_frame || writes_y;
    shares_y = mf->uses_y_frame && writes_y;

    mir_func_rebuild_cfg(mf);
    {
        uint32_t cap = mf->block_count + 8u;

        block_sp_in = calloc(cap, sizeof *block_sp_in);
        visited = calloc(cap, sizeof *visited);
        pre_frame = calloc(cap, sizeof *pre_frame);
        work = calloc(cap * 4u + 16u, sizeof *work);
    }

    if (!block_sp_in || !visited || !pre_frame || !work) {
        fputs("zicc: out of memory in mir_frame_lower\n", stderr);
        exit(EXIT_FAILURE);
    }

    prologue_bid = find_guard_prologue_block(mf, pre_frame, &sunk_txy, &sunk_sta);

    // A large delayed frame subtracts SP with TSC/SEC/SBC/TCS, which clobbers A and all flags
    if (prologue_bid && mf->frame_bytes > PUSHED_FRAME_MAX &&
        (entry_block_uses_a(mf, mf->blocks[prologue_bid]) ||
         flags_live_at_block_entry(mf, prologue_bid, MR_FLAGS))) {
        memset(pre_frame, 0, mf->block_count * sizeof *pre_frame);
        prologue_bid = 0;
        sunk_txy = NULL;
        sunk_sta = NULL;
    }

    if (prologue_bid != 0 && (sunk_txy || sunk_sta)) {
        MirBlock *pb = mf->blocks[prologue_bid];
        MirInst *pb_first = pb->first;

        if (sunk_txy) {
            read_guard_argument_from_x(mf, pre_frame, sunk_txy);
            mir_block_remove(mf->blocks[0], sunk_txy);
            mir_block_insert_before(pb, pb_first, sunk_txy);

            if (!sunk_sta && share_guard_spill(mf, pb, pre_frame)) {
                frame_push = M65_PHX;
            } else if (pb_first && pb_first->op == M65_TYX) {
                // TXY just made X and Y equal and set the same flags as TYX
                mir_block_remove(pb, pb_first);
                pb_first = sunk_txy->next;
            }
        }

        // With a pushed frame A survives the prologue, so the save itself can move into the body
        if (sunk_sta && !mf->uses_y_frame && mf->frame_bytes <= PUSHED_FRAME_MAX &&
            region_keeps_a(mf, pre_frame, sunk_txy, sunk_sta) &&
            mir_block_contains(mf->blocks[0], sunk_sta)) {
            mir_block_remove(mf->blocks[0], sunk_sta);
            mir_block_insert_before(pb, pb_first, sunk_sta);

            if (guard_stack_word(mf, pb_first, M65_LDA) &&
                pb_first->src.slot_id == sunk_sta->src.slot_id && !sunk_sta->src.offset) {
                mir_block_remove(pb, pb_first);
            }

            sunk_sta = NULL;
        }

        if (sunk_sta) {
            static const uint8_t free_order[16] = {
                1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 2
            };
            uint32_t pre_dp = collect_region_dp_mask(mf, pre_frame, sunk_txy, sunk_sta);
            uint8_t chosen_w = 1u;
            int found_w = 0;
            uint32_t k;

            for (k = 0; k < 16u; ++k) {
                uint8_t w = free_order[k];

                if (((mf->dp_used_mask | pre_dp) & (1u << w)) == 0u) {
                    chosen_w = w;
                    found_w = 1;
                    break;
                }
            }

            if (!found_w) {
                for (k = 0; k < 16u; ++k) {
                    uint8_t w = free_order[k];

                    if ((pre_dp & (1u << w)) == 0u) {
                        chosen_w = w;
                        break;
                    }
                }
            }

            {
                uint8_t dp_addr = (uint8_t)(2u + chosen_w * 2u);
                MirInst *reload_a = mir_inst_create(mf, M65_LDA, AM_DP, MW_A16, mop_dp(dp_addr));
                MirInst *store_slot;
                MirInst *other_save = pb_first ? pb_first->next : NULL;
                MirInst *first_use = other_save ? other_save->next : NULL;

                sunk_sta_slot = sunk_sta->src;
                sunk_sta->mode = AM_DP;
                sunk_sta->src = mop_dp(dp_addr);
                mir_inst_compute_effects(sunk_sta);
                mf->dp_used_mask |= (1u << chosen_w);

                store_slot = mir_inst_create(mf, M65_STA, AM_STACK, MW_A16, sunk_sta_slot);

                // Save the stack argument first so the register argument stays in A for its first use
                if (guard_stack_word(mf, pb_first, M65_LDA) &&
                    mf->slots[pb_first->src.slot_id].is_param &&
                    guard_stack_word(mf, other_save, M65_STA) &&
                    mf->slots[other_save->src.slot_id].is_spill &&
                    other_save->src.slot_id != sunk_sta_slot.slot_id &&
                    guard_stack_word(mf, first_use, M65_LDA) &&
                    first_use->src.slot_id == sunk_sta_slot.slot_id && !sunk_sta_slot.offset) {
                    mir_block_insert_before(pb, first_use, reload_a);
                    mir_block_insert_before(pb, first_use, store_slot);
                    mir_block_remove(pb, first_use);
                } else {
                    mir_block_insert_before(pb, pb_first, reload_a);
                    mir_block_insert_before(pb, pb_first, store_slot);

                    // A already holds the saved word, so the body's first reload of it is redundant
                    if (guard_stack_word(mf, pb_first, M65_LDA) &&
                        pb_first->src.slot_id == sunk_sta_slot.slot_id && !sunk_sta_slot.offset) {
                        mir_block_remove(pb, pb_first);
                    }
                }
            }
        }
    }

    if (mf->block_count > 0) {
        visited[0] = 1;
        block_sp_in[0] = 0;
        work[tail++] = 0;
    }

    while (head < tail) {
        uint32_t bid = work[head++];
        MirBlock *b = mf->blocks[bid];
        MirInst *inst;
        int32_t cur_extra = block_sp_in[bid];
        int32_t y_adjust = bid == 0 ? 0 : -1;
        MirInst *next;

        for (inst = b->first; inst; inst = next) {
            next = inst->next;

            if (((inst->defs | inst->clobbers) & MR_Y) != 0u) {
                y_adjust = -1;
            }

            if (inst->src.kind == MOP_STACK_SLOT) {
                const MirStackSlot *slot = &mf->slots[inst->src.slot_id];
                int32_t resolved;

                if (mf->uses_y_frame) {
                    if (slot->is_param) {
                        resolved = (int32_t)mf->frame_bytes + 2 + (int32_t)ret_bytes + 1 +
                                   slot->param_offset + inst->src.offset;
                    } else {
                        resolved = slot->frame_offset + 1 + inst->src.offset;
                    }

                    if (shares_y) {
                        if (inst->mode == AM_STACK && y_adjust < 0 &&
                            (force_y_frame || resolved + cur_extra > 255) && !register_needed_from(inst->next, MR_Y)) {
                            y_adjust = cur_extra + reload_frame_base(mf, b, inst);
                        }

                        if (inst->mode == AM_STACK && y_adjust >= 0) {
                            inst->mode = AM_ABS_Y;
                            resolved += y_adjust;
                        } else {
                            resolved += cur_extra;
                        }

                        if (inst->mode == AM_STACK && resolved > 255) {
                            lower_deep_stack_operand(mf, b, inst, resolved);

                            // The temporary saves balance within this one operand
                            continue;
                        }
                    } else if (inst->mode == AM_STACK) {
                        inst->mode = AM_ABS_Y;
                    } else if (inst->is_frame_access && inst->prev && inst->prev->prev &&
                               inst->prev->prev->op == M65_TSC) {
                        // Rewrite tsc; clc; adc #off -> tya; clc; adc #off for Y-frame address
                        inst->prev->prev->op = M65_TYA;
                        mir_inst_compute_effects(inst->prev->prev);
                    }
                } else {
                    if (slot->is_param) {
                        int32_t frame_delta = pre_frame[bid]
                                                  ? 0
                                                  : ((int32_t)mf->frame_bytes +
                                                     (mf->saves_y ? 2 : 0));

                        resolved = frame_delta + (int32_t)ret_bytes + 1 +
                                   slot->param_offset + cur_extra + inst->src.offset;
                    } else {
                        resolved = slot->frame_offset + 1 + cur_extra + inst->src.offset;
                    }
                }

                resolve_stack_offset(inst, resolved);
                mir_inst_compute_effects(inst);
            }

            cur_extra -= inst->stack_delta;

            // Propagate exact SP delta at each mid-block or end-of-block branch
            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                inst->src.label_block < mf->block_count) {
                uint32_t sid = inst->src.label_block;

                if (!visited[sid]) {
                    visited[sid] = 1;
                    block_sp_in[sid] = cur_extra;

                    if (tail < mf->block_count * 4u + 16u) {
                        work[tail++] = sid;
                    }
                }
            } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                       inst->src.kind == MOP_IMM &&
                       (uint32_t)inst->src.imm < mf->jump_table_count) {
                const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                for (uint32_t ei = 0; ei < jt->count; ++ei) {
                    uint32_t sid = jt->targets[ei]->id;

                    if (!visited[sid]) {
                        visited[sid] = 1;
                        block_sp_in[sid] = cur_extra;

                        if (tail < mf->block_count * 4u + 16u) {
                            work[tail++] = sid;
                        }
                    }
                }
            }
        }

        // Propagate block-end SP delta to fallthrough successor
        if ((!b->last || !mir_op_is_terminator(b->last->op)) && bid + 1u < mf->block_count) {
            uint32_t sid = bid + 1u;

            if (!visited[sid]) {
                visited[sid] = 1;
                block_sp_in[sid] = cur_extra;

                if (tail < mf->block_count * 4u + 16u) {
                    work[tail++] = sid;
                }
            }
        }
    }

    if (mf->block_count > 0) {
        insert_prologue(mf, mf->blocks[prologue_bid], frame_push);
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;

        if (pre_frame[bi]) {
            continue;
        }

        while (inst) {
            MirInst *next = inst->next;

            if (inst->op == M65_RTS || inst->op == M65_RTL || inst->op == M65_RTI) {
                insert_epilogue_before(mf, b, inst);
            }

            inst = next;
        }
    }

    free(block_sp_in);
    free(visited);
    free(pre_frame);
    free(work);

    mf->frame_lowered = 1;
}
