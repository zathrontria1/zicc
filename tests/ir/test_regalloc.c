// Unit tests for MIR 3-tier register allocator (X/Y, DP, stack), coalescing, and global M8 width

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_call_crossing_uses_y_then_spills(void)
{
    MirFunc *mf = mir_func_create("call_spill", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t v_y = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    uint32_t v_across = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    uint32_t v_local = mir_func_add_vreg(mf, RC_ANY, 2, 0);

    // v_y lives across an unknown call and only uses STA/LDA -> callee-saved Y (Tier 0)
    // v_across lives across an unknown call and is used in ADC -> spills to stack (Tier 2)
    // v_local does not cross the call -> stays in DP scratch (Tier 1)
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(11));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_vreg(v_y));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(42));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_vreg(v_across));
    mir_emit_call(mf, entry, "_external_fn", 0, MR_A | MR_X | MR_FLAGS | MR_MEM | MR_ALL_DP);
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_vreg(v_local));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_vreg(v_y));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_DP, MW_A16, mop_vreg(v_across));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_DP, MW_A16, mop_vreg(v_local));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_regalloc(mf, NULL, NULL, NULL);
    mir_width_place(mf);
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr) == 1);
    assert(mf->vregs[v_y].tier == TIER_PHYS && mf->vregs[v_y].loc == REG_Y);
    assert(mf->vregs[v_across].tier == TIER_STACK);
    assert(mf->vregs[v_local].tier == TIER_DP);
    assert(mf->saves_y == 1);
    assert(mf->frame_bytes == 2u);
    assert(mf->has_unknown_call == 1);

    mir_func_destroy(mf);
}

static void test_tier0_x_and_copy_coalescing(void)
{
    MirFunc *mf = mir_func_create("x_coalesce", 2);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t v_ptr = mir_func_add_vreg(mf, RC_ANY, 2, 1);
    uint32_t v_alias = mir_func_add_vreg(mf, RC_ANY, 2, 1);

    // Incoming X param copied to v_ptr -> v_alias -> X indexed load: coalesced to REG_X
    mir_emit_copy(mf, entry, mop_vreg(v_ptr), mop_phys(REG_X), MW_A16);
    mir_emit_copy(mf, entry, mop_vreg(v_alias), mop_vreg(v_ptr), MW_A16);
    mir_emit_copy(mf, entry, mop_phys(REG_X), mop_vreg(v_alias), MW_A16);
    mir_emit(mf, entry, M65_LDA, AM_ABS_X, MW_A16, mop_sym("$0002", 0, 0, 0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_regalloc(mf, NULL, NULL, NULL);
    mir_peephole_optimize(mf, NULL);
    mir_width_place(mf);
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr) == 1);
    assert(mf->vregs[v_ptr].tier == TIER_PHYS && mf->vregs[v_ptr].loc == REG_X);
    assert(mf->vregs[v_alias].tier == TIER_PHYS && mf->vregs[v_alias].loc == REG_X);
    assert(mf->dp_used_mask == 0u);
    assert(mf->frame_bytes == 0u);
    assert(entry->inst_count == 2u); // Only lda a:$0002,x and rts

    mir_func_destroy(mf);
}

static void test_known_helper_preserves_nonconflicting_dp(void)
{
    MirFunc *mf = mir_func_create("helper_dp", 3);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t v_saved = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    uint32_t mul_dp = 0;

    assert(mir_helper_dp_clobbers("__mul16", &mul_dp) == 1);

    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(99));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_vreg(v_saved));
    mir_emit_call(mf, entry, "__mul16", 0,
                  MR_A | MR_X | MR_FLAGS | MR_MEM | (mul_dp << MR_DP_SHIFT));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_DP, MW_A16, mop_vreg(v_saved));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_regalloc(mf, NULL, NULL, NULL);
    mir_width_place(mf);
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr) == 1);
    // __mul16 only clobbers word 4 ($0A), so v_saved fits in a free DP word with 0-byte frame
    assert(mf->vregs[v_saved].tier == TIER_DP);
    assert((mul_dp & (1u << mf->vregs[v_saved].loc)) == 0);
    assert(mf->frame_bytes == 0u);
    assert(mf->has_unknown_call == 0);

    mir_func_destroy(mf);
}

static void test_fixed_helper_operands(void)
{
    MirFunc *mf = mir_func_create("helper_args", 5);
    MirBlock *b = mir_func_add_block(mf, "entry");
    uint32_t temporary = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    MirInst *call;

    // A later temporary cannot overwrite an argument already stored for the helper
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_vreg(temporary));
    mir_emit(mf, b, M65_ADC, AM_DP, MW_A16, mop_vreg(temporary));
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(6));
    call = mir_emit_call(mf, b, "__mul16", 0, MR_A | MR_X | MR_FLAGS | MR_MEM | mir_dp_bit(4));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_A16, mop_none());
    assert((call->uses & MR_ALL_DP) == (mir_dp_bit(0) | mir_dp_bit(2)));
    mir_regalloc(mf, NULL, NULL, NULL);
    assert(mf->vregs[temporary].tier == TIER_DP);
    assert(mf->vregs[temporary].loc != 0u);
    mir_func_destroy(mf);
}

static void check_helper_word_preference(int overwritten)
{
    MirFunc *mf = mir_func_create("helper_word_preference", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    uint32_t word = mir_func_add_vreg(mf, RC_DP_WORD, 2, 0);
    MirInst *read;

    mir_emit(mf, block, M65_STA, AM_DP, MW_A16, mop_vreg(word));
    mir_emit(mf, block, M65_EOR, AM_DP, MW_A16, mop_vreg(word));

    if (overwritten) {
        mir_emit(mf, block, M65_STA, AM_DP, MW_A16, mop_dp(6));
    }

    read = mir_emit(mf, block, M65_LDA, AM_DP, MW_A16, mop_vreg(word));
    mir_emit(mf, block, M65_STA, AM_DP, MW_A16, mop_dp(6));
    mir_emit_call(mf, block, "__mul16", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    mir_emit(mf, block, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_regalloc(mf, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(read->src.kind == MOP_DP_SLOT);
    assert((read->src.dp_addr == 6u) == !overwritten);
    mir_func_destroy(mf);
}

static void test_hot_bank_allocated_first(void)
{
    MirFunc *mf = mir_func_create("adjacent_far", 6);
    MirBlock *b = mir_func_add_block(mf, "entry");
    uint32_t lo = mir_func_add_vreg(mf, RC_DP_PTR, 2, 1);
    uint32_t hi = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    int i;

    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_vreg(lo));
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_vreg(hi));
    mir_emit(mf, b, M65_STZ, AM_DP, MW_A16, mop_dp(2));

    // The bank has higher allocation priority and scratch word zero is unavailable
    for (i = 0; i < 3; ++i) {
        mir_emit(mf, b, M65_ADC, AM_DP, MW_A16, mop_vreg(hi));
    }

    mir_emit(mf, b, M65_ADC, AM_DP, MW_A16, mop_vreg(lo));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_regalloc(mf, NULL, NULL, NULL);
    assert(mf->vregs[lo].tier == TIER_DP && mf->vregs[hi].tier == TIER_DP);
    assert(mf->vregs[hi].loc == mf->vregs[lo].loc + 1u);
    mir_func_destroy(mf);
}

static void test_global_width_stays_m8_in_loop(void)
{
    MirFunc *mf = mir_func_create("m8_loop", 4);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *loop = mir_func_add_block(mf, "loop");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *inst;
    int loop_switches = 0;

    loop->loop_depth = 1;

    mir_emit(mf, entry, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(loop->id));

    mir_emit(mf, loop, M65_LDA, AM_ABS_X, MW_A8, mop_sym("_src", 0, 0, 0));
    mir_emit(mf, loop, M65_STA, AM_ABS_X, MW_A8, mop_sym("_dst", 0, 0, 0));
    mir_emit(mf, loop, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, loop, M65_CPX, AM_IMM, MW_ANY, mop_imm(16));
    mir_emit(mf, loop, M65_BCC, AM_REL, MW_ANY, mop_label(loop->id));

    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_regalloc(mf, NULL, NULL, NULL);
    mir_width_place(mf);
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr) == 1);
    assert(loop->entry_m8 == 1);

    for (inst = loop->first; inst && inst->op != M65_BCC; inst = inst->next) {
        if (inst->op == M65_SEP || inst->op == M65_REP) {
            ++loop_switches;
        }
    }

    // Zero sep/rep switches along the loop body and backedge; rep #$20 sits only on exit fallthrough
    assert(loop_switches == 0);
    assert(loop->last && loop->last->op == M65_REP);

    mir_func_destroy(mf);
}

static void test_return_registers(IrType type, uint32_t expected, int use_x)
{
    IrFunc *f = ir_func_create("return_value", type, AS_NONE);
    MirFunc *mf = mir_func_create("return_value", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t value = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    int assigned_x;

    mf->ir_func = f;
    mir_emit_copy(mf, entry, mop_vreg(value), mop_phys(REG_X), MW_A16);
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_vreg(value));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    assert(mir_return_uses(mf) == expected);
    mir_regalloc(mf, NULL, NULL, NULL);
    assigned_x = mf->vregs[value].tier == TIER_PHYS && mf->vregs[value].loc == REG_X;
    assert(assigned_x == use_x);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_cold_index_operand(int overwrite)
{
    IrFunc *f = ir_func_create("cold_index", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("cold_index", 1);
    MirBlock *pre = mir_func_add_block(mf, "pre");
    MirBlock *loop = mir_func_add_block(mf, "loop");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    uint32_t idx = mir_func_add_vreg(mf, RC_ANY, 2, 0);
    MirInst *operand;

    mf->ir_func = f;
    loop->loop_depth = 1;
    mir_emit_copy(mf, pre, mop_vreg(idx), mop_imm(7), MW_A16);
    mir_emit(mf, pre, M65_BRA, AM_REL, MW_ANY, mop_label(loop->id));
    mir_emit_copy(mf, loop, mop_phys(REG_Y), mop_vreg(idx), MW_A16);
    mir_emit(mf, loop, M65_LDA, AM_ABS_Y, MW_A16, mop_sym("_data", 0, 0, 0));
    mir_emit(mf, loop, M65_BNE, AM_REL, MW_ANY, mop_label(loop->id));
    mir_emit(mf, loop, M65_BRA, AM_REL, MW_ANY, mop_label(exit->id));
    mir_emit(mf, exit, M65_LDA, AM_DP, MW_A16, mop_vreg(idx));
    mir_emit(mf, exit, M65_ASL, AM_ACC, MW_A16, mop_none());

    if (overwrite) {
        mir_emit(mf, exit, M65_STA, AM_DP, MW_A16, mop_vreg(idx));
    }

    mir_emit(mf, exit, M65_CLC, AM_IMP, MW_ANY, mop_none());
    operand = mir_emit(mf, exit, M65_ADC, AM_DP, MW_A16, mop_vreg(idx));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_regalloc(mf, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(operand->src.kind == MOP_DP_SLOT);
    assert((mf->vregs[idx].tier == TIER_PHYS && mf->vregs[idx].loc == REG_Y) == !overwrite);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_cold_index_operand(0);
    check_cold_index_operand(1);
    test_return_registers(IR_VOID, 0, 1);
    test_return_registers(IR_U16, MR_A, 1);
    test_return_registers(IR_U32, MR_A | MR_X, 0);
    test_return_registers(IR_U64, 15u << MR_DP_SHIFT, 1);
    test_call_crossing_uses_y_then_spills();
    test_tier0_x_and_copy_coalescing();
    test_known_helper_preserves_nonconflicting_dp();
    test_global_width_stays_m8_in_loop();
    test_fixed_helper_operands();
    check_helper_word_preference(0);
    check_helper_word_preference(1);
    test_hot_bank_allocated_first();
    puts("test_regalloc: OK");
    return 0;
}
