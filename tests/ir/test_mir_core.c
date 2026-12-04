// Unit tests for 65816 MIR core constructors, addressing modes, effects, and verifier

#include "../../src/ir/mir.h"
#include <assert.h>
#include <stdio.h>

static void test_valid_mir_and_width_verification(void)
{
    MirFunc *mf = mir_func_create("byte_store", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *inst;

    mir_emit(mf, entry, M65_SEP, AM_IMM, MW_SET_A8, mop_imm(0x20));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A8, mop_imm(0x55));
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A8, mop_sym("_flag", 0, 0, 0));
    mir_emit(mf, entry, M65_REP, AM_IMM, MW_SET_A16, mop_imm(0x20));
    inst = mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0x1234));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    assert((inst->defs & MR_A) != 0);
    assert((inst->defs & MR_NZ) == MR_NZ);

    mf->regalloc_done = 1;
    mf->width_placed = 1;
    assert(mir_func_verify(mf, stderr) == 1);

    mir_func_destroy(mf);
}

static void test_verifier_catches_illegal_addressing_mode(void)
{
    MirFunc *mf = mir_func_create("bad_mode", 2);
    MirBlock *entry = mir_func_add_block(mf, "entry");

    // 65816 STX does not support stack-relative addressing
    mir_emit(mf, entry, M65_STX, AM_STACK, MW_ANY, mop_imm(1));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    assert(mir_func_verify(mf, NULL) == 0);
    mir_func_destroy(mf);
}

static void test_verifier_catches_m8_leak_at_return(void)
{
    MirFunc *mf = mir_func_create("bad_width", 3);
    MirBlock *entry = mir_func_add_block(mf, "entry");

    mir_emit(mf, entry, M65_SEP, AM_IMM, MW_SET_A8, mop_imm(0x20));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A8, mop_imm(1));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    mf->width_placed = 1;
    assert(mir_func_verify(mf, NULL) == 0);
    mir_func_destroy(mf);
}

static void test_helper_clobbers_table(void)
{
    uint32_t mask = 0;

    assert(mir_helper_dp_clobbers("__mul16", &mask) == 1);
    assert(mask == 0x0010u);
    assert(mir_helper_dp_clobbers("__udiv16", &mask) == 1);
    assert(mask == 0x0011u);
    assert(mir_helper_dp_clobbers("__unknown_fn", &mask) == 0);
}

static void test_overlapping_scratch_bytes(void)
{
    MirFunc *mf = mir_func_create("partial_dp", 4);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t first = mir_dp_bit(0);
    uint32_t second = mir_dp_bit(1);
    MirInst *write = mir_emit(mf, entry, M65_STX, AM_DP, MW_A8, mop_dp(3));
    MirInst *byte = mir_emit(mf, entry, M65_STA, AM_DP, MW_A8, mop_dp(4));
    MirInst *word = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(4));
    MirInst *near = mir_emit(mf, entry, M65_LDA, AM_IND_DP, MW_A8, mop_dp(1));
    MirInst *far = mir_emit(mf, entry, M65_LDA, AM_IND_LONG_Y, MW_A8, mop_dp(3));
    MirInst *edge = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(33));

    assert((write->defs & MR_ALL_DP) == (first | second));
    assert((write->uses & MR_ALL_DP) == (first | second));
    assert((byte->defs & MR_ALL_DP) == second && (byte->uses & MR_ALL_DP) == second);
    assert((word->defs & MR_ALL_DP) == second && !(word->uses & MR_ALL_DP));
    assert((near->uses & (MR_DP_CTR | first)) == (MR_DP_CTR | first));
    assert((far->uses & MR_ALL_DP) == (first | second));
    assert((edge->defs & (mir_dp_bit(15) | MR_MEM)) == (mir_dp_bit(15) | MR_MEM));
    mir_func_destroy(mf);
}

static void test_independent_table_growth(void)
{
    MirFunc *mf = mir_func_create("mixed_tables", 0);
    MirBlock *targets[2];
    uint8_t bytes[2] = {17, 29};

    targets[0] = mir_func_add_block(mf, "case");
    targets[1] = mir_func_add_block(mf, "default");
    assert(mir_func_add_jump_table(mf, targets, 2) == 0);

    for (unsigned i = 0; i < 9; ++i) {
        mir_func_add_rodata(mf, "lookup", bytes, sizeof bytes);
        assert(mf->jump_table_count == 1);
        assert(mf->jump_tables[0].count == 2);
        assert(mf->jump_tables[0].targets[0] == targets[0]);
        assert(mf->jump_tables[0].targets[1] == targets[1]);
        assert(mf->rodata_tables[i].bytes[1] == 29);
    }

    mir_func_destroy(mf);
}

int main(void)
{
    test_independent_table_growth();
    test_overlapping_scratch_bytes();
    test_valid_mir_and_width_verification();
    test_verifier_catches_illegal_addressing_mode();
    test_verifier_catches_m8_leak_at_return();
    test_helper_clobbers_table();
    puts("test_mir_core: OK");
    return 0;
}
