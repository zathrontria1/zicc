// Check equality-only operand swaps with live state on either exit

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

typedef enum {
    UNCHANGED,
    LIVE_A,
    LIVE_C,
    LIVE_NZ,
    LIVE_V,
    VOLATILE_SOURCE
} Observation;

static void test_saved_equality(Observation observation, int on_taken)
{
    MirFunc *mf = mir_func_create("saved_equality", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *fallthrough = mir_func_add_block(mf, "unequal");
    MirBlock *taken = mir_func_add_block(mf, "equal");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirBlock *exits[] = {fallthrough, taken};
    MirInst *cmp;
    int i;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_end", 0, 0, 0));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(0x10));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm_sym("_start", 0, SYM_MOD_LOWORD));
    cmp = mir_emit(mf, entry, M65_CMP, AM_DP, MW_A16, mop_dp(0x10));
    cmp->is_volatile = observation == VOLATILE_SOURCE;
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(taken->id));

    for (i = 0; i < 2; ++i) {
        MirBlock *exit = exits[i];

        if (i == on_taken) {
            if (observation == LIVE_A) {
                mir_emit(mf, exit, M65_STA, AM_ABS, MW_A16, mop_sym("_seen", 0, 0, 0));
            } else if (observation == LIVE_C || observation == LIVE_NZ || observation == LIVE_V) {
                MirOp branch = observation == LIVE_C ? M65_BCS : observation == LIVE_V ? M65_BVS : M65_BMI;

                mir_emit(mf, exit, branch, AM_REL, MW_ANY, mop_label(done->id));
            }
        }

        mir_emit(mf, exit, M65_LDA, AM_IMM, MW_A16, mop_imm(i + 1));
        mir_emit(mf, exit, M65_STA, AM_ABS, MW_A16, mop_sym("_decision", 0, 0, 0));
        mir_emit(mf, exit, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    }

    mir_emit(mf, done, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (observation == UNCHANGED || observation == LIVE_V) {
        assert(cmp->mode == AM_IMM && cmp->src.sym && cmp->src.sym_mod == SYM_MOD_LOWORD);
    } else if (observation == VOLATILE_SOURCE) {
        assert(cmp->mode == AM_DP && cmp->src.dp_addr == 0x10 && cmp->is_volatile);
    } else {
        assert(cmp->mode == AM_DP || (cmp->mode == AM_ABS && cmp->src.sym && !strcmp(cmp->src.sym, "_end")));
    }

    mir_func_destroy(mf);
}

typedef enum {
    FLAGS_ONLY, KEEP_LOW, KEEP_INDEX, TAKEN_INDEX, INDEXED_OPERAND, BYTE_OPERAND,
    RELOAD, VOLATILE_RELOAD, HIGH_COMPARE, LIVE_COMPARE_CARRY, NONZERO_HIGH
} ReturnUse;

static void test_returned_high_word(int from_x, ReturnUse use)
{
    MirFunc *mf = mir_func_create("returned_high", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *unequal = mir_func_add_block(mf, "unequal");
    MirBlock *equal = mir_func_add_block(mf, "equal");
    MirOp save = from_x ? M65_TXY : M65_TYX;
    MirOp restore = from_x ? M65_TYX : M65_TXY;
    MirOp store_index = from_x ? M65_STY : M65_STX;
    MirOp expected = save;
    MirWidthReq width = use == BYTE_OPERAND ? MW_A8 : MW_A16;
    MirInst *before = NULL;
    MirInst *cmp;
    MirInst *test;

    mir_emit_call(mf, entry, "_result", 0, MR_A | MR_X | MR_Y | MR_FLAGS | MR_MEM);
    if (use == RELOAD || use == VOLATILE_RELOAD) {
        mir_emit(mf, entry, from_x ? M65_STX : M65_STY, AM_DP, MW_ANY, mop_dp(2));
    } else if (use < HIGH_COMPARE) {
        before = mir_emit(mf, entry, save, AM_IMP, MW_ANY, mop_none());
    }

    if (use == INDEXED_OPERAND) {
        cmp = mir_emit(mf, entry, M65_CMP, from_x ? AM_ABS_Y : AM_ABS_X, width, mop_sym("_operand", 0, 0, 0));
    } else {
        cmp = mir_emit(mf, entry, M65_CMP, AM_IMM, width, mop_imm(7));
    }

    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(unequal->id));
    if (use == RELOAD || use == VOLATILE_RELOAD) {
        test = mir_emit(mf, entry, from_x ? M65_LDX : M65_LDY, AM_DP, MW_ANY, mop_dp(2));
        test->is_volatile = use == VOLATILE_RELOAD;
    } else if (use >= HIGH_COMPARE) {
        test = mir_emit(mf, entry, from_x ? M65_CPX : M65_CPY, AM_IMM, MW_ANY, mop_imm(use == NONZERO_HIGH));
    } else {
        test = mir_emit(mf, entry, restore, AM_IMP, MW_ANY, mop_none());
    }

    if (use == KEEP_LOW || use == KEEP_INDEX) {
        mir_emit(mf, entry, use == KEEP_LOW ? M65_STA : store_index, AM_ABS, MW_A16, mop_sym("_seen", 0, 0, 0));
    }

    mir_emit(mf, entry, use == LIVE_COMPARE_CARRY ? M65_BCS : M65_BEQ, AM_REL, MW_ANY, mop_label(equal->id));

    if (use == TAKEN_INDEX) {
        mir_emit(mf, unequal, store_index, AM_ABS, MW_ANY, mop_sym("_seen", 0, 0, 0));
    }

    mir_emit(mf, unequal, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, unequal, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, unequal, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, equal, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, equal, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, equal, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (use == FLAGS_ONLY || use == INDEXED_OPERAND || use == RELOAD || use == HIGH_COMPARE) {
        expected = from_x ? M65_TXA : M65_TYA;
    } else if (use == VOLATILE_RELOAD) {
        expected = from_x ? M65_LDX : M65_LDY;
    } else if (use == LIVE_COMPARE_CARRY || use == NONZERO_HIGH) {
        expected = from_x ? M65_CPX : M65_CPY;
    }

    if (test->op != expected) {
        fprintf(stderr, "source X=%d use=%d: got %d, expected %d\n", from_x, use, test->op, expected);
    }

    assert(test->op == expected);

    if (use == TAKEN_INDEX || (use == INDEXED_OPERAND && cmp->mode == (from_x ? AM_ABS_Y : AM_ABS_X))) {
        assert(before->next == cmp);
    }

    mir_func_destroy(mf);
}

int main(void)
{
    int exit;

    for (exit = 0; exit < 2; ++exit) {
        test_saved_equality(UNCHANGED, exit);
        test_saved_equality(LIVE_A, exit);
        test_saved_equality(LIVE_C, exit);
        test_saved_equality(LIVE_NZ, exit);
        test_saved_equality(LIVE_V, exit);
        test_saved_equality(VOLATILE_SOURCE, exit);

        for (int use = FLAGS_ONLY; use <= NONZERO_HIGH; ++use) {
            test_returned_high_word(exit, (ReturnUse)use);
        }
    }

    puts("Saved equality comparison tests passed");
    return 0;
}
