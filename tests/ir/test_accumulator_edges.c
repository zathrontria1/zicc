// Check that accumulator facts follow each actual control-flow edge

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef enum {
    TAKEN,
    DIFFERENT_VALUES,
    SAME_VALUES,
    LIVE_FLAGS,
    VOLATILE_RELOAD,
    ADDRESS_TAKEN
} BranchCase;

static void test_entry_value(BranchCase situation)
{
    MirFunc *mf = mir_func_create("entry_value", 0);
    MirBlock *pre = mir_func_add_block(mf, "pre");
    MirBlock *other = mir_func_add_block(mf, "other");
    MirBlock *target = mir_func_add_block(mf, "target");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *reload;
    unsigned reads = 0;
    uint32_t i;

    if (situation == ADDRESS_TAKEN) {
        // An indirect return can enter this block with a different accumulator
        mir_emit(mf, pre, M65_PEA, AM_ABS, MW_ANY, mop_label(target->id));
        mir_emit(mf, pre, M65_PLY, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, pre, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    mir_emit(mf, pre, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    mir_emit(mf, pre, M65_CMP, AM_IMM, MW_A16, mop_imm(4));
    mir_emit(mf, pre, M65_BCS, AM_REL, MW_ANY, mop_label(target->id));

    if (situation == DIFFERENT_VALUES) {
        mir_emit(mf, pre, M65_LDA, AM_IMM, MW_A16, mop_imm(27));
        mir_emit(mf, pre, M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
    } else if (situation == SAME_VALUES) {
        mir_emit(mf, pre, M65_BEQ, AM_REL, MW_ANY, mop_label(target->id));
    }

    mir_emit(mf, pre, M65_LDA, AM_IMM, MW_A16, mop_imm(71));
    mir_emit(mf, pre, M65_STA, AM_ABS, MW_A16, mop_sym("_fallthrough", 0, 0, 0));
    mir_emit(mf, pre, M65_BRA, AM_REL, MW_ANY, mop_label(other->id));
    mir_emit(mf, other, M65_LDA, AM_IMM, MW_A16, mop_imm(53));
    mir_emit(mf, other, M65_RTS, AM_IMP, MW_A16, mop_none());
    reload = mir_emit(mf, target, M65_LDA, AM_DP, MW_A16, mop_dp(0x06));
    reload->is_volatile = situation == VOLATILE_RELOAD;

    if (situation == LIVE_FLAGS) {
        mir_emit(mf, target, M65_BMI, AM_REL, MW_ANY, mop_label(done->id));
    }

    mir_emit(mf, target, M65_DEC, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (i = 0; i < mf->block_count; ++i) {
        const MirInst *inst;

        for (inst = mf->blocks[i]->first; inst; inst = inst->next) {
            reads += inst->op == M65_LDA && inst->mode == AM_DP && inst->src.dp_addr == 0x06;
        }
    }

    assert(reads == (situation == TAKEN || situation == SAME_VALUES ? 0u : 1u));
    mir_func_destroy(mf);
}

int main(void)
{
    test_entry_value(TAKEN);
    test_entry_value(DIFFERENT_VALUES);
    test_entry_value(SAME_VALUES);
    test_entry_value(LIVE_FLAGS);
    test_entry_value(VOLATILE_RELOAD);
    test_entry_value(ADDRESS_TAKEN);
    puts("Accumulator branch-edge tests passed");
    return 0;
}
