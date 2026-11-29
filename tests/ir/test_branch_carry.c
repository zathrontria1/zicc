// Check carry delivered by the taken and fallthrough paths of unsigned branches

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef enum {
    SAME_BLOCK,
    NEXT_BLOCK,
    COMPARE_AGAIN,
    TWO_PATHS
} CarryPath;

static void test_carry_path(CarryPath path, int want_set)
{
    MirFunc *mf = mir_func_create("carry_path", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *work = path == SAME_BLOCK ? entry : mir_func_add_block(mf, "work");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirOp setup = want_set ? M65_SEC : M65_CLC;
    unsigned setups = 0;
    uint32_t i;

    if (path == TWO_PATHS) {
        mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(work->id));
    }

    mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(4));
    mir_emit(mf, entry, want_set ? M65_BCC : M65_BCS, AM_REL, MW_ANY, mop_label(done->id));

    if (path == COMPARE_AGAIN) {
        mir_emit(mf, entry, M65_CMP, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0))->is_volatile = 1;
    }

    if (work != entry) {
        mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(work->id));
    }

    mir_emit(mf, work, setup, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, work, M65_ROL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, work, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (i = 0; i < mf->block_count; ++i) {
        const MirInst *inst;

        for (inst = mf->blocks[i]->first; inst; inst = inst->next) {
            setups += inst->op == setup;
        }
    }

    assert(setups == (path == COMPARE_AGAIN || path == TWO_PATHS ? 1u : 0u));
    mir_func_destroy(mf);
}

int main(void)
{
    int carry;

    for (carry = 0; carry <= 1; ++carry) {
        test_carry_path(SAME_BLOCK, carry);
        test_carry_path(NEXT_BLOCK, carry);
        test_carry_path(COMPARE_AGAIN, carry);
        test_carry_path(TWO_PATHS, carry);
    }

    puts("Branch carry tests passed");
    return 0;
}
