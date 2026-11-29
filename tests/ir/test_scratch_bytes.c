#include <assert.h>
#include <stdio.h>
#include "../../src/ir/ir_backend.h"

static void check_partial_write(int read_high)
{
    MirFunc *mf = mir_func_create("partial_write", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *out = mir_func_add_block(mf, "out");
    MirInst *save = mir_emit(mf, entry, M65_STX, AM_DP, MW_ANY, mop_dp(4));
    MirInst *inst;
    int kept = 0;

    mir_emit(mf, entry, M65_STA, AM_DP, MW_A8, mop_dp(4));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0x7821));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(out->id));
    mir_emit(mf, out, M65_LDA, AM_DP, read_high ? MW_A16 : MW_A8, mop_dp(4));

    if (!read_high) {
        mir_emit(mf, out, M65_AND, AM_IMM, MW_A16, mop_imm(255));
    }

    mir_emit(mf, out, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst == save) {
            kept = 1;
        }
    }

    assert(kept == read_high);
    mir_func_destroy(mf);
}

int main(void)
{
    check_partial_write(0);
    check_partial_write(1);
    puts("partial dp writes: OK");
    return 0;
}
