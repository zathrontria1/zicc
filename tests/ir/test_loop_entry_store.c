#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_entry_store(int read_high_byte, int read_in_compare, int volatile_save)
{
    IrFunc *f = ir_func_create("entry_store", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("entry_store", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *loop = mir_func_add_block(mf, "loop");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirInst *save;
    MirInst *skip;

    mf->ir_func = f;
    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_limit", 0, 0, 0));
    save = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(8));
    save->is_volatile = (uint8_t)volatile_save;

    if (read_in_compare) {
        mir_emit(mf, entry, M65_CMP, AM_DP, MW_A16, mop_dp(8))->is_volatile = 1;
    } else {
        mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(1));
    }

    skip = mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(exit->id));
    mir_emit(mf, loop, M65_DEC, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, loop, M65_BNE, AM_REL, MW_ANY, mop_label(loop->id));

    if (read_high_byte) {
        mir_emit(mf, exit, M65_LDA, AM_DP, MW_A8, mop_dp(9))->is_volatile = 1;
    }

    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert((skip->next == save) == (!read_high_byte && !read_in_compare && !volatile_save));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_entry_store(0, 0, 0);
    check_entry_store(1, 0, 0);
    check_entry_store(0, 1, 0);
    check_entry_store(0, 0, 1);
    puts("test_loop_entry_store: OK");
    return 0;
}
