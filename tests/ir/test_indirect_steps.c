#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_indirect_step(uint8_t pointer, int keep_a, int keep_y, int volatile_read, int volatile_write)
{
    IrFunc *f = ir_func_create("indirect_step", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("indirect_step", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd zero = mop_sym("$0000", 0, 0, 0);
    unsigned updates = 0;
    int fold = pointer == 8 && !keep_a && !keep_y && !volatile_read && !volatile_write;

    mf->ir_func = f;
    mir_emit(mf, b, M65_LDA, AM_IND_DP, MW_A16, mop_dp(8))->is_volatile = (uint8_t)volatile_read;
    mir_emit(mf, b, M65_TAY, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, M65_DEY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, M65_LDX, AM_DP, MW_ANY, mop_dp(pointer));
    mir_emit(mf, b, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, M65_STA, AM_ABS_X, MW_A16, zero)->is_volatile = (uint8_t)volatile_write;

    if (keep_a) {
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0))->is_volatile = 1;
    }

    if (keep_y) {
        mir_emit(mf, b, M65_STY, AM_ABS, MW_ANY, mop_sym("_result", 0, 0, 0))->is_volatile = 1;
    }

    mir_emit(mf, b, M65_STX, AM_ABS, MW_ANY, mop_sym("_pointer", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (MirInst *inst = b->first; inst; inst = inst->next) {
        if (inst->op == M65_DEC && inst->mode == AM_ABS_X) {
            assert(inst->prev && inst->prev->op == M65_LDX && inst->prev->src.dp_addr == pointer);
            ++updates;
        }
    }

    assert(updates == (unsigned)fold);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_indirect_step(8, 0, 0, 0, 0);
    check_indirect_step(10, 0, 0, 0, 0);
    check_indirect_step(8, 1, 0, 0, 0);
    check_indirect_step(8, 0, 1, 0, 0);
    check_indirect_step(8, 0, 0, 1, 0);
    check_indirect_step(8, 0, 0, 0, 1);
    puts("test_indirect_steps: OK");
    return 0;
}
