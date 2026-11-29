#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_y_update(MirOp update, MirWidthReq width, uint32_t live, int volatile_read, int volatile_store)
{
    IrFunc *f = ir_func_create("y_update", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("y_update", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd address = mop_sym("_field", 2, 0, 0);
    MirInst *read;
    MirInst *store;
    unsigned direct = 0;

    mf->ir_func = f;
    read = mir_emit(mf, b, M65_LDA, AM_ABS_Y, width, address);
    read->is_volatile = (uint8_t)volatile_read;
    mir_emit(mf, b, update, AM_ACC, width, mop_none());
    store = mir_emit(mf, b, M65_STA, AM_ABS_Y, width, address);
    store->is_volatile = (uint8_t)volatile_store;

    if (live & MR_X) {
        mir_emit(mf, b, M65_STX, AM_ABS, MW_ANY, mop_sym("_saved", 0, 0, 0))->is_volatile = 1;
    }

    if (live & MR_A) {
        mir_emit(mf, b, M65_STA, AM_ABS, width, mop_sym("_saved", 0, 0, 0))->is_volatile = 1;
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (MirInst *inst = b->first; inst; inst = inst->next) {
        if (inst->op == update && inst->mode == AM_ABS_X) {
            assert(inst->prev && inst->prev->op == M65_TYX);
            assert(inst->width_req == width && inst->src.offset == 2 && (inst->defs & MR_NZ) == MR_NZ);
            ++direct;
        }
    }

    assert(direct == (unsigned)(!live && !volatile_read && !volatile_store));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_y_update(M65_DEC, MW_A16, 0, 0, 0);
    check_y_update(M65_INC, MW_A8, 0, 0, 0);
    check_y_update(M65_LSR, MW_A16, 0, 0, 0);
    check_y_update(M65_ASL, MW_A8, MR_X, 0, 0);
    check_y_update(M65_DEC, MW_A16, MR_A, 0, 0);
    check_y_update(M65_INC, MW_A16, 0, 1, 0);
    check_y_update(M65_INC, MW_A8, 0, 0, 1);
    puts("test_indexed_updates: OK");
    return 0;
}
