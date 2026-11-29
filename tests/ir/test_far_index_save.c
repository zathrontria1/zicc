// A far field load can borrow Y while preserving an existing X or Y value

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_far_loads(int live_x, int use_y_between)
{
    IrFunc *f = ir_func_create("indexed_fields", IR_I16, AS_NONE);
    MirFunc *mf = mir_func_create("indexed_fields", 1);
    MirBlock *body = mir_func_add_block(mf, "fields");
    static Parser p;
    unsigned saves = 0, restores = 0, loads = 0;

    mf->ir_func = f;
    p.no_line_passes = 1;

    for (unsigned off = 2; off <= 4; off += 2) {
        MirInst *load = mir_emit(mf, body, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(0x12));

        load->aux = off;
        load->is_volatile = 1;
        mir_inst_compute_effects(load);

        if (off == 2 && use_y_between) {
            mir_emit(mf, body, M65_STY, AM_ABS, MW_ANY, mop_sym("_between", 0, 0, 0));
        }
    }

    if (live_x) {
        mir_emit(mf, body, M65_STX, AM_ABS, MW_ANY, mop_sym("_keep_x", 0, 0, 0));
    }

    mir_emit(mf, body, M65_STY, AM_ABS, MW_ANY, mop_sym("_keep_y", 0, 0, 0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, &p);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = body->first; inst; inst = inst->next) {
        if (inst->op == M65_TYX || (inst->op == M65_STY && inst->mode == AM_DP)) {
            assert((inst->op == M65_STY) == live_x);
            ++saves;
        } else if (inst->op == M65_TXY || (inst->op == M65_LDY && inst->mode == AM_DP)) {
            assert((inst->op == M65_LDY) == live_x);
            ++restores;
        } else if (inst->mode == AM_IND_LONG_Y) {
            assert(inst->aux == 0 && inst->is_volatile);
            ++loads;
        }
    }

    assert(loads == 2u && saves == restores && saves == (live_x || use_y_between ? 2u : 1u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_far_loads(0, 0);
    check_far_loads(1, 0);
    check_far_loads(0, 1);
    puts("test_far_index_save: OK");
    return 0;
}
