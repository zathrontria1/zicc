#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_indirect_pair(MirMode mode, int offset, int keep_index, int volatile_pointer)
{
    IrFunc *f = ir_func_create("indirect_pair", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("indirect_pair", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd zero = mop_sym("$0000", 0, 0, 0);
    MirOpnd destination = mop_sym("$0000", offset, 0, 0);
    MirOp load_index = mode == AM_ABS_Y ? M65_LDY : M65_LDX;
    MirInst *load;
    MirInst *read;
    MirInst *store;
    int fold = !offset && !keep_index && !volatile_pointer && mode != AM_DP_X;

    mf->ir_func = f;
    load = mir_emit(mf, b, load_index, AM_DP, MW_ANY, mop_dp(8));
    load->is_volatile = (uint8_t)volatile_pointer;
    read = mir_emit(mf, b, M65_ORA, mode, MW_A16, zero);
    read->is_volatile = 1;
    store = mir_emit(mf, b, M65_STA, mode, MW_A16, destination);
    store->is_volatile = 1;

    if (keep_index) {
        MirOp save = load_index == M65_LDX ? M65_STX : M65_STY;

        mir_emit(mf, b, save, AM_ABS, MW_ANY, mop_sym("_index", 0, 0, 0));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert((read->mode == AM_IND_DP) == fold && (store->mode == AM_IND_DP) == fold);
    assert(read->next == store && read->is_volatile && store->is_volatile);

    if (fold) {
        assert(read->src.kind == MOP_DP_SLOT && read->src.dp_addr == 8);
        assert(store->src.kind == MOP_DP_SLOT && store->src.dp_addr == 8);
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void index_setup(MirFunc *mf, MirBlock *b, int scaled)
{
    if (scaled) {
        mir_emit(mf, b, M65_TYA, AM_IMP, MW_A16, mop_none());
        mir_emit(mf, b, M65_ASL, AM_ACC, MW_A16, mop_none());
        mir_emit(mf, b, M65_TAX, AM_IMP, MW_A16, mop_none());
    } else {
        mir_emit(mf, b, M65_TYX, AM_IMP, MW_ANY, mop_none());
    }
}

static void check_index_reuse(int scaled, MirOp change, uint32_t observe)
{
    IrFunc *f = ir_func_create("index_reuse", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("index_reuse", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd source = mop_sym("_source", 0, 0, 1);
    MirOpnd result = mop_sym("_result", 0, 0, 0);
    unsigned setups = 0;
    int keep = change != M65_NOP || observe != 0;

    mf->ir_func = f;
    index_setup(mf, b, scaled);
    mir_emit(mf, b, M65_LDA, AM_LONG_X, MW_A16, source)->is_volatile = 1;

    if (change != M65_NOP) {
        mir_emit(mf, b, change, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_STX, AM_ABS, MW_ANY, result)->is_volatile = 1;
    }

    index_setup(mf, b, scaled);

    if (observe & MR_A) {
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, result)->is_volatile = 1;
    }

    if (observe & MR_C) {
        mir_emit(mf, b, M65_ADC, AM_IMM, MW_A16, mop_imm(9));
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, result)->is_volatile = 1;
    }

    if (observe & MR_NZ) {
        mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, b, M65_LDA, AM_LONG_X, MW_A16, source)->is_volatile = 1;
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (MirInst *inst = b->first; inst; inst = inst->next) {
        setups += inst->op == (scaled ? M65_TAX : M65_TYX);
    }

    assert(setups == (unsigned)(1 + keep));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_indexed_group(MirOp change, uint32_t observe)
{
    IrFunc *f = ir_func_create("indexed_group", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("indexed_group", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *first;
    MirInst *last;
    MirMode expected = !observe && change == M65_NOP ? AM_ABS_Y : AM_ABS_X;

    mf->ir_func = f;
    mir_emit(mf, b, M65_TYX, AM_IMP, MW_ANY, mop_none());
    first = mir_emit(mf, b, M65_STA, AM_ABS_X, MW_A16, mop_sym("_target", 0, 0, 0));
    first->is_volatile = 1;

    if (observe & MR_NZ) {
        mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    if (change != M65_NOP) {
        mir_emit(mf, b, change, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_STY, AM_ABS, MW_ANY, mop_sym("_next", 0, 0, 0))->is_volatile = 1;
    }

    last = mir_emit(mf, b, M65_LDA, AM_ABS_X, MW_A8, mop_sym("_source", 2, 0, 0));
    last->is_volatile = 1;

    if (observe & MR_X) {
        mir_emit(mf, b, M65_STX, AM_ABS, MW_ANY, mop_sym("_index", 0, 0, 0))->is_volatile = 1;
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(first->mode == expected && last->mode == expected);
    assert(first->is_volatile && last->is_volatile && first->width_req == MW_A16 && last->width_req == MW_A8);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_indirect_pair(AM_ABS_X, 0, 0, 0);
    check_indirect_pair(AM_ABS_Y, 0, 0, 0);
    check_indirect_pair(AM_ABS_X, 2, 0, 0);
    check_indirect_pair(AM_ABS_Y, 0, 1, 0);
    check_indirect_pair(AM_ABS_X, 0, 0, 1);
    check_indirect_pair(AM_DP_X, 0, 0, 0);
    check_index_reuse(0, M65_NOP, 0);
    check_index_reuse(0, M65_INX, 0);
    check_index_reuse(0, M65_INY, 0);
    check_index_reuse(0, M65_NOP, MR_NZ);
    check_index_reuse(1, M65_NOP, 0);
    check_index_reuse(1, M65_INY, 0);
    check_index_reuse(1, M65_NOP, MR_A);
    check_index_reuse(1, M65_NOP, MR_C);
    check_index_reuse(1, M65_NOP, MR_NZ);
    check_indexed_group(M65_NOP, 0);
    check_indexed_group(M65_INY, 0);
    check_indexed_group(M65_INX, 0);
    check_indexed_group(M65_NOP, MR_NZ);
    check_indexed_group(M65_NOP, MR_X);
    puts("test_near_rows: OK");
    return 0;
}
