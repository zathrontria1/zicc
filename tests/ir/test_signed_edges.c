// Test signed positive and nonpositive branches with a constant return on one arm

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_branch(IrCmpPred pred, int limit, int positive, int side_effect)
{
    IrFunc *f = ir_func_create("signed_edge", IR_U32, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *work = ir_func_add_block(f, "work");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId number = ir_build_param(f, entry, IR_I16, AS_NONE, 0)->result;
    IrValId limit_value = ir_build_const(f, entry, IR_I16, limit)->result;
    IrValId constant = ir_build_const(f, entry, IR_U32, 0x1234abcdu)->result;
    IrValId other = ir_build_param(f, entry, IR_U32, AS_NONE, 1)->result;
    IrValId condition = ir_build_cmp(f, entry, pred, number, limit_value)->result;
    IrValId result = ir_block_add_param(f, exit, IR_U32, AS_NONE);
    MirFunc *mf;
    const MirInst *test;
    const MirInst *edge;
    uint32_t false_id;

    ir_build_cond_br(f, entry, condition, work->id, NULL, 0, exit->id, &constant, 1);
    ir_build_br(f, work, exit->id, &other, 1);

    if (side_effect) {
        IrSlotId slot = ir_func_add_slot(f, "observed", 4, 2, IR_U32, AS_NONE);

        ir_build_slot_store(f, exit, slot, 0, result, IR_MEM_VOLATILE);
    }

    ir_build_ret(f, exit, result);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    test = mf->blocks[0]->last;
    assert(test && test->op == M65_BRA);
    false_id = test->src.label_block;
    test = test->prev;
    assert(test && test->op == (positive ? M65_BPL : M65_BMI) && test->src.label_block == work->id);
    test = test->prev;
    assert(test && test->op == M65_BEQ && test->src.label_block == (positive ? false_id : work->id));
    edge = mf->blocks[false_id]->last;

    if (side_effect) {
        assert(edge->op == M65_BRA && edge->src.label_block == exit->id);
    } else {
        assert(edge->op == M65_RTS && edge->prev->op == M65_LDA && edge->prev->src.imm == 0xabcd);
        assert(edge->prev->prev->op == M65_TAX && edge->prev->prev->prev->src.imm == 0x1234);
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_wide_branch(IrType type, IrCmpPred pred, uint64_t bound,
                              int bound_on_left, MirOp branch, int biased_top)
{
    IrFunc *f = ir_func_create("wide_edge", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId value = ir_build_param(f, entry, type, AS_NONE, 0)->result;
    IrValId limit = ir_build_const(f, entry, type, bound)->result;
    IrValId condition = ir_build_cmp(f, entry, pred, bound_on_left ? limit : value,
                                     bound_on_left ? value : limit)->result;
    MirFunc *mf;
    const MirInst *inst;

    ir_build_cond_br(f, entry, condition, yes->id, NULL, 0, no->id, NULL, 0);
    ir_build_ret(f, yes, ir_build_const(f, yes, IR_U16, 1)->result);
    ir_build_ret(f, no, ir_build_const(f, no, IR_U16, 0)->result);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    inst = mf->blocks[entry->id]->last;
    assert(inst && inst->op == M65_BRA);
    inst = inst->prev;
    assert(inst && inst->op == branch && inst->src.label_block == yes->id);
    inst = inst->prev;

    if (biased_top >= 0) {
        assert(inst && inst->op == M65_CMP && inst->src.imm == biased_top);
        inst = inst->prev;
        assert(inst && inst->op == M65_EOR && inst->src.imm == 0x8000);
        inst = inst->prev;
    }

    assert(inst && inst->op == M65_LDA);

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_branch(IR_CMP_SGT, 0, 1, 0);
    check_branch(IR_CMP_SLE, 0, 0, 0);
    check_branch(IR_CMP_SGE, 1, 1, 0);
    check_branch(IR_CMP_SLT, 1, 0, 0);
    check_branch(IR_CMP_SGT, 0, 1, 1);
    check_wide_branch(IR_I64, IR_CMP_SLT, UINT64_C(0xf000000000000000), 0, M65_BCC, 0x7000);
    check_wide_branch(IR_I64, IR_CMP_SGE, UINT64_C(0xefffffffffffffff), 1, M65_BCC, 0x7000);
    check_wide_branch(IR_U64, IR_CMP_ULT, UINT64_C(0x8000000000000000), 0, M65_BPL, -1);
    check_wide_branch(IR_U64, IR_CMP_UGT, INT64_MAX, 0, M65_BMI, -1);
    puts("test_signed_edges: OK");
    return 0;
}
