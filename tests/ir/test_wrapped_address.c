// Pass-level checks for modular near addresses and reuse of a previous word index

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef enum {
    UNCHANGED,
    LIVE_A,
    LIVE_NZ,
    LIVE_C,
    LIVE_V,
    LIVE_STATUS,
    SIDE_EXIT,
    CLOBBER_X,
    CLOBBER_Y,
    CLOBBER_DP,
    UNKNOWN_STORE,
    VOLATILE_SOURCE,
    BYTE_SOURCE,
    DIFFERENT_SYMBOL
} Change;

static unsigned count_opcode(const MirBlock *block, MirOp op)
{
    const MirInst *inst;
    unsigned count = 0;

    for (inst = block->first; inst; inst = inst->next) {
        count += inst->op == op;
    }

    return count;
}

static MirInst *emit_address(MirFunc *mf, MirBlock *block, const char *symbol,
                             int offset, int dp, MirWidthReq width)
{
    MirInst *source = dp ? mir_emit(mf, block, M65_LDA, AM_DP, width, mop_dp(0x10)) :
                           mir_emit(mf, block, M65_TYA, AM_IMP, width, mop_none());

    mir_emit(mf, block, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, block, M65_ADC, AM_IMM, MW_A16, mop_imm_sym(symbol, offset, SYM_MOD_LOWORD));
    mir_emit(mf, block, M65_TAX, AM_IMP, MW_A16, mop_none());
    return source;
}

static void read_index(MirFunc *mf, MirBlock *block)
{
    MirInst *read = mir_emit(mf, block, M65_LDA, AM_ABS_X, MW_A16, mop_imm(0));

    read->is_volatile = 1;
}

static void test_reuse(Change change, int dp, int first, int last, int steps)
{
    MirFunc *mf = mir_func_create("reuse_index", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirInst *observed;
    const char *symbol = change == DIFFERENT_SYMBOL ? "_other" : "_table";

    emit_address(mf, entry, "_table", first, dp, MW_A16);
    read_index(mf, entry);

    switch (change) {
    case SIDE_EXIT:
        mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(body->id));
        break;
    case CLOBBER_X:
    case CLOBBER_Y:
        observed = mir_emit(mf, entry, change == CLOBBER_X ? M65_LDX : M65_LDY,
                            AM_ABS, MW_ANY, mop_sym("_input", 0, 0, 0));
        observed->is_volatile = 1;
        break;
    case CLOBBER_DP:
        observed = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(0x0f));
        observed->is_volatile = 1;
        break;
    case UNKNOWN_STORE:
        mir_emit(mf, entry, M65_STA, AM_IND_DP, MW_A16, mop_dp(0x14));
        break;
    default:
        break;
    }

    observed = emit_address(mf, entry, symbol, last, dp, change == BYTE_SOURCE ? MW_A8 : MW_A16);
    observed->is_volatile = change == VOLATILE_SOURCE;

    if (change == LIVE_A) {
        mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    } else if (change == LIVE_STATUS) {
        mir_emit(mf, entry, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, entry, M65_PLP, AM_IMP, MW_ANY, mop_none());
    } else if (change == LIVE_NZ || change == LIVE_C || change == LIVE_V) {
        MirOp branch = change == LIVE_C ? M65_BCS : change == LIVE_V ? M65_BVS : M65_BMI;

        mir_emit(mf, entry, branch, AM_REL, MW_ANY, mop_label(entry->id));
    }

    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(body->id));
    read_index(mf, body);
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_opcode(entry, M65_ADC) == (steps ? 1u : 2u));
    assert(count_opcode(entry, M65_INX) == (unsigned)(steps > 0 ? steps : 0));
    assert(count_opcode(entry, M65_DEX) == (unsigned)(steps < 0 ? -steps : 0));
    mir_func_destroy(mf);
}

static void test_relocation_sum(int save_status, MirSymMod mod)
{
    MirFunc *mf = mir_func_create("sum", 0);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirInst *last;

    mir_emit(mf, block, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    mir_emit(mf, block, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, block, M65_ADC, AM_IMM, MW_A16, mop_imm_sym("_table", 32760, mod));
    mir_emit(mf, block, M65_CLC, AM_IMP, MW_ANY, mop_none());
    last = mir_emit(mf, block, M65_ADC, AM_IMM, MW_A16, mop_imm(8));

    if (save_status) {
        mir_emit(mf, block, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, block, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, block, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (!save_status && mod == SYM_MOD_LOWORD) {
        assert(count_opcode(block, M65_ADC) == 1u);
        assert(last->src.sym && last->src.offset == INT16_MIN);
    } else {
        assert(count_opcode(block, M65_ADC) == 2u);
    }

    mir_func_destroy(mf);
}

static void test_ptr_add(void)
{
    IrFunc *f = ir_func_create("wrapped_address", IR_PTR16, AS_NEAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId base = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "table", 0, -1)->result;
    IrValId inner = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, index, 32767, 2, 0)->result;
    IrInst *outer = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, inner, IR_VAL_NONE, 1, 1, 0);

    ir_build_ret(f, entry, outer->result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(outer->op_count == 2u && outer->ops[0] == base && outer->ops[1] == index);
    assert(outer->u.ptr_add.imm_offset == INT16_MIN && outer->u.ptr_add.scale == 2u);
    assert(!(outer->u.ptr_add.flags & IR_MEM_NOWRAP));
    ir_func_destroy(f);
}

static void add_y_offset(MirFunc *mf, MirBlock *block, int use_step)
{
    if (use_step) {
        mir_emit(mf, block, M65_TYX, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, block, M65_INX, AM_IMP, MW_ANY, mop_none());
    } else {
        mir_emit(mf, block, M65_TYA, AM_IMP, MW_A16, mop_none());
        mir_emit(mf, block, M65_CLC, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, block, M65_ADC, AM_IMM, MW_A16, mop_imm(32));
        mir_emit(mf, block, M65_TAX, AM_IMP, MW_A16, mop_none());
    }
}

static void test_edge_index(Change change, int use_step, int bypass)
{
    MirFunc *mf = mir_func_create("edge_index", 0);
    MirBlock *pre = mir_func_add_block(mf, "pre");
    MirBlock *store = mir_func_add_block(mf, "store");
    MirBlock *done = mir_func_add_block(mf, "done");
    unsigned computations = 0;
    unsigned reads = 0;
    uint32_t i;

    if (bypass) {
        // This edge reaches the store without ever computing X
        mir_emit(mf, pre, M65_BMI, AM_REL, MW_ANY, mop_label(store->id));
    }

    add_y_offset(mf, pre, use_step);
    read_index(mf, pre);
    mir_emit(mf, pre, M65_BNE, AM_REL, MW_ANY, mop_label(done->id));

    if (change == CLOBBER_X || change == CLOBBER_Y) {
        MirInst *read = mir_emit(mf, pre, change == CLOBBER_X ? M65_LDX : M65_LDY,
                                 AM_ABS, MW_ANY, mop_sym("_input", 0, 0, 0));

        read->is_volatile = 1;
    }

    mir_emit(mf, pre, M65_BRA, AM_REL, MW_ANY, mop_label(store->id));
    add_y_offset(mf, store, use_step);

    if (change == LIVE_A) {
        mir_emit(mf, store, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    } else if (change == LIVE_NZ || change == LIVE_C || change == LIVE_V) {
        MirOp branch = change == LIVE_C ? M65_BCS : change == LIVE_V ? M65_BVS : M65_BMI;

        mir_emit(mf, store, branch, AM_REL, MW_ANY, mop_label(done->id));
    }

    read_index(mf, store);
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (i = 0; i < mf->block_count; ++i) {
        MirInst *inst;

        computations += count_opcode(mf->blocks[i], use_step ? M65_INX : M65_ADC);

        for (inst = mf->blocks[i]->first; inst; inst = inst->next) {
            reads += inst->is_volatile && inst->op == M65_LDA && inst->mode == AM_ABS_X;
        }
    }

    assert(reads == 2u);
    assert(computations == (!bypass && change == UNCHANGED ? 1u : 2u));
    mir_func_destroy(mf);
}

int main(void)
{
    test_edge_index(UNCHANGED, 1, 0);
    test_edge_index(UNCHANGED, 0, 0);
    test_edge_index(UNCHANGED, 0, 1);
    test_edge_index(CLOBBER_X, 0, 0);
    test_edge_index(CLOBBER_Y, 1, 0);
    test_edge_index(LIVE_A, 0, 0);
    test_edge_index(LIVE_NZ, 1, 0);
    test_edge_index(LIVE_C, 0, 0);
    test_edge_index(LIVE_V, 0, 0);
    test_ptr_add();
    test_relocation_sum(0, SYM_MOD_LOWORD);
    test_relocation_sum(1, SYM_MOD_LOWORD);
    test_relocation_sum(0, SYM_MOD_HIWORD);
    test_reuse(SIDE_EXIT, 1, 32766, -32766, 4);
    test_reuse(SIDE_EXIT, 0, -32766, 32766, -4);
    test_reuse(SIDE_EXIT, 0, 0, 5, 0);
    test_reuse(UNCHANGED, 0, 32767, -32768, 1);
    test_reuse(UNCHANGED, 1, -32768, 32766, -2);
    test_reuse(LIVE_NZ, 0, 0, 2, 2);
    test_reuse(LIVE_NZ, 0, 0, 0, 0);
    test_reuse(LIVE_C, 0, 0, 1, 0);
    test_reuse(LIVE_V, 0, 0, 1, 0);
    test_reuse(LIVE_A, 0, 0, 1, 0);
    test_reuse(LIVE_STATUS, 0, 0, 1, 0);
    test_reuse(CLOBBER_X, 0, 0, 1, 0);
    test_reuse(CLOBBER_Y, 0, 0, 1, 0);
    test_reuse(CLOBBER_DP, 1, 0, 1, 0);
    test_reuse(UNKNOWN_STORE, 1, 0, 1, 0);
    test_reuse(VOLATILE_SOURCE, 1, 0, 1, 0);
    test_reuse(BYTE_SOURCE, 0, 0, 1, 0);
    test_reuse(DIFFERENT_SYMBOL, 0, 0, 1, 0);
    puts("Wrapped address folding tests passed");
    return 0;
}
