// Pass-level unit tests for typed MIR peepholes, CFG layout, DCE, and tail calls

#include <assert.h>
#include <stdio.h>
#include "../../src/ir/ir_backend.h"

static uint32_t count_op(const MirFunc *mf, MirOp op)
{
    uint32_t total = 0;
    uint32_t bi;

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == op) {
                ++total;
            }
        }
    }

    return total;
}

static void check_stream_cursor(int live_index, int live_pointer, int backwards, int test_flags)
{
    IrFunc *f = ir_func_create("stream_cursor", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("stream_cursor", 1);
    MirBlock *pre = mir_func_add_block(mf, "pre");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *exit = mir_func_add_block(mf, "exit");

    mf->ir_func = f;
    mir_emit(mf, pre, M65_STA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, pre, M65_BRA, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, body, M65_LDA, AM_IND_DP, MW_A8, mop_dp(8))->is_volatile = 1;
    mir_emit(mf, body, M65_BEQ, AM_REL, MW_ANY, mop_label(exit->id));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A8, mop_sym("_byte", 0, 0, 0));
    if (backwards) {
        mir_emit(mf, body, M65_LDX, AM_DP, MW_ANY, mop_dp(8));

        if (test_flags) {
            mir_emit(mf, body, M65_BNE, AM_REL, MW_ANY, mop_label(exit->id));
        }

        mir_emit(mf, body, M65_LDA, AM_IMM, MW_A8, mop_imm(3));
        mir_emit(mf, body, M65_STA, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
    }

    mir_emit(mf, body, backwards ? M65_DEC : M65_INC, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, body, M65_BRA, AM_REL, MW_ANY, mop_label(body->id));

    if (live_index) {
        mir_emit(mf, exit, M65_STX, AM_ABS, MW_ANY, mop_sym("_saved_x", 0, 0, 0));
    }

    if (live_pointer) {
        mir_emit(mf, exit, M65_LDA, AM_DP, MW_A16, mop_dp(8));
        mir_emit(mf, exit, M65_STA, AM_ABS, MW_A16, mop_sym("_end", 0, 0, 0));
    }

    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, backwards ? M65_DEX : M65_INX) == (unsigned)!(live_index || live_pointer || test_flags));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_index_step(MirOp transfer, int down, int keep, int narrow)
{
    IrFunc *f = ir_func_create("index_step", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("index_step", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    int x = transfer == M65_TAX;
    MirOp step = x ? (down ? M65_DEX : M65_INX) : (down ? M65_DEY : M65_INY);
    MirWidthReq width = narrow ? MW_A8 : MW_A16;

    mf->ir_func = f;
    mir_emit(mf, b, transfer, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, step, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, x ? M65_TXA : M65_TYA, AM_IMP, width, mop_none());
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));

    if (keep) {
        mir_emit(mf, b, M65_STA, x ? AM_ABS_X : AM_ABS_Y, MW_A16, mop_sym("_index", 0, 0, 0));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, step) == (unsigned)narrow);
    assert(count_op(mf, down ? M65_DEC : M65_INC) == (unsigned)!narrow);
    assert(count_op(mf, transfer) == (unsigned)(keep || narrow));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_step_relocation(int down, int live_flags)
{
    MirFunc *mf = mir_func_create("step_relocation", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirInst *add;
    MirOp step = down ? M65_DEC : M65_INC;
    int offset = down ? INT16_MIN : INT16_MAX;

    mir_emit(mf, b, step, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, b, M65_CLC, AM_IMP, MW_ANY, mop_none());
    add = mir_emit(mf, b, M65_ADC, AM_IMM, MW_A16, mop_imm_sym("_array", offset, SYM_MOD_LOWORD));
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_value", 0, 0, 0));

    if (live_flags) {
        mir_emit(mf, b, live_flags == 1 ? M65_BCS : M65_BVS, AM_REL, MW_ANY, mop_label(exit->id));
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_flags", 0, 0, 0));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, step) == (unsigned)(live_flags != 0));
    assert(add->src.offset == (live_flags ? offset : (int16_t)(offset + (down ? -1 : 1))));
    mir_func_destroy(mf);
}

static void check_low_literal(int observe_flags)
{
    MirFunc *mf = mir_func_create("low_literal", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");

    mir_emit(mf, block, M65_LDA, AM_IMM, MW_A16, mop_imm(0x12ff));
    mir_emit(mf, block, M65_STA, AM_ABS, MW_A16, mop_sym("_word", 0, 0, 0));
    mir_emit(mf, block, M65_LDA, AM_IMM, MW_A8, mop_imm(0xff));
    mir_emit(mf, block, M65_STA, AM_ABS, MW_A8, mop_sym("_byte", 0, 0, 0));

    if (observe_flags) {
        // Immediate BIT sets Z and leaves the byte load's sign flag visible
        mir_emit(mf, block, M65_BIT, AM_IMM, MW_A8, mop_imm(1));
        mir_emit(mf, block, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, block, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, block, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_LDA) == (observe_flags ? 2u : 1u));
    mir_func_destroy(mf);
}

static void check_immediate_chain(MirOp first, MirWidthReq first_width, int32_t first_imm,
                                  MirOp second, MirWidthReq second_width, int32_t second_imm,
                                  int separated, int32_t expected_imm)
{
    MirFunc *mf = mir_func_create("immediate_chain", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *tail;
    MirInst *scan;
    uint32_t alu_count = 0;
    uint32_t expected_count = expected_imm < 0 ? 2u : 1u;

    mir_emit(mf, b, M65_LDA, AM_ABS, first_width, mop_sym("_value", 0, 0, 0));
    mir_emit(mf, b, first == M65_ADC ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, first, AM_IMM, first_width, mop_imm(first_imm));

    if (separated) {
        mir_emit(mf, b, M65_EOR, AM_IMM, first_width, mop_imm(3));
    }

    mir_emit(mf, b, second == M65_ADC ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());
    tail = mir_emit(mf, b, second, AM_IMM, second_width, mop_imm(second_imm));
    mir_emit(mf, b, M65_STA, AM_ABS, second_width, mop_sym("_answer", 0, 0, 0));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (scan = b->first; scan; scan = scan->next) {
        if (scan->op == M65_ADC || scan->op == M65_SBC) {
            ++alu_count;
        }
    }

    assert(alu_count == expected_count);

    if (expected_imm >= 0) {
        assert(tail->op == second);
        assert(tail->src.imm == expected_imm);
    }

    mir_func_destroy(mf);
}

static void check_saved_index_transfer(MirOp save, MirOp load, MirOp expected, int overwrite)
{
    MirFunc *mf = mir_func_create("saved_index", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *last;

    mir_emit(mf, b, save, AM_DP, save == M65_STA ? MW_A16 : MW_ANY, mop_dp(8));
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(10));

    if (overwrite) {
        MirOp change = save == M65_STA ? M65_LDA : save == M65_STX ? M65_LDX : M65_LDY;

        mir_emit(mf, b, change, AM_IMM, change == M65_LDA ? MW_A16 : MW_ANY, mop_imm(4));
    }

    last = mir_emit(mf, b, load, AM_DP, MW_ANY, mop_dp(8));
    mir_emit(mf, b, load == M65_LDX ? M65_STX : M65_STY, AM_ABS, MW_ANY, mop_sym("_index", 0, 0, 0));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    // A replaced after the save still lets the save itself move the word into X
    if (overwrite && save == M65_STA && load == M65_LDX) {
        assert(count_op(mf, M65_LDX) == 0u && b->first->op == M65_TAX);
    } else {
        assert(last->op == (overwrite ? load : expected));
    }

    mir_func_destroy(mf);
}

static void check_load_across_carry(int from_x, int keep_index, int observable)
{
    IrFunc *f = ir_func_create("index_carry", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("index_carry", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOp load = from_x ? M65_LDX : M65_LDY;
    MirOp carry = from_x ? M65_CLC : M65_SEC;
    MirInst *word = mir_emit(mf, b, load, from_x ? AM_ABS_Y : AM_ABS_X, MW_ANY,
                             mop_sym("_points", 0, 0, 0));

    mf->ir_func = f;
    word->is_volatile = (uint8_t)(observable != 0);
    mir_emit(mf, b, carry, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, from_x ? M65_TXA : M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, from_x ? M65_ADC : M65_SBC, AM_ABS, MW_A16, mop_sym("_bound", 0, 0, 0));

    if (keep_index) {
        mir_emit(mf, b, from_x ? M65_STX : M65_STY, AM_ABS, MW_ANY, mop_sym("_saved", 0, 0, 0));
    }

    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_answer", 0, 0, 0));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(word->op == (keep_index || observable ? load : M65_LDA));
    assert(count_op(mf, carry) == 1u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_neighboring_index(int use_x, unsigned first, unsigned last, MirOp expected)
{
    MirFunc *mf = mir_func_create("index_constants", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOp load = use_x ? M65_LDX : M65_LDY;
    MirOp store = use_x ? M65_STX : M65_STY;
    MirInst *second;

    mir_emit(mf, b, load, AM_IMM, MW_ANY, mop_imm(first));
    mir_emit(mf, b, M65_LDA, use_x ? AM_ABS_X : AM_ABS_Y, MW_A16,
             mop_sym("_table", 0, 0, 0))->is_volatile = 1;
    second = mir_emit(mf, b, load, AM_IMM, MW_ANY, mop_imm(last));
    mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, store, AM_ABS, MW_ANY, mop_sym("_last", 0, 0, 0));
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(second->op == expected && (second->defs & MR_NZ) == MR_NZ);
    mir_func_destroy(mf);
}

static void check_borrow_result(int keep_a, int keep_flags, int different)
{
    MirFunc *mf = mir_func_create("borrow_result", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *small = mir_func_add_block(mf, "small");
    MirInst *compare = mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(4));

    mir_emit(mf, entry, M65_BCC, AM_REL, MW_ANY, mop_label(small->id));
    mir_emit(mf, entry, M65_SBC, AM_IMM, MW_A16, mop_imm(different ? 5 : 4));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());

    if (keep_flags) {
        mir_emit(mf, small, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, small, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    if (!keep_a) {
        mir_emit(mf, small, M65_LDA, AM_IMM, MW_A16, mop_imm(7));
    }

    mir_emit(mf, small, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(compare->op == (keep_a || keep_flags || different ? M65_CMP : M65_SEC));
    mir_func_destroy(mf);
}

static void check_negated_word(int keep_a, int keep_flags, int change_high)
{
    IrFunc *f = ir_func_create("negated_word", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("negated_word", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirBlock *out = mir_func_add_block(mf, "out");
    MirInst *use[2];

    mf->ir_func = f;
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(8));

    if (keep_flags) {
        mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    if (keep_a) {
        mir_emit(mf, b, M65_STY, AM_ABS, MW_ANY, mop_sym("_before", 0, 0, 0));
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_original", 0, 0, 0));
    }

    if (change_high) {
        mir_emit(mf, b, M65_STA, AM_DP, MW_A8, mop_dp(9));
    }

    for (unsigned i = 0; i < 2u; ++i) {
        mir_emit(mf, b, M65_CPX, AM_IMM, MW_ANY, mop_imm(4 + i));
        mir_emit(mf, b, M65_BCS, AM_REL, MW_ANY, mop_label(out->id));
        mir_emit(mf, b, M65_LDA, AM_ABS_X, MW_A16, mop_sym("_points", 2*i, 0, 0));
        mir_emit(mf, b, M65_SEC, AM_IMP, MW_ANY, mop_none());
        use[i] = mir_emit(mf, b, M65_SBC, AM_DP, MW_A16, mop_dp(8));
        mir_emit(mf, b, M65_CMP, AM_ABS, MW_A16, mop_sym("_threshold", 0, 0, 0));
        mir_emit(mf, b, M65_BCC, AM_REL, MW_ANY, mop_label(out->id));
    }

    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_last", 0, 0, 0));
    mir_emit(mf, out, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (unsigned i = 0; i < 2u; ++i) {
        assert(use[i]->op == (keep_flags || change_high ? M65_SBC : M65_ADC));

        if (!keep_flags && !change_high) {
            assert((use[i]->src.dp_addr != 8) == keep_a);
        }
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_saved_alu_operand(MirWidthReq width, int index_store, unsigned volatiles)
{
    MirFunc *mf = mir_func_create("saved_alu_operand", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirInst *save = mir_emit(mf, block, M65_STA, AM_DP, width, mop_dp(8));
    MirInst *load;
    MirInst *alu;
    int overlap = index_store >= 0 && index_store < (width == MW_A8 ? 9 : 10) && index_store + 2 > 8;

    save->is_volatile = (volatiles & 1u) != 0;

    if (index_store >= 0) {
        mir_emit(mf, block, M65_STX, AM_DP, MW_ANY, mop_dp((uint8_t)index_store));
    }

    load = mir_emit(mf, block, M65_LDA, AM_ABS_Y, width, mop_sym("_input", 0, 0, 0));
    load->is_volatile = (volatiles & 2u) != 0;
    alu = mir_emit(mf, block, M65_EOR, AM_DP, width, mop_dp(8));
    alu->is_volatile = (volatiles & 4u) != 0;
    mir_emit(mf, block, M65_STA, AM_ABS, width, mop_sym("_output", 0, 0, 0));
    mir_emit(mf, block, M65_LDX, AM_DP, MW_ANY, mop_dp(8));
    mir_emit(mf, block, M65_STX, AM_ABS, MW_ANY, mop_sym("_word", 0, 0, 0));
    mir_emit(mf, block, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(alu->mode == (overlap || volatiles ? AM_DP : AM_ABS_Y));
    mir_func_destroy(mf);
}

static void check_indexed_byte_staging(MirOp transfer, MirMode source_mode, uint8_t saved,
                                     uint8_t later_read, int volatile_read, int expected)
{
    IrFunc *f = ir_func_create("indexed_byte", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("indexed_byte", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd source = source_mode == AM_IND_DP ? mop_dp(4) : mop_sym("_source", 0, 0, 0);
    MirMode target_mode = transfer == M65_TAX ? AM_ABS_X : AM_ABS_Y;
    int saw_index = 0;
    int reads = 0;

    mf->ir_func = f;
    mir_emit(mf, b, M65_LDA, AM_ABS, MW_A16, mop_sym("_slot", 0, 0, 0));
    mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, b, M65_LDA, source_mode, MW_A8, source)->is_volatile = (uint8_t)volatile_read;
    mir_emit(mf, b, M65_STA, AM_DP, MW_A8, mop_dp(saved));
    mir_emit(mf, b, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, b, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, b, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, b, transfer, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, M65_LDA, AM_DP, MW_A8, mop_dp(saved));
    mir_emit(mf, b, M65_STA, target_mode, MW_A8, mop_sym("_destination", 0, 0, 0));

    if (later_read) {
        mir_emit(mf, b, M65_LDA, AM_DP, MW_A8, mop_dp(later_read))->is_volatile = 1;
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = b->first; inst; inst = inst->next) {
        if (inst->op == transfer) {
            saw_index = 1;
        }

        if (inst->op == M65_LDA && inst->mode == source_mode && inst->width_req == MW_A8) {
            assert(saw_index == expected);
            ++reads;
        }
    }

    assert(saw_index && reads == 1);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_staged_byte(int return_word, uint8_t read_slot)
{
    MirFunc *mf = mir_func_create("staged_byte", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOpnd ptr = mop_sym("$0000", 0, 0, 0);

    mir_emit(mf, b, M65_LDA, AM_ABS_X, MW_A8, ptr);
    mir_emit(mf, b, M65_STA, AM_DP, MW_A8, mop_dp(8));
    mir_emit(mf, b, M65_LDA, AM_ABS_Y, MW_A8, ptr);
    mir_emit(mf, b, M65_STA, AM_ABS_X, MW_A8, ptr);
    mir_emit(mf, b, M65_LDA, AM_DP, MW_A8, mop_dp(8));
    mir_emit(mf, b, M65_STA, AM_ABS_Y, MW_A8, ptr);

    if (read_slot) {
        mir_emit(mf, b, M65_LDA, AM_DP, MW_A8, mop_dp(read_slot))->is_volatile = 1;
    }

    if (!return_word) {
        mir_emit(mf, b, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_XBA) == (return_word || read_slot == 8 ? 0u : 2u));
    mir_func_destroy(mf);
}

static void check_index_comparison(MirOp left, MirWidthReq width, int volatile_read, int keep_byte)
{
    IrFunc *f = ir_func_create("index_comparison", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("index_comparison", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *taken = mir_func_add_block(mf, "taken");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *cmp;

    mf->ir_func = f;
    mir_emit(mf, entry, M65_LDA, AM_ABS_X, width, mop_sym("_value", 0, 0, 0))->is_volatile =
        (uint8_t)volatile_read;
    mir_emit(mf, entry, M65_STA, AM_DP, width, mop_dp(8));
    mir_emit(mf, entry, left, AM_IMP, width, mop_none());
    cmp = mir_emit(mf, entry, M65_CMP, AM_DP, width, mop_dp(8));
    mir_emit(mf, entry, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));

    if (keep_byte) {
        mir_emit(mf, taken, M65_LDA, AM_DP, MW_A8, mop_dp(8))->is_volatile = 1;
    }

    mir_emit(mf, taken, M65_STA, AM_ABS, width, mop_sym("_result", 0, 0, 0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(cmp->mode == (volatile_read || keep_byte ? AM_DP : AM_ABS_X));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_saved_equality(MirOp branch, int observe_a, int volatile_read)
{
    IrFunc *f = ir_func_create("saved_equality", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("saved_equality", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *yes = mir_func_add_block(mf, "yes");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *cmp;

    mf->ir_func = f;
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A8, mop_dp(8));
    mir_emit(mf, entry, M65_LDA, AM_ABS_Y, MW_A8, mop_sym("_right", 0, 0, 0))->is_volatile =
        (uint8_t)volatile_read;
    cmp = mir_emit(mf, entry, M65_CMP, AM_DP, MW_A8, mop_dp(8));
    mir_emit(mf, entry, branch, AM_REL, MW_ANY, mop_label(done->id));

    if (observe_a) {
        mir_emit(mf, yes, M65_STA, AM_ABS, MW_A8, mop_sym("_a", 0, 0, 0));
    }

    mir_emit(mf, yes, M65_STX, AM_ABS, MW_ANY, mop_sym("_x", 0, 0, 0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(cmp->mode == (branch == M65_BEQ && !observe_a && !volatile_read ? AM_ABS_Y : AM_DP));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_indirect_end_cursor(int live_x, int live_pointer, int change_x)
{
    IrFunc *f = ir_func_create("end_cursor", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("end_cursor", 1);
    MirBlock *pre = mir_func_add_block(mf, "entry");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *exit = mir_func_add_block(mf, "exit");

    mf->ir_func = f;
    mir_emit(mf, pre, M65_STX, AM_DP, MW_ANY, mop_dp(2));

    if (change_x) {
        mir_emit(mf, pre, M65_LDX, AM_IMM, MW_ANY, mop_imm(7));
        mir_emit(mf, pre, M65_STX, AM_ABS, MW_ANY, mop_sym("_other", 0, 0, 0));
    }

    mir_emit(mf, pre, M65_BRA, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, body, M65_LDA, AM_IND_DP, MW_A8, mop_dp(2))->is_volatile = 1;
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A8, mop_sym("_out", 0, 0, 0));
    mir_emit(mf, body, M65_INC, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, body, M65_CMP, AM_ABS, MW_A16, mop_sym("_end", 0, 0, 0));
    mir_emit(mf, body, M65_BNE, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, body, M65_BRA, AM_REL, MW_ANY, mop_label(exit->id));

    if (live_x) {
        mir_emit(mf, exit, M65_STX, AM_ABS, MW_ANY, mop_sym("_old_x", 0, 0, 0));
    }

    if (live_pointer) {
        mir_emit(mf, exit, M65_LDA, AM_DP, MW_A16, mop_dp(2));
        mir_emit(mf, exit, M65_STA, AM_ABS, MW_A16, mop_sym("_pointer", 0, 0, 0));
    }

    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_CPX) == (unsigned)!(live_x || live_pointer));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void test_immediate_before_byte_store(int return_word)
{
    MirFunc *mf = mir_func_create("byte_store", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *value = mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0xABCD));

    mir_emit(mf, entry, M65_STA, AM_LONG, MW_A8, mop_sym("_port", 0, 0, 0))->is_volatile = 1;

    if (!return_word) {
        mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    }

    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(value->width_req == (return_word ? MW_A16 : MW_A8));
    assert(value->src.imm == (return_word ? 0xABCD : 0xCD));
    mir_func_destroy(mf);
}

static void test_inc_rmw_and_stz(void)
{
    MirFunc *mf = mir_func_create("inc_stz", 1);
    MirBlock *b0 = mir_func_add_block(mf, "entry");

    // clc; lda a:_g; adc #1; sta a:_g -> inc a:_g
    mir_emit(mf, b0, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b0, M65_LDA, AM_ABS, MW_A16, mop_sym("_g", 0, 0, 0));
    mir_emit(mf, b0, M65_ADC, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, b0, M65_STA, AM_ABS, MW_A16, mop_sym("_g", 0, 0, 0));

    // lda #0; sta a:_z -> stz a:_z
    mir_emit(mf, b0, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, b0, M65_STA, AM_ABS, MW_A16, mop_sym("_z", 0, 0, 0));
    mir_emit(mf, b0, M65_LDA, AM_IMM, MW_A16, mop_imm(7));
    mir_emit(mf, b0, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_INC) == 1u);
    assert(count_op(mf, M65_ADC) == 0u);
    assert(count_op(mf, M65_CLC) == 0u);
    assert(count_op(mf, M65_STZ) == 1u);
    assert(count_op(mf, M65_STA) == 0u);
    mir_func_destroy(mf);
}

static void test_redundant_cmp_and_dce(void)
{
    MirFunc *mf = mir_func_create("cmp_dce", 2);
    MirBlock *b0 = mir_func_add_block(mf, "entry");
    MirBlock *b_tramp = mir_func_add_block(mf, "tramp");
    MirBlock *b_ret = mir_func_add_block(mf, "ret");

    // Dead store to DP scratch + redundant reload + redundant cmp #0
    mir_emit(mf, b0, M65_LDA, AM_ABS, MW_A16, mop_sym("_x", 0, 0, 0));
    mir_emit(mf, b0, M65_STA, AM_DP, MW_A16, mop_dp(0x0A));
    mir_emit(mf, b0, M65_LDA, AM_DP, MW_A16, mop_dp(0x0A));
    mir_emit(mf, b0, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, b0, M65_BEQ, AM_REL, MW_ANY, mop_label(b_tramp->id));
    mir_emit(mf, b0, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, b0, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_emit(mf, b_tramp, M65_BRA, AM_REL, MW_ANY, mop_label(b_ret->id));

    mir_emit(mf, b_ret, M65_LDA, AM_IMM, MW_A16, mop_imm(2));
    mir_emit(mf, b_ret, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_STA) == 0u);
    assert(count_op(mf, M65_CMP) == 0u);
    assert(mf->block_count == 2u);
    assert(mf->dp_used_mask == 0u);
    mir_func_destroy(mf);
}

static void check_logic_across_index_load(MirOp index, int indexed)
{
    MirFunc *mf = mir_func_create("logic_index", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirMode mode = indexed ? AM_ABS_X : AM_DP;
    MirOpnd slot = indexed ? mop_sym("_table", 0, 0, 0) : mop_dp(8);
    MirInst *combine;

    mir_emit(mf, block, M65_LDA, AM_ABS, MW_A16, mop_sym("_high", 0, 0, 0));
    mir_emit(mf, block, M65_STA, mode, MW_A16, slot);
    mir_emit(mf, block, index, AM_DP, MW_ANY, mop_dp(6));
    mir_emit(mf, block, M65_LDA, AM_DP, MW_A16, mop_dp(10));
    combine = mir_emit(mf, block, M65_ORA, mode, MW_A16, slot);
    mir_emit(mf, block, M65_STA, index == M65_LDX ? AM_ABS_X : AM_ABS_Y, MW_A16, mop_sym("_out", 0, 0, 0));
    mir_emit(mf, block, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    // Changing X between the store and the read can select a different table element
    if (indexed) {
        assert(combine->mode == AM_ABS_X);
    } else {
        assert(combine->mode == AM_DP && combine->src.dp_addr == 10);
        assert(count_op(mf, M65_LDA) == 1);
    }

    mir_func_destroy(mf);
}

static void check_packed_word(int keep_flags, int keep_slot, int volatile_read, int saved_high)
{
    IrFunc *f = ir_func_create("packed_word", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("packed_word", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *taken = mir_func_add_block(mf, "taken");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *combine;
    int expected = !(keep_flags || keep_slot || volatile_read || saved_high);

    mf->ir_func = f;
    mir_emit(mf, entry, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(saved_high ? 8 : 10))->is_volatile =
        (uint8_t)volatile_read;
    mir_emit(mf, entry, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(0xFF00));
    combine = mir_emit(mf, entry, M65_ORA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, entry, keep_flags ? M65_BEQ : M65_BCC, AM_REL, MW_ANY, mop_label(done->id));

    if (keep_slot) {
        mir_emit(mf, taken, M65_LDA, AM_DP, MW_A8, mop_dp(9))->is_volatile = 1;
    }

    mir_emit(mf, taken, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert((combine->op == M65_TXA && combine->width_req == MW_A8) == expected);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_saved_update(MirOp step, int count, int keep_slot, int indirect_slot)
{
    MirFunc *mf = mir_func_create("saved_update", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirOp undo = step == M65_INC ? M65_DEC : M65_INC;
    int i;

    mir_emit(mf, block, M65_LDA, AM_ABS, MW_A16, mop_sym("_value", 0, 0, 0));
    mir_emit(mf, block, M65_STA, AM_DP, MW_A16, mop_dp(6));

    for (i = 0; i < count; ++i) {
        mir_emit(mf, block, step, AM_ACC, MW_A16, mop_none());
    }

    if (indirect_slot) {
        mir_emit(mf, block, M65_STA, AM_IND_DP, MW_A16, mop_dp(6));
    } else {
        mir_emit(mf, block, M65_STA, AM_ABS_X, MW_A16, mop_imm(0));
    }

    mir_emit(mf, block, M65_LDA, AM_DP, MW_A16, mop_dp(6));

    if (keep_slot) {
        mir_emit(mf, block, M65_EOR, AM_DP, MW_A16, mop_dp(6));
    }

    mir_emit(mf, block, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, undo) == (keep_slot || indirect_slot ? 0u : (uint32_t)count));
    mir_func_destroy(mf);
}

static void test_masked_poll(MirWidthReq load_width, MirOp mask_op, int32_t mask,
                             int save_result, MirOp expected_branch)
{
    MirFunc *mf = mir_func_create("masked_poll", 4);
    MirBlock *poll = mir_func_add_block(mf, "poll");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *read = mir_emit(mf, poll, M65_LDA, AM_LONG, load_width, mop_imm(0x4212));
    MirInst *branch;

    read->is_volatile = 1;
    mir_emit(mf, poll, mask_op, AM_IMM, MW_A16, mop_imm(mask));
    branch = mir_emit(mf, poll, M65_BEQ, AM_REL, MW_ANY, mop_label(poll->id));

    if (save_result) {
        mir_emit(mf, done, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    }

    mir_emit(mf, done, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(poll->first == read && read->op == M65_LDA && read->is_volatile);
    assert(read->mode == AM_LONG && read->src.imm == 0x4212 && read->width_req == load_width);
    assert(count_op(mf, M65_LDA) == 2u);
    assert(branch->op == expected_branch && branch->src.label_block == poll->id);
    assert(count_op(mf, mask_op) == (expected_branch == M65_BEQ ? 1u : 0u));
    mir_func_destroy(mf);
}

static void test_masked_equality(int mask, int target, MirOp branch, int narrow, int keep_carry, MirOp step)
{
    IrFunc ir = {.ret_type = IR_VOID};
    MirFunc *mf = mir_func_create("masked_equality", 2);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirWidthReq width = narrow ? MW_A8 : MW_A16;

    mf->ir_func = &ir;

    if (narrow) {
        mir_emit(mf, entry, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20));
    }

    mir_emit(mf, entry, M65_LDA, AM_ABS, width, mop_sym("_input", 0, 0, 0));

    if (!narrow) {
        mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(mask));
    }

    mir_emit(mf, entry, M65_CMP, AM_IMM, width, mop_imm(target));

    if (narrow) {
        mir_emit(mf, entry, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20));
    }

    mir_emit(mf, entry, branch, AM_REL, MW_ANY, mop_label(done->id));

    if (keep_carry) {
        mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        mir_emit(mf, entry, M65_ADC, AM_ABS, MW_A16, mop_sym("_next", 0, 0, 0));
        mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0));
    } else {
        mir_emit(mf, entry, M65_STZ, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0));
    }

    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());

    if (narrow) {
        mir_peephole_post(mf, NULL);
    } else {
        mir_peephole_optimize(mf, NULL);
    }

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_CMP) == (step == M65_NOP ? 1u : 0u));
    assert(count_op(mf, M65_BIT) == (step == M65_NOP ? 0u : 1u));

    if (step != M65_NOP) {
        MirInst *adjust = entry->first->next;
        MirInst *test = adjust->next;

        assert(adjust->op == step && test->op == M65_BIT && test->src.imm == mask);
        assert(test->next->op == branch);
    }

    mir_func_destroy(mf);
}

static void test_sink_masked_word(int volatile_read)
{
    MirFunc *mf = mir_func_create("sink_masked_word", 1);
    MirBlock *body = mir_func_add_block(mf, "entry");
    MirInst *index;
    MirInst *value;

    index = mir_emit(mf, body, M65_LDA, AM_ABS_Y, MW_A16, mop_imm(6));
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(2));
    value = mir_emit(mf, body, M65_LDA, AM_ABS_Y, MW_A16, mop_imm(8));
    value->is_volatile = (uint8_t)volatile_read;
    mir_emit(mf, body, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(4));
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, body, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, body, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, body, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(4));
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_ADC, AM_LONG_X, MW_A16, mop_sym("_table", 0, 0, 0));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(body->first == index);
    assert(count_op(mf, M65_STA) == (volatile_read ? 3u : 1u));

    if (!volatile_read) {
        assert(value->prev->op == M65_TAX && value->next->op == M65_AND);
    }

    mir_func_destroy(mf);
}

static void test_mask_before_shift(MirOp shift, int keep_carry, int keep_data)
{
    MirFunc *mf = mir_func_create("mask_before_shift", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    int32_t mask = shift == M65_ASL ? 0x7fff : 0xfffe;

    if (keep_data) {
        mask &= shift == M65_ASL ? ~0x0100 : ~0x0400;
    }

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(mask));
    mir_emit(mf, entry, shift, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(0x2200));

    if (keep_carry) {
        mir_emit(mf, entry, M65_ADC, AM_IMM, MW_A16, mop_imm(1));
    }

    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_AND) == (keep_carry || keep_data ? 2u : 1u));
    mir_func_destroy(mf);
}

static void test_mask_before_add(MirOp op, int keep_carry, int keep_low_bits)
{
    MirFunc *mf = mir_func_create("mask_before_add", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    int32_t first = keep_low_bits ? 0x00f0 : 0x00ff;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(first));
    mir_emit(mf, entry, op == M65_ADC ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, op, AM_IMM, MW_A16, mop_imm(17));
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(0x003f));

    if (keep_carry) {
        mir_emit(mf, entry, M65_ROL, AM_ACC, MW_A16, mop_none());
    }

    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_AND) == (keep_carry || keep_low_bits ? 2u : 1u));
    mir_func_destroy(mf);
}

static void test_zero_extended_byte_shift(int keep_high, int partial_mask)
{
    MirFunc *mf = mir_func_create("zero_extended_byte_shift", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirWidthReq width = keep_high || partial_mask ? MW_A16 : MW_A8;
    MirInst *first;
    MirInst *last;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(partial_mask ? 0xf0 : 0xff));
    first = mir_emit(mf, entry, M65_LSR, AM_ACC, MW_A16, mop_none());
    last = mir_emit(mf, entry, M65_LSR, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_STA, AM_ABS, keep_high ? MW_A16 : MW_A8, mop_sym("_output", 0, 0, 0));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(first->width_req == width && last->width_req == width);
    assert(count_op(mf, M65_AND) == (uint32_t)(keep_high || partial_mask));
    mir_func_destroy(mf);
}

static void test_indirect_store_with_value_load(int volatile_load, int live_x)
{
    MirFunc *mf = mir_func_create("indirect_store_with_value_load", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *store;

    mir_emit(mf, entry, M65_LDX, AM_DP, MW_ANY, mop_dp(8));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(10))->is_volatile = (uint8_t)volatile_load;
    store = mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16, mop_sym("$0000", 0, 0, 0));

    if (live_x) {
        mir_emit(mf, entry, M65_STX, AM_ABS, MW_ANY, mop_sym("_saved", 0, 0, 0));
    }

    mir_emit(mf, entry, M65_LDX, AM_DP, MW_ANY, mop_dp(8));
    mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16, mop_sym("$0002", 0, 0, 0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(store->mode == (volatile_load || live_x ? AM_ABS_X : AM_IND_DP));
    assert(count_op(mf, M65_LDX) == (volatile_load || live_x ? 2u : 1u));
    mir_func_destroy(mf);
}

static void test_repeated_store_transfer(int keep_flags)
{
    MirFunc *mf = mir_func_create("repeated_store_transfer", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *taken = mir_func_add_block(mf, "taken");
    MirOpnd dest = mop_sym("_output", 0, 0, 0);

    mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16, dest);
    mir_emit(mf, entry, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16, dest);

    if (keep_flags) {
        mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(taken->id));
    }

    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, taken, M65_LDA, AM_IMM, MW_A16, mop_imm(2));
    mir_emit(mf, taken, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_TYA) == (keep_flags ? 2u : 1u));
    mir_func_destroy(mf);
}

static void test_countdown_flags(int keep_carry)
{
    MirFunc *mf = mir_func_create("countdown_flags", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *zero = mir_func_add_block(mf, "zero");
    MirBlock *nonzero = mir_func_add_block(mf, "nonzero");

    mir_emit(mf, entry, M65_DEY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_CPY, AM_IMM, MW_ANY, mop_imm(1));
    mir_emit(mf, entry, M65_BCS, AM_REL, MW_ANY, mop_label(nonzero->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(zero->id));
    mir_emit(mf, zero, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, zero, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, nonzero, keep_carry ? M65_ADC : M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, nonzero, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_CPY) == (uint32_t)keep_carry);
    mir_func_destroy(mf);
}

static void test_basic_asm_barrier(void)
{
    MirFunc *mf = mir_func_create("wait", 5);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirOpnd flag = mop_sym("_flag", 0, 0, 0);
    MirInst *wait;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, flag)->is_volatile = 1;
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(0x0a));
    wait = mir_emit(mf, entry, MP_RAW, AM_IMP, MW_ANY, mop_none());
    wait->text = "    wai";
    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, flag)->is_volatile = 1;
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(wait->prev == entry->first && wait->prev->op == M65_LDA);
    assert(wait->next->op == M65_LDA && wait->next->next == entry->last);
    assert(count_op(mf, M65_STA) == 0u);
    mir_func_destroy(mf);
}

// A loop whose step stores the counter and jumps back to a reload and test of it. The single back
// edge tests the stored A itself unless a second back edge or a different store gets in the way
static void check_latch_exit(int split_head, int second_latch, int other_slot)
{
    MirFunc *mf = mir_func_create("step_counter", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *head = mir_func_add_block(mf, "head");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *skip = mir_func_add_block(mf, "skip");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirBlock *latch;
    MirInst *last;
    int fires = !second_latch && !other_slot;

    mir_emit(mf, entry, M65_STZ, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, head, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, head, M65_CMP, AM_ABS, MW_A16, mop_sym("_limit", 0, 0, 0));
    mir_emit(mf, head, M65_BCS, AM_REL, MW_ANY, mop_label(exit->id));

    if (split_head) {
        mir_emit(mf, head, M65_STA, AM_ABS, MW_A16, mop_sym("_seen", 0, 0, 0))->is_volatile = 1;
    }

    // Like a despawn that continues, this edge arrives with A holding something else
    mir_emit(mf, body, M65_LDA, AM_ABS, MW_A16, mop_sym("_flag", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, body, M65_BNE, AM_REL, MW_ANY, mop_label(head->id));

    if (second_latch) {
        mir_emit(mf, body, M65_LDA, AM_ABS, MW_A16, mop_sym("_reset", 0, 0, 0))->is_volatile = 1;
        mir_emit(mf, body, M65_BEQ, AM_REL, MW_ANY, mop_label(skip->id));
        mir_emit(mf, body, M65_STZ, AM_DP, MW_A16, mop_dp(8));
        mir_emit(mf, body, M65_BRA, AM_REL, MW_ANY, mop_label(head->id));
    }

    mir_emit(mf, skip, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, skip, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, skip, M65_ADC, AM_ABS, MW_A16, mop_sym("_step", 0, 0, 0));
    mir_emit(mf, skip, M65_STA, AM_DP, MW_A16, mop_dp(other_slot ? 10 : 8));
    mir_emit(mf, skip, M65_BRA, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_A16, mop_none());

    for (uint32_t i = 1; i <= 3u; ++i) {
        mf->blocks[i]->loop_depth = 1;
    }

    mir_func_rebuild_cfg(mf);
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    latch = NULL;

    // The step block is the one that adds _step
    for (uint32_t i = 0; i < mf->block_count; ++i) {
        for (MirInst *inst = mf->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == M65_ADC) {
                latch = mf->blocks[i];
            }
        }
    }

    assert(latch);
    last = latch->last;
    assert(last->op == M65_BRA);

    // The copied test leaves the body as the only back edge target
    assert((last->prev->op == M65_BCS) == fires);

    if (fires) {
        assert(last->prev->prev->op == M65_CMP && last->src.label_block != head->id);
        MirInst *target = mf->blocks[last->src.label_block]->first;

        assert(!(target->op == M65_LDA && target->mode == AM_DP && target->src.imm == 8));
    } else {
        assert(last->src.label_block == head->id);
    }

    mir_func_destroy(mf);
}

// Address arithmetic can reuse the shifted index unless something between the shifts reads X
static void check_reused_shifted_index(int old_index_live, int shifted_a_live)
{
    MirFunc *mf = mir_func_create("shifted_index", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *save = mir_emit(mf, entry, M65_TAX, AM_IMP, MW_A16, mop_none());
    MirInst *scale;
    int folded = !old_index_live && !shifted_a_live;

    mir_emit(mf, entry, M65_ASL, AM_ACC, MW_A16, mop_none());
    scale = mir_emit(mf, entry, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_offset", 0, 0, 0));

    if (old_index_live) {
        mir_emit(mf, entry, M65_STX, AM_ABS, MW_ANY, mop_sym("_prior_index", 0, 0, 0));
    }

    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0x71));
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_bank", 0, 0, 0));
    mir_emit(mf, entry, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_TAX, AM_IMP, MW_A16, mop_none());

    if (shifted_a_live) {
        mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_scaled", 0, 0, 0));
    }

    mir_emit(mf, entry, M65_LDA, AM_LONG_X, MW_A16, mop_sym("_table", 0, 0, 0));
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_element", 0, 0, 0));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_func_rebuild_cfg(mf);
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_ASL) == (folded ? 2u : 4u));
    assert(count_op(mf, M65_TXA) == (folded ? 0u : 1u));
    assert((scale->next == save) == folded);
    mir_func_destroy(mf);
}

static void check_loop_immediate(MirWidthReq width, MirOp extra_op, int branch_to_loop)
{
    MirFunc *mf = mir_func_create("fill_bytes", 6);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *loop = mir_func_add_block(mf, "loop");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirOpnd table = mop_sym("_table", 0, 0, 0);
    MirInst *load;
    MirInst *inst;
    int in_entry = 0;

    if (branch_to_loop) {
        mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(loop->id));
        mir_emit(mf, entry, M65_STX, AM_ABS, MW_ANY, table)->is_volatile = 1;
    }

    load = mir_emit(mf, loop, M65_LDA, AM_IMM, width, mop_imm(0xf0));
    mir_emit(mf, loop, M65_STA, AM_ABS_X, width, table)->is_volatile = 1;

    if (extra_op == M65_BEQ) {
        mir_emit(mf, loop, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    } else if (extra_op == M65_LDA) {
        mir_emit(mf, loop, M65_LDA, AM_ABS, width, table)->is_volatile = 1;
    }

    mir_emit(mf, loop, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, loop, M65_CPX, AM_IMM, MW_ANY, mop_imm(4));
    mir_emit(mf, loop, M65_BNE, AM_REL, MW_ANY, mop_label(loop->id));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    mir_width_place(mf);
    assert(mir_func_verify(mf, stderr));

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst == load) {
            in_entry = 1;
        }
    }

    assert(in_entry == (extra_op == M65_NOP && !branch_to_loop));
    mir_func_destroy(mf);
}

static void check_deferred_y_loads(int keep_y)
{
    MirFunc *mf = mir_func_create("read_fields", 7);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *first;
    MirInst *second;
    static Parser parser;

    first = mir_emit(mf, block, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(0x02));
    first->aux = 2;
    mir_inst_compute_effects(first);
    second = mir_emit(mf, block, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(0x02));
    second->aux = 4;
    mir_inst_compute_effects(second);
    mir_emit(mf, block, M65_BMI, AM_REL, MW_ANY, mop_label(done->id));

    if (keep_y) {
        mir_emit(mf, done, M65_STY, AM_ABS, MW_ANY, mop_sym("_saved", 0, 0, 0));
    }

    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    parser.no_line_passes = 1;
    mir_peephole_optimize(mf, &parser);
    assert(mir_func_verify(mf, stderr));
    assert(first->prev->op == M65_LDY && second->prev->op == M65_LDY);

    if (keep_y) {
        assert(first->prev->prev->op == M65_STY && second->next->op == M65_LDY);
        assert(second->next->next->op == M65_ORA && second->next->next->src.imm == 0);
    } else {
        assert(block->first == first->prev);
        assert(first->next == second->prev);
        assert(second->next->op == M65_BMI);
    }

    mir_func_destroy(mf);
}

static void test_tailcall(void)
{
    MirFunc *mf = mir_func_create("tail", 3);
    MirBlock *b0 = mir_func_add_block(mf, "entry");

    mir_emit_call(mf, b0, "_callee", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    mir_emit(mf, b0, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_width_place(mf);
    mir_frame_lower(mf);
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, MP_TAILCALL) == 1u);
    assert(count_op(mf, MP_CALL) == 0u);
    assert(count_op(mf, M65_RTS) == 0u);
    mir_func_destroy(mf);
}

static void test_shared_near_tail_return(void)
{
    MirFunc *f = mir_func_create("shared_near_tail_return", 0);
    MirBlock *entry = mir_func_add_block(f, "entry");
    MirBlock *calls = mir_func_add_block(f, "calls");
    MirBlock *returns = mir_func_add_block(f, "returns");
    MirInst *call;
    MirInst *ret;

    mir_emit(f, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(returns->id));
    call = mir_emit_call(f, calls, "_callee", 0, MR_A | MR_X | MR_FLAGS);
    mir_emit(f, calls, M65_BRA, AM_REL, MW_ANY, mop_label(returns->id));
    ret = mir_emit(f, returns, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_fold_near_tail_calls(f, NULL);

    assert(call->op == MP_TAILCALL && calls->last == call);
    assert(entry->last->src.label_block == returns->id && returns->first == ret);
    assert(mir_func_verify(f, stderr));
    mir_func_destroy(f);
}

static void test_forward_tail_stack_words(uint8_t long_call, int reordered)
{
    IrFunc *ir = ir_func_create("forward_stack", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("forward_stack", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *call;
    int32_t offset = long_call ? 10 : 9;

    mf->ir_func = ir;
    mir_emit(mf, entry, M65_TAX, AM_IMP, MW_A16, mop_none());

    for (uint32_t i = 0; i < 4u; ++i) {
        mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_imm(offset - (reordered && i == 1u ? 2 : 0)));
        mir_emit(mf, entry, M65_PHA, AM_IMP, MW_A16, mop_none());
    }

    mir_emit(mf, entry, M65_TXA, AM_IMP, MW_A16, mop_none());
    call = mir_emit_call(mf, entry, "_callee", long_call, MR_A | MR_X | MR_FLAGS | MR_MEM);
    call->aux = 0x100u | MIR_CALL_FORWARD_WORDS | MR_A;
    mir_emit(mf, entry, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_IMM, MW_A16, mop_imm(8));
    mir_emit(mf, entry, M65_TCS, AM_IMP, MW_A16, mop_none())->stack_delta = 8;
    mir_emit(mf, entry, long_call ? M65_RTL : M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(call->op == (reordered ? MP_CALL : MP_TAILCALL));
    assert(count_op(mf, M65_PHA) == (reordered ? 4u : 0u));
    assert(count_op(mf, M65_TCS) == (reordered ? 1u : 0u));
    mir_func_destroy(mf);
    ir_func_destroy(ir);
}

static void test_framed_tailcall(uint32_t arg_regs, int cleanup_bytes, int address_taken)
{
    IrFunc *ir = ir_func_create("framed_tail", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("framed_tail", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirInst *call;
    MirInst *restore;
    uint32_t slot;

    mf->ir_func = ir;
    mf->frame_bytes = 6;
    mf->saves_y = 1;
    slot = mir_func_add_slot(mf, "local", 6, 2);
    mf->slots[slot].addr_taken = (uint8_t)address_taken;
    mir_emit(mf, entry, M65_PHY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_SEC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_SBC, AM_IMM, MW_A16, mop_imm(6));
    mir_emit(mf, entry, M65_TCS, AM_IMP, MW_A16, mop_none());

    // Write Y so the PHY/PLY save is really needed and is not dropped as unused
    mir_emit(mf, entry, M65_LDY, AM_IMM, MW_ANY, mop_imm(1));
    call = mir_emit_call(mf, entry, "_callee", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    call->aux = 0x100u | arg_regs;
    mir_emit(mf, entry, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_IMM, MW_A16, mop_imm(6));
    restore = mir_emit(mf, entry, M65_TCS, AM_IMP, MW_A16, mop_none());
    restore->stack_delta = (int16_t)cleanup_bytes;
    mir_emit(mf, entry, M65_PLY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    if ((arg_regs & MR_A) || cleanup_bytes || address_taken) {
        assert(call->op == MP_CALL && count_op(mf, M65_RTS) == 1u);
    } else {
        assert(call->op == MP_TAILCALL && entry->last == call);
        assert(call->prev->op == M65_PLY && call->prev->prev == restore);
    }

    assert(mir_func_verify(mf, stderr));
    mir_func_destroy(mf);
    ir_func_destroy(ir);
}

static void test_store_value_in_a(int branch_uses_y)
{
    MirFunc *mf = mir_func_create("store_value", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *skip = mir_func_add_block(mf, "skip");

    mf->saves_y = 1;
    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_word", 0, 0, 0));
    mir_emit(mf, entry, M65_TAY, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_STY, AM_ABS, MW_ANY, mop_sym("_saved", 0, 0, 0));
    mir_emit(mf, entry, M65_LDX, AM_ABS, MW_ANY, mop_sym("_counter", 0, 0, 0));
    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(skip->id));
    mir_emit(mf, entry, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20));
    mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A8, mop_none());
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A8, mop_sym("_byte", 0, 0, 0));
    mir_emit(mf, entry, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    if (branch_uses_y) {
        mir_emit(mf, skip, M65_STY, AM_ABS, MW_ANY, mop_sym("_branch_word", 0, 0, 0));
    }

    mir_emit(mf, skip, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_TAY) == (uint32_t)branch_uses_y);
    assert(count_op(mf, M65_TYA) == (uint32_t)branch_uses_y);
    mir_func_destroy(mf);
}

static void test_keep_spilled_byte_in_a(int skip_reads_slot)
{
    MirFunc *mf = mir_func_create("spilled_byte", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *skip = mir_func_add_block(mf, "skip");
    MirOpnd scratch = mop_dp(6);

    mf->saves_y = 1;
    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_word", 0, 0, 0));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, scratch);
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_saved", 0, 0, 0));
    mir_emit(mf, entry, M65_LDX, AM_ABS, MW_ANY, mop_sym("_counter", 0, 0, 0));
    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(skip->id));
    mir_emit(mf, entry, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A8, scratch);
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A8, mop_sym("_byte", 0, 0, 0));
    mir_emit(mf, entry, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    if (skip_reads_slot) {
        mir_emit(mf, skip, M65_LDA, AM_DP, MW_A16, scratch);
        mir_emit(mf, skip, M65_STA, AM_ABS, MW_A16, mop_sym("_branch_word", 0, 0, 0));
    }

    mir_emit(mf, skip, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_LDA) == (skip_reads_slot ? 3u : 1u));
    mir_func_destroy(mf);
}

static void test_guarded_scratch_store(int both_arms_read, int carried_in_x, int clobber_x)
{
    MirFunc *mf = mir_func_create("guarded_store", 6);
    MirBlock *guard = mir_func_add_block(mf, "guard");
    MirBlock *skip = mir_func_add_block(mf, "skip");
    MirBlock *use = mir_func_add_block(mf, "use");
    MirOpnd scratch = mop_dp(0x0a);
    MirInst *store;

    mir_emit(mf, guard, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
    store = mir_emit(mf, guard, M65_STA, AM_DP, MW_A16, scratch);
    if (carried_in_x) {
        mir_emit(mf, guard, M65_TAX, AM_IMP, MW_A16, mop_none());
        mir_emit(mf, guard, M65_LDA, AM_ABS_X, MW_A16, mop_sym("_table", 0, 0, 0));

        if (clobber_x) {
            mir_emit(mf, guard, M65_INX, AM_IMP, MW_ANY, mop_none());
        }

        mir_emit(mf, guard, M65_CMP, AM_ABS_X, MW_A16, mop_sym("_limits", 0, 0, 0));
    } else {
        mir_emit(mf, guard, M65_CMP, AM_IMM, MW_A16, mop_imm(100));
    }

    mir_emit(mf, guard, M65_BEQ, AM_REL, MW_ANY, mop_label(skip->id));
    mir_emit(mf, guard, M65_BCC, AM_REL, MW_ANY, mop_label(skip->id));
    mir_emit(mf, guard, M65_BRA, AM_REL, MW_ANY, mop_label(use->id));

    mir_emit(mf, skip, M65_LDA, AM_IMM, MW_A16, mop_imm(0));

    if (both_arms_read) {
        mir_emit(mf, skip, M65_ORA, AM_DP, MW_A16, scratch);
    }

    mir_emit(mf, skip, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, use, M65_LDA, AM_ABS, MW_A16, mop_sym("_other", 0, 0, 0));
    mir_emit(mf, use, M65_EOR, AM_DP, MW_A16, scratch);
    mir_emit(mf, use, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_STA) + count_op(mf, M65_STX) == 1u);

    if (both_arms_read || clobber_x) {
        assert(store->prev == guard->first);
    } else {
        assert(use->first == store);
        assert(store->op == (carried_in_x ? M65_STX : M65_STA));
    }

    mir_func_destroy(mf);
}

static void check_index_word_reload(MirOp store, int is_volatile)
{
    MirFunc *mf = mir_func_create("index_word_reload", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirOpnd scratch = mop_dp(2);

    mir_emit(mf, entry, store, AM_DP, MW_ANY, scratch)->is_volatile = (uint8_t)is_volatile;
    mir_emit(mf, entry, M65_SEC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, scratch)->is_volatile = (uint8_t)is_volatile;
    mir_emit(mf, entry, M65_SBC, AM_IMM, MW_A16, mop_imm(7));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, store == M65_STX ? M65_TXA : M65_TYA) == (uint32_t)!is_volatile);
    assert(count_op(mf, store) == (uint32_t)is_volatile);
    assert(count_op(mf, M65_SEC) == 1);
    mir_func_destroy(mf);
}

static void test_guarded_stack_add(int keep_slot)
{
    MirFunc *mf = mir_func_create("guarded_stack_add", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *skip = mir_func_add_block(mf, "skip");
    MirOpnd slot = mop_dp(8);
    MirInst *add;

    mir_emit(mf, entry, M65_LDA, AM_LONG_X, MW_A16, mop_sym("_offsets", 0, 0, 0));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, slot);
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(skip->id));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_imm(3));
    add = mir_emit(mf, entry, M65_ADC, AM_DP, MW_A16, slot);
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());

    if (keep_slot) {
        mir_emit(mf, skip, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0));
        mir_emit(mf, skip, M65_SEC, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, skip, M65_SBC, AM_DP, MW_A16, slot);
        mir_emit(mf, skip, M65_STA, AM_ABS, MW_A16, mop_sym("_other", 0, 0, 0));
    }

    mir_emit(mf, skip, M65_LDA, AM_IMM, MW_A16, mop_imm(4));
    mir_emit(mf, skip, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(add->op == M65_ADC && add->mode == AM_STACK && add->src.imm == 3);
    assert(count_op(mf, M65_STA) == (keep_slot ? 2u : 0u));
    mir_func_destroy(mf);
}

static void test_add_selected_immediates(int keep_high_byte)
{
    MirFunc *mf = mir_func_create("selected_add", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *other = mir_func_add_block(mf, "other");
    MirBlock *join = mir_func_add_block(mf, "join");
    MirOpnd slot = mop_dp(8);
    MirInst *positive;
    MirInst *negative;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_velocity", 0, 0, 0));
    mir_emit(mf, entry, M65_BMI, AM_REL, MW_ANY, mop_label(other->id));
    positive = mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(16));
    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, slot);
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(join->id));

    negative = mir_emit(mf, other, M65_LDA, AM_IMM, MW_A16, mop_imm(0xfff0));
    mir_emit(mf, other, M65_STA, AM_DP, MW_A16, slot);
    mir_emit(mf, join, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, join, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, join, M65_ADC, AM_DP, MW_A16, slot);

    if (keep_high_byte) {
        mir_emit(mf, join, M65_STA, AM_ABS, MW_A16, mop_sym("_sum", 0, 0, 0));
        mir_emit(mf, join, M65_SEP, AM_IMM, MW_ANY, mop_imm(0x20));
        mir_emit(mf, join, M65_STZ, AM_DP, MW_A8, slot);
        mir_emit(mf, join, M65_LDA, AM_DP, MW_A8, mop_dp(9));
        mir_emit(mf, join, M65_REP, AM_IMM, MW_ANY, mop_imm(0x20));
    }

    mir_emit(mf, join, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));

    if (keep_high_byte) {
        assert(positive->op == M65_LDA && negative->op == M65_LDA);
        assert(count_op(mf, M65_ADC) == 1u && count_op(mf, M65_STA) == 3u);
    } else {
        assert(positive->op == M65_ADC && positive->src.imm == 16);
        assert(negative->op == M65_ADC && negative->src.imm == 0xfff0);
        assert(count_op(mf, M65_ADC) == 2u && count_op(mf, M65_STA) == 0u);
    }

    mir_func_destroy(mf);
}

static void test_reuse_bounded_add_carry(uint16_t mask, int decimal)
{
    MirFunc *mf = mir_func_create("bounded_carry", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    int bounded = mask == 0x03ffu && !decimal;

    if (decimal) {
        mir_emit(mf, entry, M65_SED, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(mask));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_IMM, MW_A16, mop_imm(0xf000));
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_first", 0, 0, 0));
    mir_emit(mf, entry, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, entry, M65_ADC, AM_IMM, MW_A16, mop_imm(0x0400));
    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_second", 0, 0, 0));

    if (decimal) {
        mir_emit(mf, entry, M65_CLD, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_ADC) == 2u);
    assert(count_op(mf, M65_CLC) == (bounded ? 1u : 2u));
    mir_func_destroy(mf);
}

static void test_hoist_scan_base(int overwrites_bank)
{
    MirFunc *mf = mir_func_create("scan_base", 1);
    MirBlock *pre = mir_func_add_block(mf, "pre");
    MirBlock *head = mir_func_add_block(mf, "head");
    MirBlock *tail = mir_func_add_block(mf, "tail");
    MirInst *low;
    MirInst *read;

    head->loop_depth = 1;
    tail->loop_depth = 1;
    mir_emit(mf, pre, M65_STA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, head, M65_INY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, head, M65_TYA, AM_IMP, MW_A16, mop_none());

    if (overwrites_bank) {
        mir_emit(mf, head, M65_STA, AM_DP, MW_A16, mop_dp(4));
    }

    low = mir_emit(mf, tail, M65_LDA, AM_IMM, MW_A16, mop_imm(0x9000));
    mir_emit(mf, tail, M65_STA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, tail, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007e));
    mir_emit(mf, tail, M65_STA, AM_DP, MW_A16, mop_dp(4));
    read = mir_emit(mf, tail, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(2));
    mir_emit(mf, tail, M65_BNE, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, tail, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(tail->first == (overwrites_bank ? low : read));
    assert(pre->first->next == (overwrites_bank ? NULL : low));
    mir_func_destroy(mf);
}

static void check_successive_sums(MirOp observe, int changed_index)
{
    MirFunc *mf = mir_func_create("successive_sums", 0);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirInst *next_sum;

    mir_emit(mf, body, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_ADC, AM_IMM, MW_A16, mop_imm(0x7800));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_first", 0, 0, 0));

    if (changed_index) {
        mir_emit(mf, body, M65_INX, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_TXA, AM_IMP, MW_A16, mop_none());
    next_sum = mir_emit(mf, body, M65_ADC, AM_IMM, MW_A16, mop_imm(0x1000));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_second", 0, 0, 0));

    if (observe != M65_NOP) {
        mir_emit(mf, body, observe, AM_REL, MW_ANY, mop_label(exit->id));
    }

    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_status", 0, 0, 0));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(next_sum->src.imm == (changed_index || observe != M65_NOP ? 0x1000 : 0x9800));
    mir_func_destroy(mf);
}

static void check_status_refresh(MirOp op, MirWidthReq width, uint32_t keep, MirOp expected)
{
    MirFunc *mf = mir_func_create("status_refresh", 0);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *zero = mir_func_add_block(mf, "zero");
    MirInst *test;

    mir_emit_call(mf, body, "_get_status", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    test = mir_emit(mf, body, op, AM_IMM, width, mop_imm(0));
    mir_emit(mf, body, M65_BEQ, AM_REL, MW_ANY, mop_label(zero->id));

    if (keep & MR_C) {
        mir_emit(mf, body, M65_BCS, AM_REL, MW_ANY, mop_label(zero->id));
    }

    mir_emit(mf, body, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());

    if (keep & MR_X) {
        mir_emit(mf, zero, M65_STX, AM_ABS, MW_ANY, mop_sym("_upper", 0, 0, 0));
    }

    mir_emit(mf, zero, M65_LDX, AM_IMM, MW_ANY, mop_imm(1));
    mir_emit(mf, zero, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(test->op == expected);
    mir_func_destroy(mf);
}

static void check_reloaded_sign(void)
{
    MirFunc *mf = mir_func_create("reloaded_sign", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *negative = mir_func_add_block(mf, "negative");
    MirBlock *positive = mir_func_add_block(mf, "positive");

    mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, entry, M65_BMI, AM_REL, MW_ANY, mop_label(negative->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(positive->id));
    mir_emit(mf, negative, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, negative, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, positive, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, positive, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_STA) == 0);
    assert(entry->first->op == M65_ORA && entry->first->src.imm == 0);
    mir_func_destroy(mf);
}

static void test_available_index_word(MirOp write, MirMode mode, MirOpnd target, int observe)
{
    MirFunc *mf = mir_func_create("available_index_word", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");

    mir_emit(mf, entry, M65_STX, AM_DP, MW_ANY, mop_dp(4));
    mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(0x1234));
    mir_emit(mf, entry, write, mode, MW_A16, target)->is_volatile = 1;
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(4));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(entry->last->prev->op == (observe ? M65_LDA : M65_TXA));
    mir_func_destroy(mf);
}

static void test_index_immediate_store(int keep_a, int keep_flags)
{
    IrFunc *f = ir_func_create("index_immediate_store", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("index_immediate_store", 1);
    MirBlock *body = mir_func_add_block(mf, "entry");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirOpnd address = mop_imm_sym("_pool", 16, SYM_MOD_LOWORD);
    MirInst *store;

    mf->ir_func = f;
    mir_emit(mf, body, M65_LDX, AM_IMM, MW_ANY, address);
    mir_emit(mf, body, M65_LDA, AM_IMM, MW_A16, mop_imm(10));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_first", 0, 0, 0));
    mir_emit(mf, body, M65_LDA, AM_IMM, MW_A16, address);
    store = mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_end", 0, 0, 0));

    if (keep_flags) {
        mir_emit(mf, body, M65_BEQ, AM_REL, MW_ANY, mop_label(exit->id));
    }

    if (keep_a) {
        mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    }

    mir_emit(mf, body, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(store->op == (keep_a || keep_flags ? M65_STA : M65_STX));
    assert(count_op(mf, M65_LDA) == (keep_a || keep_flags ? 2u : 1u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_small_frame_address(unsigned offset, MirOp flag_branch)
{
    MirFunc *mf = mir_func_create("frame_address", 1);
    MirBlock *body = mir_func_add_block(mf, "entry");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirInst *add;

    mir_func_add_slot(mf, "local", 8, 2);
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(6));
    mir_emit(mf, body, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    add = mir_emit(mf, body, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)offset));
    add->is_frame_access = 1;
    mir_emit(mf, body, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(6));

    if (flag_branch != M65_NOP) {
        mir_emit(mf, body, flag_branch, AM_REL, MW_ANY, mop_label(exit->id));
    }

    mir_emit(mf, body, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (flag_branch == M65_NOP && offset <= 4u) {
        assert(count_op(mf, M65_TSX) == 1u && count_op(mf, M65_INX) == offset);
        assert(count_op(mf, M65_STA) == 0u && count_op(mf, M65_LDA) == 0u);
    } else {
        assert(count_op(mf, M65_LDA) == 1u);

        if (flag_branch == M65_BCS || offset > 4u) {
            assert(count_op(mf, M65_ADC) == 1u);
        }
    }

    mir_func_destroy(mf);
}

static void test_index_store_compare(MirOp transfer, MirMode mode, MirWidthReq width,
                                     int is_volatile, int return_value, int converted)
{
    MirFunc *mf = mir_func_create("index_store_compare", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *low = mir_func_add_block(mf, "low");
    MirBlock *high = mir_func_add_block(mf, "high");
    MirInst *store;
    MirInst *compare;

    mir_emit(mf, entry, transfer, AM_IMP, MW_A16, mop_none());
    store = mir_emit(mf, entry, M65_STA, mode, width, mop_sym("_out", 0, 0, 0));
    store->is_volatile = (uint8_t)is_volatile;
    compare = mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(4));
    mir_emit(mf, entry, M65_BCS, AM_REL, MW_ANY, mop_label(high->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(low->id));
    mir_emit(mf, low, M65_LDA, AM_IMM, MW_A16, mop_imm(3));
    mir_emit(mf, low, M65_RTS, AM_IMP, MW_ANY, mop_none());

    if (!return_value) {
        mir_emit(mf, high, M65_LDA, AM_IMM, MW_A16, mop_imm(7));
    }

    mir_emit(mf, high, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (converted) {
        assert(count_op(mf, transfer) == 0u);
        assert(store->op == (transfer == M65_TXA ? M65_STX : M65_STY));
        assert(compare->op == (transfer == M65_TXA ? M65_CPX : M65_CPY));
    } else {
        assert(store->op == M65_STA && compare->op == M65_CMP);
    }

    mir_func_destroy(mf);
}

static void check_shared_edge_copies(int different_slot, int volatile_load, int prefix)
{
    MirFunc *mf = mir_func_create("shared_edge_copies", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *left = mir_func_add_block(mf, "left");
    MirBlock *right = mir_func_add_block(mf, "right");
    MirBlock *join = mir_func_add_block(mf, "join");
    uint32_t reads = 0;
    uint32_t bi;

    mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(7));
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(right->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(left->id));

    if (prefix) {
        mir_emit(mf, left, M65_STA, AM_ABS, MW_A16, mop_sym("_mark", 0, 0, 0))->is_volatile = 1;
    }

    mir_emit(mf, left, M65_LDA, AM_DP, MW_A16, mop_dp(32))->is_volatile = (uint8_t)volatile_load;
    mir_emit(mf, left, M65_STA, AM_DP, MW_A16, mop_dp(22));
    mir_emit(mf, left, M65_STZ, AM_DP, MW_A16, mop_dp(28));
    mir_emit(mf, left, M65_BRA, AM_REL, MW_ANY, mop_label(join->id));
    mir_emit(mf, right, M65_LDA, AM_DP, MW_A16, mop_dp(different_slot ? 30u : 32u));
    mir_emit(mf, right, M65_STA, AM_DP, MW_A16, mop_dp(22));
    mir_emit(mf, right, M65_STZ, AM_DP, MW_A16, mop_dp(28));
    mir_emit(mf, right, M65_BRA, AM_REL, MW_ANY, mop_label(join->id));
    mir_emit(mf, join, M65_LDA, AM_DP, MW_A16, mop_dp(22));
    mir_emit(mf, join, M65_ORA, AM_DP, MW_A16, mop_dp(28));
    mir_emit(mf, join, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_LDA && inst->mode == AM_DP && inst->src.kind == MOP_DP_SLOT &&
                (inst->src.dp_addr == 30u || inst->src.dp_addr == 32u)) {
                ++reads;
            }
        }
    }

    assert(reads == (different_slot || volatile_load ? 2u : 1u));
    mir_func_destroy(mf);
}


static void test_byte_mode_exchange(void)
{
    MirFunc *mf = mir_func_create("pack_bytes", 1);
    MirBlock *body = mir_func_add_block(mf, "entry");
    MirInst *inst;
    unsigned swaps = 0;

    mir_emit(mf, body, M65_LDA, AM_ABS, MW_A8, mop_sym("_lo", 0, 0, 0));
    mir_emit(mf, body, M65_XBA, AM_IMP, MW_A8, mop_none());
    mir_emit(mf, body, M65_LDA, AM_ABS, MW_A8, mop_sym("_hi", 0, 0, 0));
    mir_emit(mf, body, M65_XBA, AM_IMP, MW_A8, mop_none());
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = body->first; inst; inst = inst->next) {
        swaps += inst->op == M65_XBA;
    }

    assert(swaps == 2);
    mir_func_destroy(mf);
}

static void check_split_store(MirOp transfer, int change_index)
{
    IrFunc *f = ir_func_create("split_store", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("split_store", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *first;

    mf->ir_func = f;
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_other", 0, 0, 0));
    first = mir_emit(mf, b, transfer, AM_IMP, MW_A8, mop_none());
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A8, mop_sym("_lo", 0, 0, 0))->is_volatile = 1;

    if (change_index) {
        mir_emit(mf, b, transfer == M65_TXA ? M65_INX : M65_INY, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, b, transfer, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A8, mop_sym("_hi", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, transfer) == 1u + (unsigned)change_index);
    assert(first->width_req == (change_index ? MW_A8 : MW_A16));
    assert(count_op(mf, M65_STA) == 3u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_repeated_byte_mask(int first_mask, int exchange, int keep_flags)
{
    MirFunc *mf = mir_func_create("repeated_byte_mask", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");

    mir_emit(mf, b, M65_AND, AM_IMM, MW_A16, mop_imm(first_mask));
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_word", 0, 0, 0));

    if (exchange) {
        mir_emit(mf, b, M65_XBA, AM_IMP, MW_A8, mop_none());
        mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("_swapped", 0, 0, 0));
    }

    mir_emit(mf, b, M65_LDA, AM_ABS, MW_A8, mop_sym("_input", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, b, M65_AND, AM_IMM, MW_A16, mop_imm(255));

    if (keep_flags) {
        mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, M65_AND) == 1u + (unsigned)(first_mask > 255 || exchange || keep_flags));
    assert(count_op(mf, M65_LDA) == 1u);
    mir_func_destroy(mf);
}

static void check_byte_restore(MirOp save, int keep_index, int keep_flags, int word_store)
{
    IrFunc *f = ir_func_create("byte_restore", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("byte_restore", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirOp restore = save == M65_TAX ? M65_TXA : M65_TYA;
    MirOp store = save == M65_TAX ? M65_STX : M65_STY;

    mf->ir_func = f;
    mir_emit(mf, b, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, b, M65_AND, AM_IMM, MW_A16, mop_imm(255));
    mir_emit(mf, b, save, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, restore, AM_IMP, MW_A8, mop_none());

    if (keep_flags) {
        mir_emit(mf, b, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, b, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, b, M65_STA, AM_ABS, word_store ? MW_A16 : MW_A8, mop_sym("_output", 0, 0, 0));

    if (keep_index) {
        mir_emit(mf, b, store, AM_ABS, MW_ANY, mop_sym("_index", 0, 0, 0));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(count_op(mf, restore) == (unsigned)keep_flags);
    assert(count_op(mf, M65_AND) == (unsigned)(keep_index || keep_flags || word_store));
    assert(count_op(mf, M65_LDA) == 1u && b->first->width_req == MW_A16 && b->first->is_volatile);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_swapped_mask(int first, int last, int live_flags, int change_a, int byte_mask)
{
    MirFunc *mf = mir_func_create("swapped_mask", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    unsigned kept = 0;

    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_input", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, entry, M65_AND, AM_IMM, byte_mask ? MW_A8 : MW_A16, mop_imm(first));
    mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(13));
    mir_emit(mf, entry, M65_BCC, AM_REL, MW_ANY, mop_label(exit->id));

    if (change_a) {
        mir_emit(mf, entry, M65_ADC, AM_ABS, MW_A16, mop_sym("_delta", 0, 0, 0));
    }

    mir_emit(mf, entry, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(last));

    if (live_flags) {
        mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(exit->id));
    }

    mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_AND && inst->mode == AM_IMM && inst->src.imm == last) {
                ++kept;
            }
        }
    }

    assert(kept == (unsigned)(live_flags || change_a || byte_mask || (first & last)));
    mir_func_destroy(mf);
}


static void check_high_scratch_byte(uint8_t address, MirWidthReq width, int mask, int is_volatile, int fold)
{
    MirFunc *mf = mir_func_create("high_scratch_byte", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirInst *load = mir_emit(mf, block, M65_LDA, AM_DP, width, mop_dp(address));
    MirInst *result;

    load->is_volatile = (uint8_t)is_volatile;
    mir_emit(mf, block, M65_XBA, AM_IMP, MW_A16, mop_none());
    result = mir_emit(mf, block, M65_AND, AM_IMM, MW_A16, mop_imm(mask));
    mir_emit(mf, block, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(load->src.dp_addr == address + fold);
    assert((load->next == result) == fold);
    assert(result->src.imm == mask && result->width_req == MW_A16);
    assert((load->uses & mir_dp_access_mask(&load->src, width == MW_A16 ? 2u : 1u)) ==
           mir_dp_access_mask(&load->src, width == MW_A16 ? 2u : 1u));
    mir_func_destroy(mf);
}


static void test_index_byte_test_width(int swap, int high_live)
{
    MirFunc *mf = mir_func_create("index_byte_test", 1);
    MirBlock *block = mir_func_add_block(mf, "entry");
    MirInst *transfer, *mask;

    mir_emit(mf, block, M65_LDA, AM_IMM, MW_A8, mop_imm(0x57));
    mir_emit(mf, block, M65_STA, AM_ABS, MW_A8, mop_sym("_output", 0, 0, 0));
    transfer = mir_emit(mf, block, M65_TXA, AM_IMP, MW_A16, mop_none());

    if (swap) {
        mir_emit(mf, block, M65_XBA, AM_IMP, MW_ANY, mop_none());
    }

    mask = mir_emit(mf, block, M65_AND, AM_IMM, MW_A16, mop_imm(255));
    mir_emit(mf, block, M65_STA, AM_ABS, MW_A8, mop_sym("_output", 1, 0, 0));

    if (high_live) {
        mir_emit(mf, block, M65_XBA, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, block, M65_STA, AM_ABS, MW_A8, mop_sym("_output", 2, 0, 0));
    }

    mir_emit(mf, block, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, block, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_width_place(mf);
    mir_peephole_post(mf, NULL);

    assert(mir_func_verify(mf, stderr));
    assert(transfer->width_req == (swap || high_live ? MW_A16 : MW_A8));
    assert((!mask->prev && !mask->next) == (swap && !high_live));
    mir_func_destroy(mf);
}

static void test_delayed_quota_check(int reads_spill, int reads_flags)
{
    IrFunc *f = ir_func_create("quota", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("quota", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *head = mir_func_add_block(mf, "head");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirOpnd count = mop_dp(8);
    MirOpnd key = mop_dp(10);
    MirOpnd cutoff = mop_dp(12);
    MirInst *store;
    MirInst *quota;
    MirInst *reload;
    MirInst *compare;
    MirInst *skip;
    MirInst *back;

    mf->ir_func = f;
    head->loop_depth = 2;
    mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_key", 0, 0, 0));
    store = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, key);

    quota = mir_emit(mf, head, M65_LDA, AM_DP, MW_A16, count);
    mir_emit(mf, head, M65_CMP, AM_IMM, MW_A16, mop_imm(7));
    mir_emit(mf, head, M65_BCS, AM_REL, MW_ANY, mop_label(exit->id));
    reload = mir_emit(mf, head, M65_LDA, AM_DP, MW_A16, key);
    compare = mir_emit(mf, head, M65_CMP, AM_DP, MW_A16, cutoff);
    skip = mir_emit(mf, head, M65_BCS, AM_REL, MW_ANY, mop_label(exit->id));
    mir_emit(mf, head, M65_INC, AM_DP, MW_A16, count);
    mir_emit(mf, head, M65_INC, AM_DP, MW_A16, cutoff);
    back = mir_emit(mf, head, M65_BRA, AM_REL, MW_ANY, mop_label(head->id));

    if (reads_flags) {
        mir_emit(mf, exit, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    }

    if (reads_spill || reads_flags) {
        mir_emit(mf, exit, M65_LDA, AM_DP, MW_A16, reads_spill ? key : cutoff);
        mir_emit(mf, exit, M65_STA, AM_ABS, MW_A16, mop_sym("_out", 0, 0, 0));
    }

    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    if (reads_spill || reads_flags) {
        assert(entry->last == store && head->first == quota);
    } else {
        assert(entry->last != store && head->first == compare && compare->next == skip);
        assert(skip->next == store && store->next == quota && back->prev == reload);
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_saved_equality(M65_BEQ, 0, 0);
    check_saved_equality(M65_BEQ, 1, 0);
    check_saved_equality(M65_BEQ, 0, 1);
    check_saved_equality(M65_BCS, 0, 0);
    check_saved_equality(M65_BMI, 0, 0);
    check_borrow_result(0, 0, 0);
    check_borrow_result(1, 0, 0);
    check_borrow_result(0, 1, 0);
    check_borrow_result(0, 0, 1);
    check_negated_word(0, 0, 0);
    check_negated_word(1, 0, 0);
    check_negated_word(0, 1, 0);
    check_negated_word(0, 0, 1);
    check_load_across_carry(1, 0, 0);
    check_load_across_carry(0, 0, 0);
    check_load_across_carry(0, 1, 0);
    check_load_across_carry(1, 0, 1);
    check_neighboring_index(1, 65535, 0, M65_INX);
    check_neighboring_index(0, 0, 65535, M65_DEY);
    check_neighboring_index(1, 0, 2, M65_LDX);
    check_high_scratch_byte(2u, MW_A16, 255, 0, 1);
    check_high_scratch_byte(30u, MW_A16, 3, 0, 1);
    check_high_scratch_byte(32u, MW_A16, 255, 0, 0);
    check_high_scratch_byte(6u, MW_A16, 255, 1, 0);
    check_high_scratch_byte(6u, MW_A16, 257, 0, 0);
    check_high_scratch_byte(6u, MW_A8, 255, 0, 0);

    check_swapped_mask(0xFF, 0xFF00, 0, 0, 0);
    check_swapped_mask(0xFF00, 0xFF, 0, 0, 0);
    check_swapped_mask(0xFF, 0xFF00, 1, 0, 0);
    check_swapped_mask(0xFF, 0xFF00, 0, 1, 0);
    check_split_store(M65_TXA, 0);
    check_split_store(M65_TYA, 0);
    check_split_store(M65_TXA, 1);

    check_byte_restore(M65_TAX, 0, 0, 0);
    check_byte_restore(M65_TAY, 0, 0, 0);
    check_repeated_byte_mask(255, 0, 0);
    check_repeated_byte_mask(127, 0, 0);
    check_repeated_byte_mask(511, 0, 0);
    check_repeated_byte_mask(255, 1, 0);
    check_repeated_byte_mask(255, 0, 1);

    check_byte_restore(M65_TAX, 1, 0, 0);
    check_byte_restore(M65_TAX, 0, 1, 0);
    check_byte_restore(M65_TAY, 0, 0, 1);

    check_swapped_mask(0x3F, 0xFF00, 0, 0, 1);
    check_swapped_mask(0x1FF, 0xFF00, 0, 0, 0);

    test_byte_mode_exchange();
    test_index_byte_test_width(0, 0);
    test_index_byte_test_width(0, 1);
    test_index_byte_test_width(1, 0);
    test_index_byte_test_width(1, 1);
    check_shared_edge_copies(0, 0, 0);
    check_shared_edge_copies(0, 0, 1);
    check_shared_edge_copies(1, 0, 0);
    check_shared_edge_copies(0, 1, 0);


    test_index_store_compare(M65_TXA, AM_ABS, MW_A16, 0, 0, 1);
    test_index_store_compare(M65_TYA, AM_ABS, MW_A16, 0, 0, 1);
    test_index_store_compare(M65_TXA, AM_ABS, MW_A16, 0, 1, 0);
    test_index_store_compare(M65_TXA, AM_ABS, MW_A8, 0, 0, 0);
    test_index_store_compare(M65_TXA, AM_ABS, MW_A16, 1, 0, 0);
    test_index_store_compare(M65_TYA, AM_LONG, MW_A16, 0, 0, 0);

    check_stream_cursor(0, 0, 0, 0);
    check_stream_cursor(0, 0, 1, 0);
    check_stream_cursor(0, 0, 1, 1);
    check_stream_cursor(1, 0, 0, 0);
    check_stream_cursor(0, 1, 0, 0);
    check_step_relocation(0, 0);
    check_step_relocation(1, 0);
    check_step_relocation(0, 1);
    check_step_relocation(1, 2);
    check_index_step(M65_TAX, 0, 0, 0);
    check_index_step(M65_TAY, 1, 0, 0);
    check_index_step(M65_TAX, 1, 1, 0);
    check_index_step(M65_TAY, 0, 1, 0);
    check_index_step(M65_TAX, 0, 0, 1);
    check_low_literal(0);
    check_low_literal(1);
    check_immediate_chain(M65_SBC, MW_A16, 0x0800, M65_SBC, MW_A16, 0x0080, 0, 0x0880);
    check_immediate_chain(M65_ADC, MW_A16, 5, M65_ADC, MW_A16, 7, 0, 12);
    check_immediate_chain(M65_ADC, MW_A16, 0xFF00, M65_ADC, MW_A16, 0x0200, 0, 0x0100);
    check_immediate_chain(M65_SBC, MW_A8, 0x90, M65_SBC, MW_A8, 0x80, 0, 0x10);
    check_immediate_chain(M65_ADC, MW_A16, 5, M65_SBC, MW_A16, 12, 0, 7);
    check_immediate_chain(M65_SBC, MW_A16, 9, M65_ADC, MW_A16, 4, 0, 0xFFFB);
    check_immediate_chain(M65_ADC, MW_A8, 5, M65_ADC, MW_A16, 7, 0, -1);
    check_immediate_chain(M65_SBC, MW_A16, 5, M65_SBC, MW_A16, 7, 1, -1);
    check_saved_index_transfer(M65_STA, M65_LDX, M65_TAX, 0);
    check_saved_index_transfer(M65_STX, M65_LDY, M65_TXY, 0);
    check_saved_index_transfer(M65_STY, M65_LDX, M65_TYX, 0);
    check_saved_index_transfer(M65_STA, M65_LDX, M65_TAX, 1);
    check_saved_alu_operand(MW_A8, -1, 0u);
    check_saved_alu_operand(MW_A8, 7, 0u);
    check_saved_alu_operand(MW_A8, 9, 0u);
    check_saved_alu_operand(MW_A16, 9, 0u);
    check_saved_alu_operand(MW_A16, 10, 0u);
    check_saved_alu_operand(MW_A8, -1, 1u);
    check_saved_alu_operand(MW_A8, -1, 2u);
    check_saved_alu_operand(MW_A8, -1, 4u);
    check_indexed_byte_staging(M65_TAX, AM_IND_DP, 10, 0, 0, 1);
    check_indexed_byte_staging(M65_TAY, AM_ABS_X, 10, 11, 0, 1);
    check_indexed_byte_staging(M65_TAX, AM_ABS_X, 10, 0, 0, 0);
    check_indexed_byte_staging(M65_TAY, AM_ABS_Y, 10, 0, 0, 0);
    check_indexed_byte_staging(M65_TAX, AM_IND_DP, 10, 10, 0, 0);
    check_indexed_byte_staging(M65_TAX, AM_IND_DP, 9, 0, 0, 0);
    check_indexed_byte_staging(M65_TAX, AM_IND_DP, 10, 0, 1, 0);
    check_staged_byte(0, 0);
    check_index_comparison(M65_TYA, MW_A8, 0, 0);
    check_index_comparison(M65_TXA, MW_A16, 0, 0);
    check_index_comparison(M65_TYA, MW_A8, 1, 0);
    check_index_comparison(M65_TYA, MW_A8, 0, 1);
    check_staged_byte(1, 0);
    check_staged_byte(0, 8);
    check_staged_byte(0, 9);
    check_logic_across_index_load(M65_LDX, 0);
    check_logic_across_index_load(M65_LDY, 0);
    check_logic_across_index_load(M65_LDX, 1);
    check_packed_word(0, 0, 0, 0);
    check_packed_word(1, 0, 0, 0);
    check_packed_word(0, 1, 0, 0);
    check_packed_word(0, 0, 1, 0);
    check_packed_word(0, 0, 0, 1);
    check_indirect_end_cursor(0, 0, 0);
    check_indirect_end_cursor(1, 0, 0);
    check_indirect_end_cursor(0, 1, 0);
    check_indirect_end_cursor(0, 0, 1);
    check_small_frame_address(2, M65_NOP);
    check_small_frame_address(4, M65_NOP);
    check_small_frame_address(5, M65_NOP);
    check_small_frame_address(2, M65_BEQ);
    check_small_frame_address(2, M65_BCS);
    test_available_index_word(M65_STA, AM_ABS, mop_sym("_out", 0, 0, 0), 0);
    test_available_index_word(M65_STA, AM_IND_DP, mop_dp(8), 1);
    test_available_index_word(M65_STA, AM_DP, mop_dp(3), 1);
    test_index_immediate_store(0, 0);
    test_index_immediate_store(1, 0);
    test_index_immediate_store(0, 1);
    test_immediate_before_byte_store(0);
    test_immediate_before_byte_store(1);
    test_inc_rmw_and_stz();
    check_saved_update(M65_INC, 2, 0, 0);
    check_saved_update(M65_DEC, 1, 0, 0);
    check_saved_update(M65_INC, 1, 1, 0);
    check_saved_update(M65_DEC, 2, 0, 1);
    test_redundant_cmp_and_dce();
    test_masked_poll(MW_A8, M65_AND, 0x80, 0, M65_BPL);
    test_masked_poll(MW_A16, M65_BIT, 0x8000, 1, M65_BPL);
    test_masked_poll(MW_A16, M65_AND, 0x80, 0, M65_BEQ);
    test_masked_poll(MW_A8, M65_AND, 0x80, 1, M65_BEQ);
    test_masked_equality(0xff, 1, M65_BNE, 0, 0, M65_DEC);
    test_masked_equality(0xff, 0xff, M65_BEQ, 0, 0, M65_INC);
    test_masked_equality(0xff, 1, M65_BNE, 0, 1, M65_NOP);
    test_masked_equality(0x5f, 1, M65_BNE, 0, 0, M65_NOP);
    test_masked_equality(0xff, 1, M65_BEQ, 1, 0, M65_DEC);
    test_sink_masked_word(0);
    test_sink_masked_word(1);
    test_mask_before_shift(M65_ASL, 0, 0);
    test_mask_before_shift(M65_ASL, 1, 0);
    test_mask_before_shift(M65_LSR, 0, 0);
    test_mask_before_shift(M65_LSR, 0, 1);
    test_mask_before_add(M65_ADC, 0, 0);
    test_mask_before_add(M65_SBC, 0, 0);
    test_mask_before_add(M65_ADC, 1, 0);
    test_mask_before_add(M65_SBC, 0, 1);
    test_zero_extended_byte_shift(0, 0);
    test_zero_extended_byte_shift(1, 0);
    test_zero_extended_byte_shift(0, 1);
    test_indirect_store_with_value_load(0, 0);
    test_indirect_store_with_value_load(1, 0);
    test_indirect_store_with_value_load(0, 1);
    test_repeated_store_transfer(0);
    test_repeated_store_transfer(1);
    test_tailcall();
    test_shared_near_tail_return();
    test_forward_tail_stack_words(0, 0);
    test_forward_tail_stack_words(1, 0);
    test_forward_tail_stack_words(0, 1);
    test_framed_tailcall(MR_X, 0, 0);
    test_framed_tailcall(MR_X | MR_A, 0, 0);
    test_framed_tailcall(MR_X, 6, 0);
    test_framed_tailcall(MR_X, 0, 1);
    test_store_value_in_a(0);
    test_store_value_in_a(1);
    test_keep_spilled_byte_in_a(0);
    test_keep_spilled_byte_in_a(1);
    check_index_word_reload(M65_STX, 0);
    check_index_word_reload(M65_STY, 0);
    check_index_word_reload(M65_STX, 1);
    check_reloaded_sign();
    test_guarded_stack_add(0);
    test_guarded_stack_add(1);
    test_add_selected_immediates(0);
    test_add_selected_immediates(1);
    test_reuse_bounded_add_carry(0x03ffu, 0);
    test_reuse_bounded_add_carry(0xffffu, 0);
    test_reuse_bounded_add_carry(0x03ffu, 1);
    test_hoist_scan_base(0);
    test_hoist_scan_base(1);
    test_delayed_quota_check(0, 0);
    test_delayed_quota_check(1, 0);
    test_delayed_quota_check(0, 1);
    check_successive_sums(M65_NOP, 0);
    check_successive_sums(M65_BCS, 0);
    check_successive_sums(M65_BVS, 0);
    check_successive_sums(M65_NOP, 1);
    check_status_refresh(M65_ORA, MW_A16, 0, M65_TAX);
    check_status_refresh(M65_ORA, MW_A16, MR_C, M65_TAX);
    check_status_refresh(M65_ORA, MW_A16, MR_X, M65_ORA);
    check_status_refresh(M65_ORA, MW_A8, 0, M65_ORA);
    check_status_refresh(M65_CMP, MW_A16, 0, M65_TAX);
    check_status_refresh(M65_CMP, MW_A16, MR_C, M65_CMP);
    test_guarded_scratch_store(0, 0, 0);
    test_guarded_scratch_store(0, 1, 0);
    test_guarded_scratch_store(0, 1, 1);
    test_guarded_scratch_store(1, 0, 0);
    test_countdown_flags(0);
    test_countdown_flags(1);
    test_basic_asm_barrier();
    check_loop_immediate(MW_A8, M65_NOP, 0);
    check_loop_immediate(MW_A16, M65_NOP, 0);
    check_loop_immediate(MW_A8, M65_BEQ, 0);
    check_loop_immediate(MW_A8, M65_LDA, 0);
    check_loop_immediate(MW_A8, M65_NOP, 1);
    check_deferred_y_loads(0);
    check_deferred_y_loads(1);
    check_latch_exit(0, 0, 0);
    check_latch_exit(1, 0, 0);
    check_latch_exit(0, 1, 0);
    check_latch_exit(0, 0, 1);
    check_reused_shifted_index(0, 0);
    check_reused_shifted_index(1, 0);
    check_reused_shifted_index(0, 1);
    puts("test_peephole: OK");
    return 0;
}
