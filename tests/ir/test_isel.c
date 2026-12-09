// Far field loads use a saved pointer until every word has been read

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static void check_dropped_arguments(IrType type, int keep, unsigned words, MirOp expected)
{
    IrFunc *f = ir_func_create("argument_cleanup", keep ? type : IR_VOID, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrValId arg = ir_build_const(f, b, IR_U16, 19)->result;
    IrInst *call = ir_inst_create(f, IR_CALL, type, AS_NONE);
    MirFunc *mf;
    MirInst *inst;
    uint32_t seen = 0;
    int stack_bytes = 0;

    call->u.call.callee_name = "target";
    call->u.call.is_variadic = 1;

    for (unsigned i = 0; i < words; ++i) {
        ir_vallist_push(f, &call->u.call.args, arg);
    }

    ir_block_append(b, call);
    ir_build_ret(f, b, keep ? call->result : IR_VAL_NONE);
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    inst = mf->blocks[0]->first;

    while (inst && inst->op != MP_CALL) {
        inst = inst->next;
    }

    assert(inst);

    for (inst = inst->next; inst; inst = inst->next) {
        if (inst->op == expected) {
            ++seen;
        }

        stack_bytes += inst->stack_delta;
    }

    assert(seen == (expected == M65_PLA || expected == M65_PLX ? words : 1u));
    assert(stack_bytes == (int)(words * 2u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_far_offset(IrType type, int32_t offset, unsigned expected_start)
{
    IrFunc *f = ir_func_create("far_field", type, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "ptr", 4u, 2u, IR_PTR24, AS_FAR);
    IrValId base = ir_build_slot_load(f, entry, IR_PTR24, AS_FAR, slot, 0, IR_MEM_VOLATILE)->result;
    IrValId field = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, base, IR_VAL_NONE,
                                    offset, 1u, 0)->result;
    uint8_t bytes = (uint8_t)ir_type_bytes(type);
    IrValId value = ir_build_load(f, entry, type, AS_NONE, field, AS_FAR, IR_MEM_VOLATILE, bytes)->result;
    MirFunc *mf;
    uint32_t bi;
    unsigned words = 0;

    ir_build_ret(f, entry, value);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->mode == AM_IND_LONG || inst->mode == AM_IND_LONG_Y) {
                unsigned displacement = expected_start + words * 2u;

                assert(inst->op == M65_LDA && inst->is_volatile);
                assert(inst->mode == (displacement ? AM_IND_LONG_Y : AM_IND_LONG));
                assert(inst->aux == displacement);
                ++words;
            }
        }
    }

    assert(words == bytes / 2u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_far_cursor_step(int32_t stride, MirOp no_wrap)
{
    IrFunc *f = ir_func_create("cursor", IR_PTR24, AS_FAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *body = ir_func_add_block(f, "loop");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrSlotId slot = ir_func_add_slot(f, "incoming", 4u, 2u, IR_PTR24, AS_FAR);
    IrValId base = ir_build_slot_load(f, entry, IR_PTR24, AS_FAR, slot, 0, IR_MEM_VOLATILE)->result;
    IrValId cursor = ir_block_add_param(f, body, IR_PTR24, AS_FAR);
    IrValId next = ir_build_ptr_add(f, body, IR_PTR24, AS_FAR, cursor, IR_VAL_NONE,
                                   stride, 1u, 0)->result;
    IrValId more = ir_build_load(f, body, IR_I1, AS_NONE, cursor, AS_FAR, IR_MEM_VOLATILE, 1u)->result;
    MirFunc *mf;
    const MirInst *inst;
    int guarded = 0;
    unsigned masks = 0;

    body->loop_depth = 1u;
    ir_build_br(f, entry, body->id, &base, 1);
    ir_build_cond_br(f, body, more, body->id, &next, 1u, exit_bb->id, NULL, 0);
    ir_build_ret(f, exit_bb, next);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == M65_AND && inst->mode == AM_IMM && inst->src.imm == 255) {
            ++masks;
        }
    }

    for (inst = mf->blocks[1]->first; inst; inst = inst->next) {
        if (inst->op == no_wrap) {
            guarded = 1;
        }

        if (inst->op == M65_AND && inst->mode == AM_IMM && inst->src.imm == 255) {
            assert(guarded);
            ++masks;
        }
    }

    assert(masks == 2u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_far_index(IrType index_type, int disabled)
{
    IrFunc *f = ir_func_create("far_index", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId base = ir_build_param(f, entry, IR_PTR24, AS_FAR, 0)->result;
    IrValId index = ir_build_param(f, entry, index_type, AS_NONE, 1)->result;
    IrValId addr = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, base, index, 0, 1u, 0)->result;
    IrValId value = ir_build_load(f, entry, IR_U8, AS_NONE, addr, AS_FAR, IR_MEM_VOLATILE, 1u)->result;
    static Parser parser;
    MirFunc *mf;
    const MirInst *inst;
    unsigned reads = 0;

    ir_build_ret(f, entry, value);
    assert(ir_func_verify(f, stderr));
    parser.no_indexed_operands = disabled;
    mf = mir_isel(f, &parser, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->is_volatile && inst->op == M65_LDA) {
            int indexed = index_type == IR_U16 && !disabled;

            assert(inst->mode == (indexed ? AM_IND_LONG_Y : AM_IND_LONG));
            ++reads;
        }
    }

    assert(reads == 1u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_return_high_word(const IrCmpPred predicate)
{
    IrFunc *f = ir_func_create("return_high_word", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrInst *call = ir_inst_create(f, IR_CALL, IR_U32, AS_NONE);
    IrValId expected, result;
    MirFunc *mf;
    int high_compares = 0;

    call->u.call.callee_name = "long_result";
    ir_block_append(entry, call);
    f->values[call->result].def_block = entry->id;
    expected = ir_build_const(f, entry, IR_U32, 0x12345678)->result;
    result = ir_build_cmp(f, entry, predicate, call->result, expected)->result;
    ir_build_ret(f, entry, result);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_CPX && inst->mode == AM_IMM && inst->src.imm == 0x1234) {
                ++high_compares;
            }
        }
    }

    assert(high_compares == 1);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_signed_loaded_compare(IrCmpPred pred, MirOp expected_branch)
{
    IrFunc *f = ir_func_create("loaded_compare", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId limit = ir_build_param(f, entry, IR_I16, AS_NONE, 0)->result;
    IrValId address = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId value = ir_build_load(f, entry, IR_I16, AS_NONE, address, AS_NEAR,
                                 IR_MEM_VOLATILE, 2u)->result;
    IrValId result = ir_build_cmp(f, entry, pred, value, limit)->result;
    MirFunc *mf;
    unsigned borrow = 0;
    unsigned sign_branch = 0;

    ir_build_ret(f, entry, result);
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_CLC && inst->next && inst->next->op == M65_SBC) {
                ++borrow;
            }

            if (inst->op == expected_branch) {
                ++sign_branch;
            }
        }
    }

    assert(borrow == 1u && sign_branch == 1u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_shift_store_alias(uint16_t bias, int32_t offset, uint32_t intervening_flags,
                                    uint32_t source_flags, unsigned expected)
{
    IrFunc *f = ir_func_create("shift_store", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId ptr = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, index, 0, 4, 0)->result;
    IrValId value = ir_build_load(f, entry, IR_U32, AS_NONE, ptr, AS_NEAR, source_flags, 4)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId shifted = ir_build_binary(f, entry, IR_SHL, IR_U32, value, one)->result;
    IrValId other;
    IrValId zero = ir_build_const(f, entry, IR_U32, 0)->result;
    MirFunc *mf;
    const MirInst *inst;
    unsigned pairs = 0;
    unsigned indexed_loads = 0;

    if (bias) {
        IrValId stride = ir_build_const(f, entry, IR_U16, bias)->result;
        IrValId index2 = ir_build_binary(f, entry, IR_ADD, IR_U16, index, stride)->result;

        other = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, index2, offset, 4, 0)->result;
    } else {
        other = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, ptr, IR_VAL_NONE, offset, 1, 0)->result;
    }

    ir_build_store(f, entry, other, zero, AS_NEAR, intervening_flags, 4);
    ir_build_store(f, entry, ptr, shifted, AS_NEAR, 0, 4);
    ir_build_ret(f, entry, IR_VAL_NONE);
    ir_func_recompute_uses(f);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == M65_LDA && inst->mode == AM_ABS_X) {
            ++indexed_loads;
        }

        if (inst->op == M65_ASL && inst->mode == AM_ABS_X && inst->next &&
            inst->next->op == M65_ROL && inst->next->mode == AM_ABS_X) {
            ++pairs;
        }
    }

    assert(pairs == expected);
    assert(indexed_loads == (expected ? 0u : 2u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

enum PredicateGap {
    INDEPENDENT_ADDRESS,
    DEPENDENT_ADDRESS,
    VOLATILE_READ,
    SHARED_PREDICATE,
    FLOAT_PREDICATE
};

static void check_address_before_branch(enum PredicateGap gap)
{
    IrFunc *f = ir_func_create("predicate_gap", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrType type = gap == FLOAT_PREDICATE ? IR_F32 : IR_U16;
    unsigned bytes = ir_type_bytes(type);
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId one = ir_build_const(f, entry, type, 1u)->result;
    IrValId zero = ir_build_const(f, entry, type, 0u)->result;
    IrInst *load = ir_build_load(f, entry, type, AS_NONE, ptr, AS_NEAR, 0, (uint8_t)bytes);
    IrOp subtract = type == IR_F32 ? IR_FSUB : IR_SUB;
    IrInst *value = ir_build_binary(f, entry, subtract, type, load->result, one);
    IrInst *store = ir_build_store(f, entry, ptr, value->result, AS_NEAR, 0, (uint8_t)bytes);
    IrInst *predicate = ir_build_cmp(f, entry, IR_CMP_EQ, value->result, zero);
    IrInst *address;
    IrInst *branch;
    IrInst *read = NULL;
    MirFunc *mf;

    if (gap == DEPENDENT_ADDRESS) {
        index = value->result;
    }

    address = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, ptr, index, 0, 1u, 0);

    if (gap == VOLATILE_READ) {
        read = ir_build_load(f, entry, IR_U8, AS_NONE, address->result, AS_NEAR, IR_MEM_VOLATILE, 1u);
    }

    branch = ir_build_cond_br(f, entry, predicate->result, yes->id, NULL, 0, no->id, NULL, 0);

    if (gap == SHARED_PREDICATE) {
        ir_build_store(f, yes, address->result, predicate->result, AS_NEAR, 0, 1u);
    } else {
        ir_build_store(f, yes, address->result, zero, AS_NEAR, 0, (uint8_t)bytes);
    }

    ir_build_ret(f, yes, IR_VAL_NONE);
    ir_build_ret(f, no, IR_VAL_NONE);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(ir_func_verify(f, stderr));

    if (gap == INDEPENDENT_ADDRESS) {
        assert(address->next == load && store->next == predicate && predicate->next == branch);
    } else if (gap == DEPENDENT_ADDRESS) {
        assert(store->next == address && address->next == predicate && predicate->next == branch);
    } else {
        assert(store->next == predicate && predicate->next == address);

        if (read) {
            assert(address->next == read && read->next == branch);
        }
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}


static void check_near_pointer_operand(unsigned load_flags, int intervening_store, int extra_use)
{
    IrFunc *f = ir_func_create("pointer_operand", IR_PTR16, AS_NEAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId slot = ir_build_sym_addr(f, entry, IR_PTR16, AS_DP, NULL, NULL, "base", 0, -1)->result;
    IrValId saved = ir_build_load(f, entry, IR_PTR16, AS_NEAR, slot, AS_DP, load_flags, 2u)->result;
    IrValId sum;
    MirFunc *mf;
    const MirInst *inst;
    unsigned direct = 0;
    unsigned loads = 0;

    if (intervening_store) {
        IrValId other = ir_build_const(f, entry, IR_PTR16, 0x1234u)->result;

        ir_build_store(f, entry, slot, other, AS_DP, 0, 2u);
    }

    sum = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, saved, index, 0, 1u, 0)->result;

    if (extra_use) {
        ir_build_store(f, entry, slot, saved, AS_DP, IR_MEM_VOLATILE, 2u);
    }

    ir_build_ret(f, entry, sum);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->mode == AM_DP && inst->src.kind == MOP_SYM) {
            direct += inst->op == M65_ADC;
            loads += inst->op == M65_LDA;
        }
    }

    assert(direct == (!load_flags && !intervening_store && !extra_use ? 1u : 0u));
    assert(direct + loads == 1u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}


static void check_repeated_immediate_compare(int other_value_use, int return_boolean, int deeper_loop)
{
    IrFunc *f = ir_func_create("repeated_immediate", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *again = ir_func_add_block(f, "again");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0u)->result;
    IrValId raw = ir_build_load(f, entry, IR_U16, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 2u)->result;
    IrValId limit = ir_build_const(f, entry, IR_U16, 65u)->result;
    IrValId zero = ir_build_const(f, entry, IR_I1, 0u)->result;
    IrValId one = ir_build_const(f, entry, IR_I1, 1u)->result;
    IrValId cond = ir_build_cmp(f, entry, IR_CMP_UGE, raw, limit)->result;
    MirFunc *mf;
    unsigned comparisons = 0;
    unsigned reads = 0;

    if (other_value_use) {
        ir_build_store(f, entry, ptr, raw, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    ir_build_cond_br(f, entry, cond, yes->id, NULL, 0u, again->id, NULL, 0u);
    ir_build_store(f, again, ptr, limit, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_cond_br(f, again, cond, yes->id, NULL, 0u, no->id, NULL, 0u);
    ir_build_ret(f, yes, return_boolean ? cond : one);
    ir_build_ret(f, no, zero);
    again->loop_depth = deeper_loop ? 1u : 0u;
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_LDA && inst->is_volatile) {
                ++reads;
            }

            if (inst->op == M65_CMP && inst->mode == AM_IMM && inst->src.imm == 65) {
                ++comparisons;
            }
        }
    }

    assert(reads == 1u);
    assert(comparisons == (other_value_use && !return_boolean && !deeper_loop ? 2u : 1u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_repeated_truth_test(int compare, int capture_limit)
{
    IrFunc *f = ir_func_create("repeated_truth", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *again = ir_func_add_block(f, "again");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0u)->result;
    IrValId raw = ir_build_load(f, entry, IR_U16, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 2u)->result;
    IrValId limit = ir_build_param(f, entry, IR_U16, AS_NONE, 1u)->result;
    IrValId true_value = ir_build_const(f, entry, IR_U16, 35u)->result;
    IrValId false_value = ir_build_const(f, entry, IR_U16, 37u)->result;
    IrValId cond;
    MirFunc *mf;
    unsigned reads = 0;
    unsigned comparisons = 0;
    unsigned boolean_ones = 0;

    if (compare) {
        cond = ir_build_cmp(f, entry, IR_CMP_UGE, raw, limit)->result;
    } else {
        cond = ir_build_unary(f, entry, IR_BOOL, IR_I1, raw)->result;
    }

    ir_build_store(f, entry, ptr, raw, AS_NEAR, IR_MEM_VOLATILE, 2u);

    if (capture_limit) {
        ir_build_store(f, entry, ptr, limit, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    ir_build_cond_br(f, entry, cond, yes->id, NULL, 0u, again->id, NULL, 0u);
    ir_build_store(f, again, ptr, true_value, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_cond_br(f, again, cond, yes->id, NULL, 0u, no->id, NULL, 0u);
    ir_build_ret(f, yes, true_value);
    ir_build_ret(f, no, false_value);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        const MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == M65_LDA && inst->is_volatile) {
                ++reads;
            }

            if (inst->op == M65_CMP && inst->mode != AM_IMM) {
                ++comparisons;
            }

            if (inst->op == M65_LDA && inst->mode == AM_IMM && inst->src.imm == 1) {
                ++boolean_ones;
            }
        }
    }

    assert(reads == 1u);
    assert(comparisons == (compare ? (capture_limit ? 2u : 1u) : 0u));
    assert(boolean_ones == 0u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_high_word_step(IrOp op, unsigned amount, unsigned shift, int shared,
                                 int disabled, MirOp expected)
{
    IrFunc *f = ir_func_create("high_word_step", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId input = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId constant = ir_build_const(f, entry, IR_U16, amount)->result;
    IrValId count = ir_build_const(f, entry, IR_U16, shift)->result;
    IrValId sum = ir_build_binary(f, entry, op, IR_U16, input, constant)->result;
    IrValId result;
    static Parser parser;
    MirFunc *mf;
    const MirInst *inst;
    MirOp found = M65_NOP;

    if (shared) {
        IrValId ptr = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "out", 0, -1)->result;

        ir_build_store(f, entry, ptr, sum, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    result = ir_build_binary(f, entry, IR_LSHR, IR_U16, sum, count)->result;
    ir_build_ret(f, entry, result);
    parser.no_byte_shuffles = disabled;
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, &parser, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (inst = mf->blocks[0]->first; inst && inst->next; inst = inst->next) {
        if (inst->op == M65_XBA && (inst->next->op == M65_INC || inst->next->op == M65_DEC)) {
            found = inst->next->op;
            assert(inst->next->next && inst->next->next->op == M65_AND);
            assert(inst->next->next->src.kind == MOP_IMM && inst->next->next->src.imm == 255);
        }
    }

    assert(found == expected);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_existing_word_compare(IrType type, IrCmpPred pred, int extra_byte_use, int intervening_work)
{
    IrFunc *f = ir_func_create("word_compare", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId byte = ir_build_load(f, entry, type, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 1u)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0u)->result;
    IrValId word;
    IrValId limit;
    IrValId condition;
    MirFunc *mf;
    const MirInst *inst;
    unsigned wide = 0;
    unsigned narrow = 0;
    unsigned reads = 0;
    int32_t expected_immediate = type == IR_I8 ? 0xFFFE : 254;

    if (extra_byte_use) {
        ir_build_store(f, entry, ptr, byte, AS_NEAR, IR_MEM_VOLATILE, 1u);
    }

    word = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, byte)->result;

    if (intervening_work) {
        ir_build_store(f, entry, ptr, word, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    limit = ir_build_const(f, entry, type, 254u)->result;
    condition = ir_build_cmp(f, entry, pred, byte, limit)->result;
    ir_build_cond_br(f, entry, condition, yes->id, NULL, 0u, no->id, NULL, 0u);
    ir_build_ret(f, yes, word);
    ir_build_ret(f, no, zero);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->is_volatile && inst->op == M65_LDA && inst->width_req == MW_A8) {
                ++reads;
            }

            if (inst->op == M65_CMP && inst->mode == AM_IMM && inst->src.imm == expected_immediate) {
                wide += inst->width_req == MW_A16;
                narrow += inst->width_req == MW_A8;
            }
        }
    }

    assert(wide + narrow == 1u);
    assert(reads == 1u);
    assert(wide == (type == IR_I8 || (!extra_byte_use && !intervening_work) ? 1u : 0u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}


static void check_complement_shift_table(unsigned shared)
{
    IrFunc *f = ir_func_create("complement_table", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId input = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
    IrValId out = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1u)->result;
    IrValId three = ir_build_const(f, entry, IR_U16, 3u)->result;
    IrValId index = ir_build_binary(f, entry, IR_AND, IR_U16, input, three)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1u)->result;
    IrValId twice = ir_build_binary(f, entry, IR_SHL, IR_U16, index, one)->result;
    IrValId two = ir_build_const(f, entry, IR_U16, 2u)->result;
    IrValId shift = ir_build_binary(f, entry, IR_SHL, IR_U16, two, twice)->result;
    IrValId byte = ir_build_cast(f, entry, IR_TRUNC, IR_U8, AS_NONE, shift)->result;
    IrValId invert = ir_build_unary(f, entry, IR_NOT, IR_U8, byte)->result;
    MirFunc *mf;

    if (shared == 1u) {
        ir_build_store(f, entry, out, shift, AS_NEAR, IR_MEM_VOLATILE, 2u);
    } else if (shared == 2u) {
        ir_build_store(f, entry, out, byte, AS_NEAR, IR_MEM_VOLATILE, 1u);
    }

    ir_build_ret(f, entry, invert);
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(mf->rodata_count == 1u && mf->rodata_tables[0].len == 4u);

    for (unsigned i = 0; i < 4u; ++i) {
        uint8_t expected = (uint8_t)(2u << (2u * i));

        assert(mf->rodata_tables[0].bytes[i] == (shared ? expected : (uint8_t)~expected));
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_shared_scaled_address(unsigned flags, int wide_index, int escaped)
{
    IrFunc *f = ir_func_create("shared_scaled_address", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId input = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
    IrValId out = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1u)->result;
    IrValId base = ir_build_sym_addr(f, entry, IR_PTR16, AS_LORAM, NULL, NULL, "array", 0, -1)->result;
    IrValId mask = ir_build_const(f, entry, IR_U16, 255u)->result;
    IrValId index = wide_index ? input : ir_build_binary(f, entry, IR_AND, IR_U16, input, mask)->result;
    IrValId addr = ir_build_ptr_add(f, entry, IR_PTR16, AS_LORAM, base, index, 1, 4u, 0)->result;
    IrValId val = ir_build_load(f, entry, IR_U8, AS_NONE, addr, AS_LORAM, flags, 1u)->result;
    MirFunc *mf;
    unsigned indexed = 0;
    unsigned shifts = 0;

    if (escaped) {
        ir_build_store(f, entry, out, addr, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    ir_build_store(f, entry, addr, val, AS_LORAM, flags, 1u);
    ir_build_ret(f, entry, val);
    ir_known_optimize(f, NULL);
    // The linker may place the array anywhere in low RAM
    f->values[base].known.umax = 0x1fffu;
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if ((inst->op == M65_LDA || inst->op == M65_STA) && inst->mode == AM_ABS_X &&
            inst->src.kind == MOP_SYM && inst->src.offset == 1) {
            assert(inst->is_volatile == (flags != 0u));
            ++indexed;
        }

        if (inst->op == M65_ASL && inst->mode == AM_ACC) {
            ++shifts;
        }
    }

    assert(indexed == (wide_index || escaped ? 0u : 2u));
    assert(shifts == 2u);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_near_fill_displacements(uint32_t upper, int disable_known, unsigned step_flags)
{
    IrFunc *f = ir_func_create("near_fill_displacements", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId value = ir_build_const(f, entry, IR_U16, 37)->result;
    static Parser parser;
    MirFunc *mf;
    unsigned stores = 0, steps = 0;
    // The first store goes through the base, which keeps the later ones in its bank, unless the
    // steps came out of an index sum that may wrap
    int bounded = !(step_flags & IR_MEM_INDEX_WRAP) || (upper <= 0xfff6u && !disable_known);

    parser.no_known_values = disable_known;
    ir_build_store(f, entry, base, value, AS_NEAR, 0, 2u);

    for (int32_t offset = 2; offset <= 8; offset += 2) {
        IrValId dest = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, IR_VAL_NONE,
                                      offset, 1u, step_flags)->result;
        ir_build_store(f, entry, dest, value, AS_NEAR, 0, 2u);
    }

    ir_build_ret(f, entry, IR_VAL_NONE);
    ir_known_optimize(f, NULL);
    f->values[base].known.umax = upper;
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, &parser, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == M65_STA && inst->mode == AM_ABS_X) {
            char expected[8];

            snprintf(expected, sizeof expected, "$%04X", bounded ? stores * 2u : 0u);
            assert(strcmp(inst->src.sym, expected) == 0);
            ++stores;
        }

        if (inst->op == M65_INX) {
            ++steps;
        }
    }

    assert(stores == 5u && steps == (bounded ? 0u : 8u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_near_fill_displacements(0xfff6u, 0, 0u);
    check_near_fill_displacements(0xfff7u, 0, 0u);
    check_near_fill_displacements(0xfff6u, 1, 0u);
    check_near_fill_displacements(0xfff6u, 0, IR_MEM_INDEX_WRAP);
    check_near_fill_displacements(0xfff7u, 0, IR_MEM_INDEX_WRAP);
    check_near_fill_displacements(0xfff6u, 1, IR_MEM_INDEX_WRAP);
    check_complement_shift_table(0u);
    check_complement_shift_table(1u);
    check_complement_shift_table(2u);

    check_shared_scaled_address(0, 0, 0);
    check_shared_scaled_address(IR_MEM_VOLATILE, 0, 0);
    check_shared_scaled_address(IR_MEM_MMIO, 0, 0);
    check_shared_scaled_address(0, 1, 0);
    check_shared_scaled_address(0, 0, 1);

    check_repeated_immediate_compare(1, 0, 0);
    check_repeated_immediate_compare(0, 0, 0);
    check_repeated_immediate_compare(1, 1, 0);
    check_repeated_immediate_compare(1, 0, 1);
    check_repeated_truth_test(0, 0);
    check_repeated_truth_test(1, 0);
    check_repeated_truth_test(1, 1);
    check_high_word_step(IR_ADD, 256u, 8u, 0, 0, M65_INC);
    check_high_word_step(IR_SUB, 256u, 8u, 0, 0, M65_DEC);
    check_high_word_step(IR_ADD, 0xff00u, 8u, 0, 0, M65_DEC);
    check_high_word_step(IR_ADD, 257u, 8u, 0, 0, M65_NOP);
    check_high_word_step(IR_ADD, 256u, 7u, 0, 0, M65_NOP);
    check_high_word_step(IR_ADD, 256u, 8u, 1, 0, M65_NOP);
    check_high_word_step(IR_ADD, 256u, 8u, 0, 1, M65_NOP);

    check_near_pointer_operand(0, 0, 0);
    check_near_pointer_operand(IR_MEM_VOLATILE, 0, 0);
    check_near_pointer_operand(IR_MEM_MMIO, 0, 0);
    check_near_pointer_operand(0, 1, 0);
    check_near_pointer_operand(0, 0, 1);

    check_address_before_branch(INDEPENDENT_ADDRESS);
    check_address_before_branch(DEPENDENT_ADDRESS);
    check_address_before_branch(VOLATILE_READ);
    check_address_before_branch(SHARED_PREDICATE);
    check_address_before_branch(FLOAT_PREDICATE);
    check_shift_store_alias(1, 0, 0, 0, 1);
    check_shift_store_alias(0, 4, 0, 0, 1);
    check_shift_store_alias(0, -4, 0, 0, 1);
    check_shift_store_alias(0, 3, 0, 0, 0);
    check_shift_store_alias(0, -3, 0, 0, 0);
    check_shift_store_alias(0, 65536, 0, 0, 0);
    check_shift_store_alias(0, 4, IR_MEM_MMIO, 0, 0);
    check_shift_store_alias(1, -2, 0, 0, 0);
    check_shift_store_alias(16383, 0, 0, 0, 1);
    check_shift_store_alias(16383, 2, 0, 0, 0);
    check_shift_store_alias(16384, 0, 0, 0, 0);
    check_shift_store_alias(1, 0, IR_MEM_VOLATILE, 0, 0);
    check_shift_store_alias(1, 0, 0, IR_MEM_VOLATILE, 0);
    check_signed_loaded_compare(IR_CMP_SGT, M65_BPL);
    check_signed_loaded_compare(IR_CMP_SLE, M65_BMI);
    check_return_high_word(IR_CMP_EQ);
    check_return_high_word(IR_CMP_NE);
    check_far_offset(IR_U32, 4, 4);
    check_dropped_arguments(IR_U16, 0, 2, M65_PLA);
    check_dropped_arguments(IR_U16, 1, 2, M65_PLX);
    check_dropped_arguments(IR_U16, 0, 3, M65_TCS); // three pulls are slower than moving S
    check_dropped_arguments(IR_U16, 1, 3, M65_TCS);
    check_dropped_arguments(IR_U16, 0, 4, M65_TCS);
    check_dropped_arguments(IR_U32, 0, 1, M65_PLA);
    check_dropped_arguments(IR_U32, 1, 1, M65_TCS);
    check_dropped_arguments(IR_U64, 1, 2, M65_PLA);
    check_dropped_arguments(IR_U64, 0, 5, M65_TCS);
    check_far_offset(IR_U64, 6, 6);
    check_far_offset(IR_U32, 65532, 65532);
    check_far_offset(IR_U32, 65533, 0);
    check_far_cursor_step(1, M65_BNE);
    check_far_cursor_step(8, M65_BCC);
    check_far_cursor_step(-3, M65_BCS);
    check_far_index(IR_U16, 0);
    check_far_index(IR_U16, 1);
    check_far_index(IR_I16, 0);
    check_far_index(IR_U32, 0);
    check_existing_word_compare(IR_U8, IR_CMP_ULT, 0, 0);
    check_existing_word_compare(IR_U8, IR_CMP_EQ, 0, 0);
    check_existing_word_compare(IR_U8, IR_CMP_NE, 0, 0);
    check_existing_word_compare(IR_U8, IR_CMP_NE, 1, 0);
    check_existing_word_compare(IR_I8, IR_CMP_EQ, 0, 0);
    check_existing_word_compare(IR_U8, IR_CMP_ULT, 1, 0);
    check_existing_word_compare(IR_U8, IR_CMP_ULT, 0, 1);
    puts("test_isel: OK");
    return 0;
}
