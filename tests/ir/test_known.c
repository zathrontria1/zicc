// Unit tests for ir_known_optimize (SCCP, dead branch pruning, known-bits mask elimination)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_sccp_constant_branch(void)
{
    IrFunc *f = ir_func_create("sccp_br", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *tbb = ir_func_add_block(f, "then");
    IrBlock *fbb = ir_func_add_block(f, "else");
    IrValId c3 = ir_build_const(f, entry, IR_I16, 3)->result;
    IrValId c5 = ir_build_const(f, entry, IR_I16, 5)->result;
    IrValId sum = ir_build_binary(f, entry, IR_ADD, IR_I16, c3, c5)->result;
    IrValId c8 = ir_build_const(f, entry, IR_I16, 8)->result;
    IrValId cmp = ir_build_cmp(f, entry, IR_CMP_EQ, sum, c8)->result;

    ir_build_cond_br(f, entry, cmp, tbb->id, NULL, 0, fbb->id, NULL, 0);
    ir_build_ret(f, tbb, ir_build_const(f, tbb, IR_I16, 42)->result);
    ir_build_ret(f, fbb, ir_build_const(f, fbb, IR_I16, 99)->result);

    assert(ir_func_verify(f, stderr));

    ir_known_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // Entry terminator must have folded to unconditional IR_BR to tbb
    assert(entry->last != NULL);
    assert(entry->last->op == IR_BR);
    assert(entry->last->u.br.target == tbb->id);

    ir_func_destroy(f);
}

static void test_known_bits_mask_elision(void)
{
    IrFunc *f = ir_func_create("mask_elide", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U8, AS_NONE, 0)->result;
    IrValId zx = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, x)->result;
    IrValId m = ir_build_const(f, entry, IR_U16, 0x00FFu)->result;
    IrValId masked = ir_build_binary(f, entry, IR_AND, IR_U16, zx, m)->result;

    ir_build_ret(f, entry, masked);

    assert(ir_func_verify(f, stderr));

    ir_known_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // Redundant & 0x00FF on zext(u8) must be eliminated
    assert(entry->last->op == IR_RET);
    assert(entry->last->ops[0] == zx);
    assert(f->values[zx].known.valid);
    assert(f->values[zx].known.min == 0 && f->values[zx].known.max == 255);

    ir_func_destroy(f);
}

static void test_u32_high_bit_range(void)
{
    IrFunc *f = ir_func_create("u32_hi", IR_U32, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId big = ir_build_const(f, entry, IR_U32, 0xC0000000u)->result;

    ir_build_ret(f, entry, big);

    assert(ir_func_verify(f, stderr));
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    // Unsigned values above INT32_MAX must preserve umin/umax and clear signed_valid
    assert(f->values[big].known.valid == 1);
    assert(f->values[big].known.signed_valid == 0);
    assert(f->values[big].known.umin == 0xC0000000u);
    assert(f->values[big].known.umax == 0xC0000000u);

    ir_func_destroy(f);
}

static void test_near_pointer_ranges(void)
{
    IrFunc *f = ir_func_create("near_ranges", IR_U32, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "bytes", 16u, 1u, IR_VOID, AS_NONE);
    IrValId base = ir_build_slot_addr(f, entry, slot, 0)->result;
    IrValId inside = ir_build_slot_addr(f, entry, slot, 15)->result;
    IrValId outside = ir_build_slot_addr(f, entry, slot, 16)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0u)->result;
    IrValId null_ptr = ir_build_cast(f, entry, IR_INT_TO_PTR, IR_PTR16, AS_NEAR, zero)->result;
    IrValId null_far = ir_build_cast(f, entry, IR_NEAR_TO_FAR, IR_PTR24, AS_FAR, null_ptr)->result;
    IrValId widened = ir_build_cast(f, entry, IR_NEAR_TO_FAR, IR_PTR24, AS_FAR, inside)->result;
    IrValId bits = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U32, AS_NONE, widened)->result;
    IrValId wrapped = ir_build_ptr_add(f, entry, IR_PTR16, AS_STACK, base, IR_VAL_NONE,
                                       -16, 1u, 0)->result;

    ir_build_ret(f, entry, bits);
    assert(ir_func_verify(f, stderr));
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    assert(f->values[base].known.umax == 0x1ff0u);
    assert(f->values[inside].known.umax == 0x1fffu);
    assert(f->values[outside].known.umax == UINT16_MAX);
    assert(f->values[null_far].known.umax == 0u);
    assert(f->values[bits].known.umin == 0x7e0010u);
    assert(f->values[bits].known.umax == 0x7e1fffu);
    assert((f->values[bits].known.one_mask & 0x7e0000u) == 0x7e0000u);
    assert(f->values[wrapped].known.umax == UINT16_MAX);
    ir_func_destroy(f);
}

static void test_pointer_difference_range(unsigned size, int offset, int max_difference)
{
    IrFunc *f = ir_func_create("pointer_difference", IR_I32, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "array", size, 1u, IR_VOID, AS_NONE);
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_STACK, 0u)->result;
    IrValId base = ir_build_slot_addr(f, entry, slot, offset)->result;
    IrValId diff = ir_build_binary(f, entry, IR_PTR_DIFF, IR_I16, ptr, base)->result;
    IrValId reverse = ir_build_binary(f, entry, IR_PTR_DIFF, IR_I16, base, ptr)->result;
    IrValId left = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_I16, AS_NONE, ptr)->result;
    IrValId right = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_I16, AS_NONE, base)->result;
    IrValId integer_diff = ir_build_binary(f, entry, IR_SUB, IR_I16, left, right)->result;
    IrInst *wide = ir_build_cast(f, entry, IR_SEXT, IR_I32, AS_NONE, diff);

    ir_build_ret(f, entry, wide->result);
    assert(ir_func_verify(f, stderr));
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (max_difference >= 0) {
        assert(f->values[diff].known.min == 0 && f->values[diff].known.max == max_difference);
        assert(wide->op == IR_ZEXT);
    } else {
        assert(f->values[diff].known.min == INT16_MIN);
        assert(wide->op == IR_SEXT);
    }

    assert(f->values[reverse].known.min == INT16_MIN);
    assert(f->values[integer_diff].known.min == INT16_MIN);
    ir_func_destroy(f);
}

static void test_guarded_loop_range(int wide_entry, IrCmpPred pred, int byte_limit)
{
    IrFunc *f = ir_func_create("guard_range", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *loop = ir_func_add_block(f, "loop");
    IrBlock *done = ir_func_add_block(f, "done");
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId stop;
    IrValId byte = ir_build_param(f, entry, IR_U8, AS_NONE, 1u)->result;
    IrValId two = ir_build_const(f, entry, IR_U16, 2u)->result;
    IrValId initial = one;
    IrValId counter = ir_block_add_param(f, loop, IR_U16, AS_NONE);
    IrValId next = ir_build_binary(f, loop, IR_ADD, IR_U16, counter, one)->result;
    int inverted = pred == IR_CMP_UGE || pred == IR_CMP_UGT;
    IrValId scaled = ir_build_binary(f, loop, IR_SHL, IR_U16, counter, two)->result;
    IrValId test;
    unsigned strict = pred == IR_CMP_ULT || pred == IR_CMP_UGE;
    unsigned upper = wide_entry ? 4095u : (byte_limit ? 255u : 2000u) - strict;

    if (byte_limit) {
        stop = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, byte)->result;
    } else {
        stop = ir_build_const(f, entry, IR_U16, 2000)->result;
    }

    test = ir_build_cmp(f, loop, pred, next, stop)->result;

    if (wide_entry) {
        IrValId input = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
        IrValId mask = ir_build_const(f, entry, IR_U16, 4095)->result;

        initial = ir_build_binary(f, entry, IR_AND, IR_U16, input, mask)->result;
    }

    ir_build_br(f, entry, loop->id, &initial, 1u);

    if (inverted) {
        ir_build_cond_br(f, loop, test, done->id, NULL, 0, loop->id, &next, 1u);
    } else {
        ir_build_cond_br(f, loop, test, loop->id, &next, 1u, done->id, NULL, 0);
    }

    ir_build_ret(f, done, next);
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(f->values[counter].known.valid);
    assert(f->values[counter].known.umax == upper);
    assert(f->values[scaled].known.umax == upper * 4u);
    ir_func_destroy(f);
}

static void test_guarded_use(int bypass)
{
    IrFunc *f = ir_func_create("guarded_use", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *guard = ir_func_add_block(f, "guard");
    IrBlock *loop = ir_func_add_block(f, "loop");
    IrBlock *out = ir_func_add_block(f, "out");
    IrValId k = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId more = ir_build_param(f, entry, IR_I1, AS_NONE, 1)->result;
    IrValId limit = ir_build_const(f, guard, IR_U16, 256)->result;
    IrValId wide = ir_build_cmp(f, guard, IR_CMP_UGE, k, limit)->result;
    IrValId promoted = ir_build_cast(f, loop, IR_ZEXT, IR_U32, AS_NONE, k)->result;

    ir_build_cond_br(f, entry, more, guard->id, NULL, 0, bypass ? loop->id : out->id, NULL, 0);
    ir_build_cond_br(f, guard, wide, out->id, NULL, 0, loop->id, NULL, 0);
    ir_build_cond_br(f, loop, more, loop->id, NULL, 0, out->id, NULL, 0);
    ir_build_ret(f, out, k);
    ir_func_compute_doms(f);

    assert(ir_unsigned_max_at(f, k, loop->id) == (bypass ? UINT16_MAX : 255u));
    assert(ir_unsigned_max_at(f, promoted, loop->id) == (bypass ? UINT16_MAX : 255u));
    assert(ir_unsigned_max_at(f, k, out->id) == UINT16_MAX);
    ir_func_destroy(f);
}

static void test_shift_wrap_range(void)
{
    IrFunc *f = ir_func_create("shift_bounds", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId input = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
    IrValId limit = ir_build_const(f, entry, IR_U16, 0x3fffu)->result;
    IrValId high = ir_build_const(f, entry, IR_U16, 0x4000u)->result;
    IrValId masked = ir_build_binary(f, entry, IR_AND, IR_U16, input, limit)->result;
    IrValId upper = ir_build_binary(f, entry, IR_OR, IR_U16, masked, high)->result;
    IrValId two = ir_build_const(f, entry, IR_U16, 2u)->result;
    IrValId result = ir_build_binary(f, entry, IR_SHL, IR_U16, upper, two)->result;

    ir_build_ret(f, entry, result);
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(f->values[result].known.umin == 0u);
    assert(f->values[result].known.umax >= 65532u);
    ir_func_destroy(f);
}

static void test_near_pointer_word_comparison(int32_t offset, int equal)
{
    Symbol object = {0};
    IrFunc *f = ir_func_create("near_word_compare", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId first = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, &object, NULL, "array", 40, -1)->result;
    IrValId next = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, &object, NULL, "array", offset, -1)->result;
    IrValId left = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U16, AS_NONE, first)->result;
    IrValId right = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U16, AS_NONE, next)->result;
    IrValId result = ir_build_cmp(f, entry, IR_CMP_EQ, left, right)->result;

    ir_build_ret(f, entry, result);
    ir_known_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));
    assert(f->values[result].known.valid);
    assert(f->values[result].known.umin == (uint32_t)equal);
    assert(f->values[result].known.umax == (uint32_t)equal);
    ir_func_destroy(f);
}

static void test_loop_header_guard_widening(void)
{
    IrFunc *f = ir_func_create("loop_header_guard_widening", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *latch = ir_func_add_block(f, "latch");
    IrBlock *done = ir_func_add_block(f, "done");
    IrValId raw = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
    IrValId mask = ir_build_const(f, entry, IR_U16, 15u)->result;
    IrValId idx = ir_build_binary(f, entry, IR_AND, IR_U16, raw, mask)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1u)->result;
    IrValId eight = ir_build_const(f, entry, IR_U16, 8u)->result;
    IrValId limit = ir_block_add_param(f, header, IR_U16, AS_NONE);
    IrValId cond = ir_build_cmp(f, header, IR_CMP_ULT, idx, limit)->result;
    IrValId plus = ir_build_binary(f, body, IR_ADD, IR_U16, idx, one)->result;
    IrValId back_cond = ir_build_param(f, entry, IR_I1, AS_NONE, 1u)->result;

    // Iteration 1 narrows idx < 1 in body (plus = 1); latch back-edge widens limit to [1, 8]
    // without re-dirtying body directly, so body must be re-evaluated via prev_val_changed
    ir_build_br(f, entry, header->id, &one, 1u);
    ir_build_cond_br(f, header, cond, body->id, NULL, 0u, done->id, &one, 1u);
    ir_build_br(f, body, latch->id, NULL, 0u);
    ir_build_cond_br(f, latch, back_cond, header->id, &eight, 1u, done->id, &plus, 1u);
    {
        IrValId result = ir_block_add_param(f, done, IR_U16, AS_NONE);

        ir_build_ret(f, done, result);
    }

    assert(ir_func_verify(f, stderr));
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    assert(f->values[plus].known.valid);
    assert(f->values[plus].known.umin == 1u);
    assert(f->values[plus].known.umax == 8u);
    ir_func_destroy(f);
}

static void test_constant_switch(IrType type, int64_t selected)
{
    IrFunc *f = ir_func_create("constant_switch", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *hit = ir_func_add_block(f, "hit");
    IrBlock *miss = ir_func_add_block(f, "miss");
    IrBlock *done = ir_func_add_block(f, "done");
    IrValId selector = ir_build_const(f, entry, type, (uint64_t)selected)->result;
    IrInst *dispatch = ir_build_switch(f, entry, selector, miss->id);
    IrValId yes = ir_build_const(f, hit, IR_U16, 33)->result;
    IrValId no = ir_build_const(f, miss, IR_U16, 66)->result;
    IrValId merged = ir_block_add_param(f, done, IR_U16, AS_NONE);
    IrValId one = ir_build_const(f, done, IR_U16, 1)->result;
    IrValId result = ir_build_binary(f, done, IR_ADD, IR_U16, merged, one)->result;

    ir_switch_add_case(f, dispatch, selected, hit->id);
    ir_build_br(f, hit, done->id, &yes, 1);
    ir_build_br(f, miss, done->id, &no, 1);
    ir_build_ret(f, done, result);
    assert(ir_func_verify(f, stderr));
    ir_known_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(f->values[result].known.valid);
    assert(f->values[result].known.umin == 34);
    assert(f->values[result].known.umax == 34);
    ir_func_destroy(f);
}

int main(void)
{
    test_constant_switch(IR_I16, -1);
    test_constant_switch(IR_I16, -32768);
    test_constant_switch(IR_I16, 32767);
    test_constant_switch(IR_I32, INT32_MIN);
    test_constant_switch(IR_U16, 65535);
    test_constant_switch(IR_U32, UINT32_C(0x80000000));
    test_loop_header_guard_widening();
    test_near_pointer_word_comparison(640, 0);
    test_near_pointer_word_comparison(40 + 65536, 1);
    test_shift_wrap_range();
    test_guarded_use(0);
    test_guarded_use(1);
    test_sccp_constant_branch();
    test_known_bits_mask_elision();
    test_u32_high_bit_range();
    test_near_pointer_ranges();
    test_pointer_difference_range(32u, 0, 32);
    test_pointer_difference_range(32u, 1, -1);
    test_pointer_difference_range(0u, 0, -1);
    test_pointer_difference_range(32768u, 0, -1);
    test_guarded_loop_range(0, IR_CMP_ULE, 0);
    test_guarded_loop_range(0, IR_CMP_UGT, 1);
    test_guarded_loop_range(0, IR_CMP_ULT, 0);
    test_guarded_loop_range(0, IR_CMP_ULT, 1);
    test_guarded_loop_range(0, IR_CMP_UGE, 0);
    test_guarded_loop_range(0, IR_CMP_UGE, 1);
    test_guarded_loop_range(1, IR_CMP_ULT, 0);
    test_guarded_loop_range(1, IR_CMP_ULT, 1);
    puts("test_known: OK");
    return 0;
}
