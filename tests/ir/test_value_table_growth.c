// Unit tests for ir_gvn_optimize: folds that add a constant must survive the value table moving
//
// Each case fills the value table to capacity, so the constant the fold inserts makes the
// table grow and move. The table is large on purpose, so the allocator hands the old block
// back to the system and a read through a stale pointer faults instead of passing by luck

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

enum { FULL_TABLE_VALUES = 65536 };

// Pads the block with unused constants until the next new value has to grow the table
static void fill_value_table(IrFunc *f, IrBlock *b)
{
    while (f->value_cap < FULL_TABLE_VALUES || f->value_count < f->value_cap) {
        ir_build_const(f, b, IR_U16, 0);
    }
}

// (x op1 3) op2 5 folds to one operation on x
static void check_constant_chain(IrOp inner_op, IrOp outer_op, IrOp folded_op, uint64_t folded_const)
{
    IrFunc *f = ir_func_create("constant_chain", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId three = ir_build_const(f, entry, IR_U16, 3)->result;
    IrValId inner = ir_build_binary(f, entry, inner_op, IR_U16, x, three)->result;
    IrValId five = ir_build_const(f, entry, IR_U16, 5)->result;
    IrInst *outer = ir_build_binary(f, entry, outer_op, IR_U16, inner, five);
    const IrInst *folded;

    fill_value_table(f, entry);
    ir_build_ret(f, entry, outer->result);

    assert(ir_func_verify(f, stderr));

    ir_gvn_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    assert(outer->op == folded_op);
    assert(outer->ops[0] == x);

    folded = f->values[outer->ops[1]].def_inst;
    assert(folded && folded->op == IR_CONST);
    assert(folded->u.imm.u64 == folded_const);
    ir_func_destroy(f);
}

// zext(trunc(x16 -> u8)) becomes x16 & 0xFF
static void check_low_byte_mask(void)
{
    IrFunc *f = ir_func_create("low_byte_mask", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId low = ir_build_cast(f, entry, IR_TRUNC, IR_U8, AS_NONE, x)->result;
    IrInst *wide = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, low);
    const IrInst *mask;

    fill_value_table(f, entry);
    ir_build_ret(f, entry, wide->result);

    assert(ir_func_verify(f, stderr));

    ir_gvn_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    assert(wide->op == IR_AND);
    assert(wide->ops[0] == x);

    mask = f->values[wide->ops[1]].def_inst;
    assert(mask && mask->op == IR_CONST);
    assert(mask->u.imm.u64 == 0xFFu);
    ir_func_destroy(f);
}

int main(void)
{
    check_constant_chain(IR_ADD, IR_ADD, IR_ADD, 8);
    check_constant_chain(IR_SUB, IR_SUB, IR_SUB, 8);
    check_constant_chain(IR_ADD, IR_SUB, IR_ADD, 65534);
    check_low_byte_mask();
    puts("test_value_table_growth: OK");
    return 0;
}
