// Unit test for ir_gvn_optimize: an index shared by both arms of a branch must reach both

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

// if (c) table[off + n] = x; else table[off + n] = 0;
static void check_shared_index_store(int extra_store)
{
    IrFunc *f = ir_func_create("shared_index_store", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *then_bb = ir_func_add_block(f, "then");
    IrBlock *else_bb = ir_func_add_block(f, "else");
    IrValId off = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId x = ir_build_param(f, entry, IR_U8, AS_NONE, 1)->result;
    IrValId n = ir_build_param(f, entry, IR_U16, AS_NONE, 2)->result;
    IrValId c = ir_build_param(f, entry, IR_U8, AS_NONE, 3)->result;
    IrValId table = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "table", 0, -1)->result;
    IrValId index = ir_build_binary(f, entry, IR_ADD, IR_U16, off, n)->result;
    IrValId element = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, table, index, 0, 1u, 0)->result;
    IrValId zero;

    ir_build_cond_br(f, entry, c, then_bb->id, NULL, 0, else_bb->id, NULL, 0);

    ir_build_store(f, then_bb, element, x, AS_NEAR, 0, 1);

    if (extra_store) {
        IrValId next = ir_build_ptr_add(f, then_bb, IR_PTR16, AS_NEAR, table, off, 1, 1u, 0)->result;

        ir_build_store(f, then_bb, next, x, AS_NEAR, 0, 1);
    }

    ir_build_ret(f, then_bb, IR_VAL_NONE);

    zero = ir_build_const(f, else_bb, IR_U8, 0)->result;
    ir_build_store(f, else_bb, element, zero, AS_NEAR, 0, 1);
    ir_build_ret(f, else_bb, IR_VAL_NONE);

    assert(ir_func_verify(f, stderr));

    ir_gvn_optimize(f, NULL);

    // The index sum has a user in each arm, so it must still dominate both stores
    assert(ir_func_verify(f, stderr));
    ir_func_destroy(f);
}

int main(void)
{
    check_shared_index_store(0);
    check_shared_index_store(1);
    puts("test_cold_sink_uses: OK");
    return 0;
}
