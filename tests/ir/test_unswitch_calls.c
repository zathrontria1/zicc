// Check call ownership and all call value fields across loop unswitching
#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static IrInst *append_call(IrFunc *f, IrBlock *b, IrValId arg, IrValId ptr)
{
    IrInst *call = ir_inst_create(f, IR_CALL, IR_VOID, AS_NONE);

    call->u.call.callee_name = "use";
    call->u.call.callee_val = ptr;
    call->u.call.sret_ptr = ptr;
    call->u.call.has_sret = ptr != IR_VAL_NONE;
    ir_vallist_push(f, &call->u.call.args, arg);
    ir_block_append(b, call);
    return call;
}

static void test_unswitch_calls(unsigned escape_field)
{
    IrFunc *f = ir_func_create("unswitch_calls", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrBlock *latch = ir_func_add_block(f, "latch");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId mode = ir_build_param(f, entry, IR_I1, AS_NONE, 0)->result;
    IrValId limit = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 2)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId iv = ir_block_add_param(f, header, IR_U16, AS_NONE);
    IrValId ptr = ir_block_add_param(f, header, IR_PTR16, AS_NEAR);
    IrValId init[2] = {zero, base};
    IrInst *original = append_call(f, header, iv, ptr);
    IrValId *original_args = original->u.call.args.items;
    IrValId next = ir_build_binary(f, latch, IR_ADD, IR_U16, iv, one)->result;
    IrValId next_ptr = ir_build_ptr_add(f, latch, IR_PTR16, AS_NEAR, ptr, one, 0, 2, 0)->result;
    IrValId back[2] = {next, next_ptr};
    IrValId cond = ir_build_cmp(f, latch, IR_CMP_ULT, next, limit)->result;
    unsigned copies = 0;

    ir_build_br(f, entry, header->id, init, 2);
    ir_build_cond_br(f, header, mode, yes->id, NULL, 0, no->id, NULL, 0);
    append_call(f, yes, iv, ptr);
    append_call(f, no, iv, ptr);
    ir_build_br(f, yes, latch->id, NULL, 0);
    ir_build_br(f, no, latch->id, NULL, 0);
    ir_build_cond_br(f, latch, cond, header->id, back, 2, exit->id, NULL, 0);

    if (escape_field) {
        IrInst *call = append_call(f, exit, zero, IR_VAL_NONE);

        if (escape_field == 1) {
            call->u.call.args.items[0] = next;
        } else if (escape_field == 2) {
            call->u.call.callee_val = next_ptr;
        } else {
            call->u.call.has_sret = 1;
            call->u.call.sret_ptr = next_ptr;
        }
    }

    ir_build_ret(f, exit, IR_VAL_NONE);
    assert(ir_func_verify(f, stderr));
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(original->u.call.args.items == original_args);
    assert(original->u.call.args.items[0] == iv);
    assert(original->u.call.callee_val == ptr);
    assert(original->u.call.sret_ptr == ptr);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        if (b == header || b->param_count != 2) {
            continue;
        }

        for (IrInst *inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL) {
                assert(inst->u.call.args.items != original_args);
                assert(inst->u.call.args.items[0] == b->params[0]);
                assert(inst->u.call.callee_val == b->params[1]);
                assert(inst->u.call.sret_ptr == b->params[1]);
                ++copies;
            }
        }
    }

    assert(copies == (escape_field ? 0u : 2u));
    ir_func_destroy(f);
}

int main(void)
{
    test_unswitch_calls(0);
    test_unswitch_calls(1);
    test_unswitch_calls(2);
    test_unswitch_calls(3);
    puts("test_unswitch_calls: OK");
    return 0;
}
