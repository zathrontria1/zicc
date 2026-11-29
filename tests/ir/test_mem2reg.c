// Unit tests for ir_mem2reg SSA promotion (diamond, loop, address-taken slot)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_diamond_promotion(void)
{
    IrFunc *f = ir_func_create("diamond_mem2reg", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *left = ir_func_add_block(f, "left");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *merge = ir_func_add_block(f, "merge");
    IrSlotId slot_x = ir_func_add_slot(f, "x", 2, 2, IR_I16, AS_NONE);
    IrInst *p0 = ir_build_param(f, entry, IR_I16, AS_NONE, 0);
    IrInst *zero = ir_build_const(f, entry, IR_I16, 0);
    IrInst *cond = ir_build_cmp(f, entry, IR_CMP_NE, p0->result, zero->result);
    IrInst *c1;
    IrInst *c2;
    IrInst *ld;

    ir_build_cond_br(f, entry, cond->result, left->id, NULL, 0, right->id, NULL, 0);

    c1 = ir_build_const(f, left, IR_I16, 10);
    ir_build_slot_store(f, left, slot_x, 0, c1->result, IR_MEM_NONE);
    ir_build_br(f, left, merge->id, NULL, 0);

    c2 = ir_build_const(f, right, IR_I16, 20);
    ir_build_slot_store(f, right, slot_x, 0, c2->result, IR_MEM_NONE);
    ir_build_br(f, right, merge->id, NULL, 0);

    ld = ir_build_slot_load(f, merge, IR_I16, AS_NONE, slot_x, 0, IR_MEM_NONE);
    ir_build_ret(f, merge, ld->result);

    assert(ir_func_verify(f, stderr) == 1);
    ir_mem2reg(f);
    assert(ir_func_verify(f, stderr) == 1);

    // Slot x should be promoted and merge should have 1 block parameter
    assert(f->slots[slot_x].promoted == 1);
    assert(merge->param_count == 1);
    assert(merge->first->op == IR_RET);
    assert(merge->first->ops[0] == merge->params[0]);

    ir_func_destroy(f);
}

static void test_loop_promotion(void)
{
    IrFunc *f = ir_func_create("loop_mem2reg", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrSlotId slot_i = ir_func_add_slot(f, "i", 2, 2, IR_I16, AS_NONE);
    IrInst *c0 = ir_build_const(f, entry, IR_I16, 0);
    IrInst *lim;
    IrInst *i_head;
    IrInst *cond;
    IrInst *i_body;
    IrInst *one;
    IrInst *next_i;
    IrInst *i_exit;

    ir_build_slot_store(f, entry, slot_i, 0, c0->result, IR_MEM_NONE);
    ir_build_br(f, entry, head->id, NULL, 0);

    i_head = ir_build_slot_load(f, head, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    lim = ir_build_const(f, head, IR_I16, 10);
    cond = ir_build_cmp(f, head, IR_CMP_SLT, i_head->result, lim->result);
    ir_build_cond_br(f, head, cond->result, body->id, NULL, 0, exit_bb->id, NULL, 0);

    i_body = ir_build_slot_load(f, body, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    one = ir_build_const(f, body, IR_I16, 1);
    next_i = ir_build_binary(f, body, IR_ADD, IR_I16, i_body->result, one->result);
    ir_build_slot_store(f, body, slot_i, 0, next_i->result, IR_MEM_NONE);
    ir_build_br(f, body, head->id, NULL, 0);

    i_exit = ir_build_slot_load(f, exit_bb, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    ir_build_ret(f, exit_bb, i_exit->result);

    assert(ir_func_verify(f, stderr) == 1);
    ir_mem2reg(f);
    assert(ir_func_verify(f, stderr) == 1);

    assert(f->slots[slot_i].promoted == 1);
    assert(head->param_count == 1);

    ir_func_destroy(f);
}

static void test_addr_taken_not_promoted(void)
{
    IrFunc *f = ir_func_create("addr_taken", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot_x = ir_func_add_slot(f, "x", 2, 2, IR_I16, AS_NONE);
    IrInst *c = ir_build_const(f, entry, IR_I16, 7);
    IrInst *addr = ir_build_slot_addr(f, entry, slot_x, 0);
    IrInst *ld;

    f->slots[slot_x].addr_taken = 1;
    ir_build_slot_store(f, entry, slot_x, 0, c->result, IR_MEM_NONE);
    ld = ir_build_load(f, entry, IR_I16, AS_NONE, addr->result, AS_STACK, IR_MEM_NONE, 2);
    ir_build_ret(f, entry, ld->result);

    ir_mem2reg(f);
    assert(ir_func_verify(f, stderr) == 1);
    assert(f->slots[slot_x].promoted == 0);

    ir_func_destroy(f);
}

static void test_pruned_ssa_no_dead_undef(void)
{
    IrFunc *f = ir_func_create("pruned_loop", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrSlotId slot_i = ir_func_add_slot(f, "i", 2, 2, IR_I16, AS_NONE);
    IrSlotId slot_tmp = ir_func_add_slot(f, "tmp", 2, 2, IR_I16, AS_NONE);
    IrInst *c0 = ir_build_const(f, entry, IR_I16, 0);
    IrInst *i_head;
    IrInst *lim;
    IrInst *cond;
    IrInst *i_body;
    IrInst *tmp_ld;
    IrInst *one;
    IrInst *next_i;
    IrInst *i_exit;

    // slot_tmp is never initialized before the loop; it is written and read only inside body
    ir_build_slot_store(f, entry, slot_i, 0, c0->result, IR_MEM_NONE);
    ir_build_br(f, entry, head->id, NULL, 0);

    i_head = ir_build_slot_load(f, head, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    lim = ir_build_const(f, head, IR_I16, 10);
    cond = ir_build_cmp(f, head, IR_CMP_SLT, i_head->result, lim->result);
    ir_build_cond_br(f, head, cond->result, body->id, NULL, 0, exit_bb->id, NULL, 0);

    i_body = ir_build_slot_load(f, body, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    ir_build_slot_store(f, body, slot_tmp, 0, i_body->result, IR_MEM_NONE);
    tmp_ld = ir_build_slot_load(f, body, IR_I16, AS_NONE, slot_tmp, 0, IR_MEM_NONE);
    one = ir_build_const(f, body, IR_I16, 1);
    next_i = ir_build_binary(f, body, IR_ADD, IR_I16, tmp_ld->result, one->result);
    ir_build_slot_store(f, body, slot_i, 0, next_i->result, IR_MEM_NONE);
    ir_build_br(f, body, head->id, NULL, 0);

    i_exit = ir_build_slot_load(f, exit_bb, IR_I16, AS_NONE, slot_i, 0, IR_MEM_NONE);
    ir_build_ret(f, exit_bb, i_exit->result);

    assert(ir_func_verify(f, stderr) == 1);
    ir_mem2reg(f);
    assert(ir_func_verify(f, stderr) == 1);

    // Only slot_i should produce a header parameter; slot_tmp is dead at head
    assert(f->slots[slot_i].promoted == 1);
    assert(f->slots[slot_tmp].promoted == 1);
    assert(head->param_count == 1u);

    ir_func_destroy(f);
}

int main(void)
{
    test_diamond_promotion();
    test_loop_promotion();
    test_addr_taken_not_promoted();
    test_pruned_ssa_no_dead_undef();
    puts("test_mem2reg: OK");
    return 0;
}
