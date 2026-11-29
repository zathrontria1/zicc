// Unit tests for ZIR core constructors, CFG, dominators, printer, and verifier

#include "../../src/ir/ir.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static void test_diamond_cfg_and_doms(void)
{
    IrFunc *f = ir_func_create("diamond", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *left = ir_func_add_block(f, "left");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *merge = ir_func_add_block(f, "merge");
    IrInst *p0;
    IrInst *zero;
    IrInst *cond;
    IrInst *c1;
    IrInst *c2;
    IrValId mparam;

    p0 = ir_build_param(f, entry, IR_I16, AS_NONE, 0);
    zero = ir_build_const(f, entry, IR_I16, 0);
    cond = ir_build_cmp(f, entry, IR_CMP_NE, p0->result, zero->result);
    ir_build_cond_br(f, entry, cond->result, left->id, NULL, 0, right->id, NULL, 0);

    mparam = ir_block_add_param(f, merge, IR_I16, AS_NONE);

    c1 = ir_build_const(f, left, IR_I16, 10);
    ir_build_br(f, left, merge->id, &c1->result, 1);

    c2 = ir_build_const(f, right, IR_I16, 20);
    ir_build_br(f, right, merge->id, &c2->result, 1);

    ir_build_ret(f, merge, mparam);

    assert(ir_func_verify(f, stderr) == 1);
    assert(f->rpo_count == 4);
    assert(ir_block_dominates(f, entry->id, merge->id) == 1);
    assert(ir_block_dominates(f, left->id, merge->id) == 0);
    assert(ir_block_dominates(f, right->id, merge->id) == 0);
    assert(merge->idom == entry->id);

    ir_func_recompute_uses(f);
    assert(f->values[p0->result].use_count == 1);
    assert(f->values[mparam].use_count == 1);

    ir_func_destroy(f);
}

static void test_verifier_catches_dominance_violation(void)
{
    IrFunc *f = ir_func_create("bad_dom", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *left = ir_func_add_block(f, "left");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *merge = ir_func_add_block(f, "merge");
    IrInst *cond = ir_build_const(f, entry, IR_I1, 1);
    IrInst *only_left;

    ir_build_cond_br(f, entry, cond->result, left->id, NULL, 0, right->id, NULL, 0);

    only_left = ir_build_const(f, left, IR_I16, 42);
    ir_build_br(f, left, merge->id, NULL, 0);
    ir_build_br(f, right, merge->id, NULL, 0);

    // Invalid: only_left does not dominate merge
    ir_build_ret(f, merge, only_left->result);

    assert(ir_func_verify(f, NULL) == 0);
    ir_func_destroy(f);
}

static void test_verifier_catches_arg_mismatch(void)
{
    IrFunc *f = ir_func_create("bad_args", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *dst = ir_func_add_block(f, "dst");
    IrValId p = ir_block_add_param(f, dst, IR_I16, AS_NONE);

    // Invalid: passes 0 args to a block expecting 1 param
    ir_build_br(f, entry, dst->id, NULL, 0);
    ir_build_ret(f, dst, p);

    assert(ir_func_verify(f, NULL) == 0);
    ir_func_destroy(f);
}

static void test_replace_all_uses(void)
{
    IrFunc *f = ir_func_create("rauw", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrInst *a = ir_build_const(f, entry, IR_I16, 5);
    IrInst *b = ir_build_const(f, entry, IR_I16, 7);
    IrInst *sum = ir_build_binary(f, entry, IR_ADD, IR_I16, a->result, a->result);

    ir_build_ret(f, entry, sum->result);
    ir_func_replace_all_uses(f, a->result, b->result);
    ir_func_recompute_uses(f);

    assert(f->values[a->result].use_count == 0);
    assert(f->values[b->result].use_count == 2);
    assert(sum->ops[0] == b->result);
    assert(sum->ops[1] == b->result);
    assert(ir_func_verify(f, stderr) == 1);

    ir_func_destroy(f);
}

static void test_cfg_simplify(void)
{
    IrFunc *f = ir_func_create("cfg_simp", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *tramp = ir_func_add_block(f, "tramp");
    IrBlock *dead = ir_func_add_block(f, "dead");
    IrBlock *left = ir_func_add_block(f, "left");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *merge = ir_func_add_block(f, "merge");
    IrBlock *final_t = ir_func_add_block(f, "final_t");
    IrBlock *final_f = ir_func_add_block(f, "final_f");
    IrValId p0 = ir_build_param(f, entry, IR_I1, AS_NONE, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_I1, 1)->result;
    IrValId inv = ir_build_binary(f, entry, IR_XOR, IR_I1, p0, one)->result;
    IrValId mcond = ir_block_add_param(f, merge, IR_I1, AS_NONE);
    IrValId c1;
    IrValId c0;

    // entry branches on inverted bool to tramp (true) and right (false)
    ir_build_cond_br(f, entry, inv, tramp->id, NULL, 0, right->id, NULL, 0);

    // tramp is an empty jump to left
    ir_build_br(f, tramp, left->id, NULL, 0);

    // dead is unreachable
    ir_build_ret(f, dead, ir_build_const(f, dead, IR_I16, 77)->result);

    // left/right pass constant bool into merge's short-circuit cond_br
    c1 = ir_build_const(f, left, IR_I1, 1)->result;
    ir_build_br(f, left, merge->id, &c1, 1);
    c0 = ir_build_const(f, right, IR_I1, 0)->result;
    ir_build_br(f, right, merge->id, &c0, 1);

    ir_build_cond_br(f, merge, mcond, final_t->id, NULL, 0, final_f->id, NULL, 0);
    ir_build_ret(f, final_t, ir_build_const(f, final_t, IR_I16, 10)->result);
    ir_build_ret(f, final_f, ir_build_const(f, final_f, IR_I16, 20)->result);

    assert(ir_func_verify(f, stderr) == 1);
    ir_cfg_simplify(f);
    assert(ir_func_verify(f, stderr) == 1);

    // Dead, tramp, left, right, and merge should all collapse away, leaving entry + final_t + final_f
    assert(f->block_count == 3u);
    assert(f->blocks[0]->last->op == IR_COND_BR);
    assert(f->blocks[0]->last->ops[0] == p0);

    ir_func_destroy(f);
}

static void check_constant_edge_args(unsigned condition)
{
    IrFunc *f = ir_func_create("constant_edge", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId yes = ir_build_const(f, entry, IR_I16, 42)->result;
    IrValId no = ir_build_const(f, entry, IR_I16, 77)->result;
    IrValId cond = ir_build_const(f, entry, IR_I1, condition)->result;
    IrValId result = ir_block_add_param(f, join, IR_I16, AS_NONE);

    ir_build_cond_br(f, entry, cond, join->id, &yes, 1, join->id, &no, 1);
    ir_build_ret(f, join, result);
    ir_cfg_simplify(f);
    assert(ir_func_verify(f, stderr));
    assert(f->block_count == 1u);
    assert(entry->last->op == IR_RET);
    assert(entry->last->ops[0] == (condition ? yes : no));
    ir_func_destroy(f);
}

static void check_constant_compare_after_cast(void)
{
    IrFunc *f = ir_func_create("constant_compare", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId unsigned_bits = ir_build_const(f, entry, IR_U16, 0xffffu)->result;
    IrValId converted = ir_build_cast(f, entry, IR_ZEXT, IR_I16, AS_NONE, unsigned_bits)->result;
    IrValId zero = ir_build_const(f, entry, IR_I16, 0u)->result;
    IrValId comparison = ir_build_cmp(f, entry, IR_CMP_SLT, converted, zero)->result;

    ir_build_cond_br(f, entry, comparison, yes->id, NULL, 0, no->id, NULL, 0);
    ir_build_ret(f, yes, ir_build_const(f, yes, IR_I16, 42u)->result);
    ir_build_ret(f, no, ir_build_const(f, no, IR_I16, 77u)->result);

    ir_cfg_simplify(f);
    assert(ir_func_verify(f, stderr));
    assert(f->block_count == 1u);
    assert(entry->last->op == IR_RET);
    assert(f->values[entry->last->ops[0]].def_inst->u.imm.u64 == 42u);
    ir_func_destroy(f);
}

int main(void)
{
    test_diamond_cfg_and_doms();
    test_verifier_catches_dominance_violation();
    test_verifier_catches_arg_mismatch();
    test_replace_all_uses();
    test_cfg_simplify();
    check_constant_edge_args(1);
    check_constant_edge_args(0);
    check_constant_compare_after_cast();
    puts("test_ir_core: OK");
    return 0;
}
