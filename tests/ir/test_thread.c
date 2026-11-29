// Unit tests for ir_thread_jumps (skipping a memory test that a dominating branch already decided)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef struct {
    IrFunc *f;
    IrBlock *entry;
    IrBlock *middle;
    IrBlock *test;
    IrBlock *hit;
    IrBlock *miss;
} Shape;

static IrValId load_word(IrFunc *f, IrBlock *b, const char *name, uint32_t flags)
{
    IrValId addr = ir_build_sym_addr(f, b, IR_PTR16, AS_NEAR, NULL, NULL, name, 0, -1)->result;

    return ir_build_load(f, b, IR_U16, AS_NONE, addr, AS_NEAR, flags, 2)->result;
}

static IrValId compare_words(IrFunc *f, IrBlock *b, IrCmpPred pred, uint32_t flags)
{
    IrValId left = load_word(f, b, "left", flags);
    IrValId right = load_word(f, b, "right", flags);

    return ir_build_cmp(f, b, pred, left, right)->result;
}

static void store_other(IrFunc *f, IrBlock *b)
{
    IrValId addr = ir_build_sym_addr(f, b, IR_PTR16, AS_NEAR, NULL, NULL, "other", 0, -1)->result;
    IrValId one = ir_build_const(f, b, IR_U16, 1)->result;

    ir_build_store(f, b, addr, one, AS_NEAR, IR_MEM_NONE, 2);
}

// entry tests left != right, then both edges reach the test block that tests it again.
// The false (equal) edge goes through the middle block, which runs middle_op first
static Shape make_shape(IrCmpPred first_pred, IrCmpPred second_pred, int middle_stores,
                        int middle_calls, uint32_t test_flags)
{
    Shape s;
    IrValId first;
    IrValId second;

    s.f = ir_func_create("thread", IR_VOID, AS_NONE);
    s.entry = ir_func_add_block(s.f, "entry");
    s.middle = ir_func_add_block(s.f, "middle");
    s.test = ir_func_add_block(s.f, "test");
    s.hit = ir_func_add_block(s.f, "hit");
    s.miss = ir_func_add_block(s.f, "miss");

    first = compare_words(s.f, s.entry, first_pred, IR_MEM_NONE);
    ir_build_cond_br(s.f, s.entry, first, s.test->id, NULL, 0, s.middle->id, NULL, 0);

    if (middle_stores) {
        store_other(s.f, s.middle);
    }

    if (middle_calls) {
        IrInst *call = ir_inst_create(s.f, IR_CALL, IR_VOID, AS_NONE);

        call->u.call.callee_name = "touch";
        ir_block_append(s.middle, call);
    }

    ir_build_br(s.f, s.middle, s.test->id, NULL, 0);

    second = compare_words(s.f, s.test, second_pred, test_flags);
    ir_build_cond_br(s.f, s.test, second, s.hit->id, NULL, 0, s.miss->id, NULL, 0);
    ir_build_ret(s.f, s.hit, IR_VAL_NONE);
    ir_build_ret(s.f, s.miss, IR_VAL_NONE);

    assert(ir_func_verify(s.f, stderr));

    return s;
}

// Thread until nothing more changes
static void thread_all(IrFunc *f)
{
    uint32_t rounds = 0;

    while (ir_thread_jumps(f) && rounds < 8u) {
        ++rounds;
        assert(ir_func_verify(f, stderr));
    }
}

// The entry branch decides the repeated test on its own edges. The store block joins the same
// test without any facts, so it must keep reaching it
static void test_threads_proven_edges(void)
{
    Shape s = make_shape(IR_CMP_NE, IR_CMP_NE, 1, 0, IR_MEM_NONE);

    thread_all(s.f);

    // left != right true means the repeated != is true, false means it is false
    assert(s.entry->last->u.cond_br.true_target == s.hit->id);
    assert(s.entry->last->u.cond_br.false_target == s.middle->id);
    assert(s.middle->last->u.br.target == s.test->id);
    ir_func_destroy(s.f);
}

// With == the true edge is proven equal, so the repeated == is true
static void test_threads_equal_test(void)
{
    Shape s = make_shape(IR_CMP_EQ, IR_CMP_EQ, 0, 0, IR_MEM_NONE);

    thread_all(s.f);
    assert(s.entry->last->u.cond_br.true_target == s.hit->id);
    ir_func_destroy(s.f);
}

static void test_call_between_blocks_keeps_test(void)
{
    // A call may change the words, so the path through it re-tests
    Shape s = make_shape(IR_CMP_NE, IR_CMP_NE, 0, 1, IR_MEM_NONE);

    thread_all(s.f);
    assert(s.entry->last->u.cond_br.true_target == s.hit->id);
    assert(s.middle->last->u.br.target == s.test->id);
    ir_func_destroy(s.f);
}

static void test_volatile_test_is_kept(void)
{
    Shape s = make_shape(IR_CMP_NE, IR_CMP_NE, 0, 0, IR_MEM_VOLATILE);

    assert(!ir_thread_jumps(s.f));
    assert(s.test->pred_count == 2u);
    ir_func_destroy(s.f);
}

static void test_store_after_load_in_branch_block(void)
{
    // The branch block writes memory after its loads, so its comparison proves nothing later
    IrFunc *f = ir_func_create("late_store", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *other = ir_func_add_block(f, "other");
    IrBlock *test = ir_func_add_block(f, "test");
    IrBlock *hit = ir_func_add_block(f, "hit");
    IrBlock *miss = ir_func_add_block(f, "miss");
    IrValId first = compare_words(f, entry, IR_CMP_NE, IR_MEM_NONE);
    IrValId second;

    store_other(f, entry);
    ir_build_cond_br(f, entry, first, other->id, NULL, 0, test->id, NULL, 0);
    ir_build_br(f, other, test->id, NULL, 0);
    second = compare_words(f, test, IR_CMP_NE, IR_MEM_NONE);
    ir_build_cond_br(f, test, second, hit->id, NULL, 0, miss->id, NULL, 0);
    ir_build_ret(f, hit, IR_VAL_NONE);
    ir_build_ret(f, miss, IR_VAL_NONE);
    assert(ir_func_verify(f, stderr));
    assert(!ir_thread_jumps(f));
    ir_func_destroy(f);
}

int main(void)
{
    test_threads_proven_edges();
    test_threads_equal_test();
    test_call_between_blocks_keeps_test();
    test_volatile_test_is_kept();
    test_store_after_load_in_branch_block();
    puts("test_thread: OK");

    return 0;
}
