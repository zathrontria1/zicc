// Unit tests for ir_loops_optimize (loop depth, LICM, strength reduction, LFTR)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_strength_reduction_and_lftr(void)
{
    IrFunc *f = ir_func_create("loop_sr", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *hdr = ir_func_add_block(f, "hdr");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId c0 = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId init_args[2];
    IrValId iv;
    IrValId acc;
    IrValId limit;
    IrValId cmp;
    IrValId elem_ptr;
    IrValId val;
    IrValId next_acc;
    IrValId c1;
    IrValId next_iv;
    IrValId back_args[2];
    const IrInst *inst;
    int saw_scaled_ptr_add_in_body = 0;

    iv = ir_block_add_param(f, hdr, IR_I16, AS_NONE);
    acc = ir_block_add_param(f, hdr, IR_U16, AS_NONE);

    init_args[0] = c0;
    init_args[1] = ir_build_const(f, entry, IR_U16, 0)->result;
    ir_build_br(f, entry, hdr->id, init_args, 2);

    limit = ir_build_const(f, hdr, IR_I16, 10)->result;
    cmp = ir_build_cmp(f, hdr, IR_CMP_SLT, iv, limit)->result;
    ir_build_cond_br(f, hdr, cmp, body->id, NULL, 0, exit_bb->id, NULL, 0);

    elem_ptr = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, base, iv, 0, 2u, 0)->result;
    val = ir_build_load(f, body, IR_U16, AS_NONE, elem_ptr, AS_NEAR, 0, 2)->result;
    next_acc = ir_build_binary(f, body, IR_ADD, IR_U16, acc, val)->result;
    c1 = ir_build_const(f, body, IR_I16, 1)->result;
    next_iv = ir_build_binary(f, body, IR_ADD, IR_I16, iv, c1)->result;
    back_args[0] = next_iv;
    back_args[1] = next_acc;
    ir_build_br(f, body, hdr->id, back_args, 2);

    ir_build_ret(f, exit_bb, acc);

    assert(ir_func_verify(f, stderr));

    ir_loops_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // Loop depth must be 1 for hdr and body, 0 for entry and exit
    assert(entry->loop_depth == 0u);
    assert(hdr->loop_depth == 1u);
    assert(body->loop_depth == 1u);
    assert(exit_bb->loop_depth == 0u);

    // Scaled ptr_add (base + iv*2) must be replaced by incremental pointer cursor in body
    for (inst = body->first; inst; inst = inst->next) {
        if (inst->op == IR_PTR_ADD && inst->op_count == 2u) {
            saw_scaled_ptr_add_in_body = 1;
        }
    }

    assert(!saw_scaled_ptr_add_in_body);
    ir_func_destroy(f);
}

static void test_decrementing_far_strength_reduction(void)
{
    IrFunc *f = ir_func_create("loop_dec_far", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *hdr = ir_func_add_block(f, "hdr");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR24, AS_ROM, 0)->result;
    IrValId c8 = ir_build_const(f, entry, IR_U8, 8)->result;
    IrValId init_args[2];
    IrValId iv;
    IrValId acc;
    IrValId zero;
    IrValId cmp;
    IrValId idx16;
    IrValId elem_ptr;
    IrValId val;
    IrValId next_acc;
    IrValId one;
    IrValId next_iv;
    IrValId back_args[2];
    const IrInst *inst;
    int saw_scaled_ptr_add_in_body = 0;

    iv = ir_block_add_param(f, hdr, IR_U8, AS_NONE);
    acc = ir_block_add_param(f, hdr, IR_U16, AS_NONE);

    init_args[0] = c8;
    init_args[1] = ir_build_const(f, entry, IR_U16, 0)->result;
    ir_build_br(f, entry, hdr->id, init_args, 2);

    zero = ir_build_const(f, hdr, IR_U8, 0)->result;
    cmp = ir_build_cmp(f, hdr, IR_CMP_UGT, iv, zero)->result;
    ir_build_cond_br(f, hdr, cmp, body->id, NULL, 0, exit_bb->id, NULL, 0);

    idx16 = ir_build_cast(f, body, IR_ZEXT, IR_U16, AS_NONE, iv)->result;
    elem_ptr = ir_build_ptr_add(f, body, IR_PTR24, AS_ROM, base, idx16, 0, 2u, 0)->result;
    val = ir_build_load(f, body, IR_U16, AS_NONE, elem_ptr, AS_ROM, 0, 2)->result;
    next_acc = ir_build_binary(f, body, IR_ADD, IR_U16, acc, val)->result;
    one = ir_build_const(f, body, IR_U8, 1)->result;
    next_iv = ir_build_binary(f, body, IR_SUB, IR_U8, iv, one)->result;
    back_args[0] = next_iv;
    back_args[1] = next_acc;
    ir_build_br(f, body, hdr->id, back_args, 2);

    ir_build_ret(f, exit_bb, acc);

    assert(ir_func_verify(f, stderr));
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (inst = body->first; inst; inst = inst->next) {
        if (inst->op == IR_PTR_ADD && inst->op_count == 2u) {
            saw_scaled_ptr_add_in_body = 1;
        }
    }

    assert(!saw_scaled_ptr_add_in_body);
    ir_func_destroy(f);
}

static void check_signed_guard(int16_t init, int16_t bound, int16_t stride,
                               int enter_on_true, IrCmpPred predicate, IrCmpPred expected)
{
    IrFunc *f = ir_func_create("signed_count", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId first = ir_build_const(f, entry, IR_I16, (uint16_t)init)->result;
    IrValId limit = ir_build_const(f, entry, IR_I16, (uint16_t)bound)->result;
    IrValId step = ir_build_const(f, entry, IR_I16, (uint16_t)stride)->result;
    IrValId iv = ir_block_add_param(f, header, IR_I16, AS_NONE);
    IrInst *cmp = ir_build_cmp(f, header, predicate, iv, limit);
    IrValId next = ir_build_binary(f, body, IR_ADD, IR_I16, iv, step)->result;
    uint32_t bi;
    unsigned comparisons = 0;

    ir_build_br(f, entry, header->id, &first, 1);
    ir_build_cond_br(f, header, cmp->result, enter_on_true ? body->id : exit_bb->id, NULL, 0,
                     enter_on_true ? exit_bb->id : body->id, NULL, 0);
    ir_build_br(f, body, header->id, &next, 1);
    ir_build_ret(f, exit_bb, iv);

    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_CMP) {
                assert(inst->u.cmp.pred == expected);
                ++comparisons;
            }
        }
    }

    assert(comparisons > 0u);
    ir_func_destroy(f);
}

static void check_pointer_end(int16_t bound, int store_next, int expect_pointer_test)
{
    IrFunc *f = ir_func_create("strided_pointer", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId first = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId limit = ir_build_const(f, entry, IR_I16, (uint16_t)bound)->result;
    IrValId one = ir_build_const(f, entry, IR_I16, 1)->result;
    IrValId iv = ir_block_add_param(f, header, IR_I16, AS_NONE);
    IrInst *cmp = ir_build_cmp(f, header, IR_CMP_SLT, iv, limit);
    IrValId addr = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, base, iv, 1, 4u, 0)->result;
    IrValId next = ir_build_binary(f, body, IR_ADD, IR_I16, iv, one)->result;
    uint32_t bi;
    unsigned word_params = 0;
    unsigned comparisons = 0;

    ir_build_br(f, entry, header->id, &first, 1);
    ir_build_cond_br(f, header, cmp->result, body->id, NULL, 0, exit_bb->id, NULL, 0);
    ir_build_store(f, body, addr, store_next ? next : one, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_br(f, body, header->id, &next, 1);
    ir_build_ret(f, exit_bb, IR_VAL_NONE);

    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;
        uint32_t pi;

        for (pi = 0; pi < b->param_count; ++pi) {
            if (f->values[b->params[pi]].type == IR_I16) {
                ++word_params;
            }
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_CMP) {
                IrType type = f->values[inst->ops[0]].type;

                assert(type == (expect_pointer_test ? IR_PTR16 : IR_I16));
                if (expect_pointer_test) {
                    assert(inst->u.cmp.pred == IR_CMP_NE);
                } else if (inst->u.cmp.pred == IR_CMP_NE) {
                    // The byte span wraps once. The integer trip count still fits in a word
                    assert(inst->ops[1] == first);
                    assert(f->values[inst->ops[0]].def_inst->op == IR_SUB);
                } else {
                    assert(inst->u.cmp.pred == IR_CMP_ULT);
                }
                ++comparisons;
            }
        }
    }

    assert(comparisons > 0u);
    assert((word_params != 0u) == (store_next || !expect_pointer_test));
    ir_func_destroy(f);
}

static void test_rotated_reduction(void)
{
    IrFunc *f = ir_func_create("sum_products", IR_U32, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId limit = ir_build_param(f, entry, IR_I16, AS_NONE, 0)->result;
    IrValId zero = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_I16, 1)->result;
    IrValId initial = ir_build_const(f, entry, IR_U32, 11)->result;
    IrValId iv = ir_block_add_param(f, header, IR_I16, AS_NONE);
    IrValId total = ir_block_add_param(f, header, IR_U32, AS_NONE);
    IrValId cmp = ir_build_cmp(f, header, IR_CMP_SLT, iv, limit)->result;
    IrValId step = ir_build_binary(f, body, IR_ADD, IR_I16, iv, one)->result;
    IrValId add = ir_build_binary(f, body, IR_ADD, IR_U32, total, initial)->result;
    IrValId first_args[] = {zero, initial};
    IrValId back_args[] = {step, add};
    const IrInst *entry_test;
    const IrInst *latch_test;

    ir_build_br(f, entry, header->id, first_args, 2);
    ir_build_cond_br(f, header, cmp, body->id, NULL, 0, exit_bb->id, NULL, 0);
    ir_build_br(f, body, header->id, back_args, 2);
    ir_build_ret(f, exit_bb, total);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    // The zero-trip edge returns the initial sum, even for a negative bound
    assert(entry->last->op == IR_COND_BR);
    entry_test = f->values[entry->last->ops[0]].def_inst;
    assert(entry_test->u.cmp.pred == IR_CMP_SLT);
    assert(entry_test->ops[0] == zero && entry_test->ops[1] == limit);
    assert(entry->last->u.cond_br.false_args.items[0] == initial);

    // The loop checks the remaining count and sends the updated sum to the same exit
    assert(body->last->op == IR_COND_BR);
    latch_test = f->values[body->last->ops[0]].def_inst;
    assert(latch_test->u.cmp.pred == IR_CMP_NE);
    assert(f->values[latch_test->ops[0]].def_inst->op == IR_SUB);
    assert(latch_test->ops[1] == zero);
    assert(body->last->u.cond_br.false_args.items[0] == add);
    assert(entry->last->u.cond_br.false_target == body->last->u.cond_br.false_target);
    ir_func_destroy(f);
}

static void check_clipped_range(IrType type, int32_t first, int32_t end, IrCmpPred filter,
                                int32_t cut, int keep_true, int guard_effect, int expected_end)
{
    IrFunc *f = ir_func_create("clipped_range", type, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *guard = ir_func_add_block(f, "guard");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *step = ir_func_add_block(f, "step");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId init = ir_build_const(f, entry, type, (uint16_t)first)->result;
    IrValId limit = ir_build_const(f, entry, type, (uint16_t)end)->result;
    IrValId bound = ir_build_const(f, entry, type, (uint16_t)cut)->result;
    IrValId one = ir_build_const(f, entry, type, 1)->result;
    IrValId iv = ir_block_add_param(f, head, type, AS_NONE);
    IrCmpPred lt = type == IR_I16 ? IR_CMP_SLT : IR_CMP_ULT;
    IrValId test = ir_build_cmp(f, head, lt, iv, limit)->result;
    IrValId check = ir_build_cmp(f, guard, filter, iv, bound)->result;
    IrValId next = ir_build_binary(f, step, IR_ADD, type, iv, one)->result;
    uint32_t bi;
    int saw_stop = 0;
    int saw_return = 0;

    ir_build_br(f, entry, head->id, &init, 1);
    ir_build_cond_br(f, head, test, guard->id, NULL, 0, exit_bb->id, NULL, 0);

    if (guard_effect) {
        ir_build_load(f, guard, type, AS_NONE, base, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    ir_build_cond_br(f, guard, check, keep_true ? body->id : step->id, NULL, 0,
                     keep_true ? step->id : body->id, NULL, 0);
    ir_build_store(f, body, base, iv, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_br(f, body, step->id, NULL, 0);
    ir_build_br(f, step, head->id, &next, 1);
    ir_build_ret(f, exit_bb, iv);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_CMP &&
                (inst->u.cmp.pred == IR_CMP_SLT || inst->u.cmp.pred == IR_CMP_ULT)) {
                const IrInst *right = f->values[inst->ops[1]].def_inst;

                if (right && right->op == IR_CONST && right->u.imm.u64 == (uint16_t)expected_end) {
                    saw_stop = 1;
                }
            }

            if (inst->op == IR_RET) {
                const IrInst *returned = f->values[inst->ops[0]].def_inst;

                if (expected_end != end) {
                    assert(returned && returned->op == IR_CONST && returned->u.imm.u64 == (uint16_t)end);
                }

                saw_return = 1;
            }
        }
    }

    assert(saw_stop && saw_return);
    ir_func_destroy(f);
}

static void check_inward_loop(int live_right, int read_in_body)
{
    IrFunc *f = ir_func_create("inward", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId bound = ir_build_param(f, entry, IR_I16, AS_NONE, 0)->result;
    IrValId zero = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_I16, 1)->result;
    IrValId left = ir_block_add_param(f, head, IR_I16, AS_NONE);
    IrValId right = ir_block_add_param(f, head, IR_I16, AS_NONE);
    IrValId test = ir_build_cmp(f, head, IR_CMP_SLT, left, right)->result;
    IrValId initial[] = {zero, bound};
    IrValId updates[2];
    const IrInst *latch_test;

    if (read_in_body) {
        IrValId address = ir_build_const(f, body, IR_PTR16, 0x1000)->result;

        ir_build_store(f, body, address, right, AS_NEAR, IR_MEM_VOLATILE, 2);
    }

    updates[0] = ir_build_binary(f, body, IR_ADD, IR_I16, left, one)->result;
    updates[1] = ir_build_binary(f, body, IR_SUB, IR_I16, right, one)->result;
    ir_build_br(f, entry, head->id, initial, 2u);
    ir_build_cond_br(f, head, test, body->id, NULL, 0, exit_bb->id, NULL, 0);
    ir_build_br(f, body, head->id, updates, 2u);
    ir_build_ret(f, exit_bb, live_right ? right : zero);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    latch_test = f->values[body->last->ops[0]].def_inst;
    assert(latch_test->u.cmp.pred == (read_in_body ? IR_CMP_SLT : IR_CMP_NE));
    ir_func_destroy(f);
}

static void check_exit_count(int initial, int stride, int use_count, IrOp update)
{
    IrFunc *f = ir_func_create("exit_count", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId start = ir_build_const(f, entry, IR_U16, (uint16_t)initial)->result;
    IrValId ptr = ir_block_add_param(f, head, IR_PTR16, AS_NEAR);
    IrValId n = ir_block_add_param(f, head, IR_U16, AS_NONE);
    IrValId value = ir_build_load(f, head, IR_U8, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 1)->result;
    IrValId flag = ir_build_unary(f, head, IR_BOOL, IR_I1, value)->result;
    IrValId incoming[] = {base, start};
    IrValId next[2];

    ir_build_br(f, entry, head->id, incoming, 2);
    ir_build_cond_br(f, head, flag, body->id, NULL, 0, exit->id, NULL, 0);

    if (use_count) {
        ir_build_store(f, body, ptr, n, AS_NEAR, IR_MEM_VOLATILE, 2);
    }

    next[0] = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, ptr, IR_VAL_NONE, stride, 1, 0)->result;
    next[1] = ir_build_binary(f, body, update, IR_U16, n, one)->result;
    ir_build_br(f, body, head->id, next, 2);
    ir_build_ret(f, exit, n);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if ((stride == 1 || stride == -1) && !use_count) {
        const IrInst *result = f->values[exit->last->ops[0]].def_inst;

        if (initial || update == IR_SUB) {
            assert(result && result->op == update && result->ops[0] == start);
            result = f->values[result->ops[1]].def_inst;
        }

        assert(result && result->op == IR_SUB);
        assert(f->values[result->ops[0]].def_inst->op == IR_PTR_TO_INT);
        assert(f->values[result->ops[1]].def_inst->op == IR_PTR_TO_INT);
        assert(f->values[result->ops[0]].def_inst->ops[0] == (stride > 0 ? ptr : base));
        assert(f->values[result->ops[1]].def_inst->ops[0] == (stride > 0 ? base : ptr));
    } else {
        assert(exit->last->ops[0] == n);
    }

    ir_func_destroy(f);
}

static void check_shared_far_stream(int step, int observe_exit, int observe_body)
{
    IrFunc *f = ir_func_create("streams", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId incoming[2], next[2], cursor[2], value[2], equal;
    IrSlotId slot = ir_func_add_slot(f, "out", 4u, 2u, IR_PTR24, AS_FAR);
    IrInst *observation = NULL;
    IrValId index = IR_VAL_NONE;
    unsigned expected = 1u + (step == 1 && !observe_body);
    unsigned banks = 0;
    unsigned loads = 0;
    uint32_t i;

    for (i = 0; i < 2; ++i) {
        incoming[i] = ir_build_param(f, entry, IR_PTR24, AS_FAR, i)->result;
        cursor[i] = ir_block_add_param(f, head, IR_PTR24, AS_FAR);
        value[i] = ir_build_load(f, head, IR_U8, AS_NONE, cursor[i], AS_FAR,
                                 IR_MEM_VOLATILE, 1u)->result;
        next[i] = ir_build_ptr_add(f, body, IR_PTR24, AS_FAR, cursor[i], IR_VAL_NONE,
                                   i ? step : 1, 1u, 0)->result;
    }

    ir_build_br(f, entry, head->id, incoming, 2u);
    equal = ir_build_cmp(f, head, IR_CMP_EQ, value[0], value[1])->result;
    ir_build_cond_br(f, head, equal, body->id, NULL, 0, exit_bb->id, NULL, 0);
    if (observe_body) {
        observation = ir_build_slot_store(f, body, slot, 0, cursor[1], IR_MEM_VOLATILE);
    }

    ir_build_br(f, body, head->id, next, 2u);

    if (observe_exit) {
        observation = ir_build_slot_store(f, exit_bb, slot, 0, cursor[1], IR_MEM_VOLATILE);
    }

    ir_build_ret(f, exit_bb, value[0]);
    assert(ir_func_verify(f, stderr));
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (i = 0; i < f->block_count; ++i) {
        const IrInst *inst;

        for (inst = f->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_PTR_ADD && inst->u.ptr_add.imm_offset == 65536) {
                ++banks;
            }

            if (inst->op == IR_LOAD) {
                const IrInst *address = f->values[inst->ops[0]].def_inst;

                assert(inst->u.mem.flags & IR_MEM_VOLATILE);

                if (address && address->op == IR_PTR_ADD && address->op_count == 2u) {
                    assert(f->values[address->ops[1]].type == IR_U16);
                    if (index == IR_VAL_NONE) {
                        index = address->ops[1];
                    }

                    assert(address->ops[1] == index);
                    ++loads;
                }
            }
        }
    }

    assert(banks == expected);
    assert(loads == expected);

    if (observe_exit && step == 1) {
        const IrInst *address = f->values[observation->ops[0]].def_inst;

        assert(address && address->op == IR_PTR_ADD && address->type == IR_PTR24);
        assert(address->block_id == exit_bb->id && address->ops[0] == cursor[1] && address->ops[1] == index);
    } else if (observation) {
        assert(observation->ops[0] == cursor[1]);
    }

    ir_func_destroy(f);
}

static void check_descending_addresses(int32_t start, uint32_t scale, int pointer_guard)
{
    IrFunc *f = ir_func_create("descending_addresses", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId first = start < 0 ? ir_build_param(f, entry, IR_I16, AS_NONE, 1)->result :
                               ir_build_const(f, entry, IR_I16, (uint16_t)start)->result;
    IrValId zero = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_I16, 1)->result;
    IrValId iv = ir_block_add_param(f, head, IR_I16, AS_NONE);
    IrValId test = ir_build_cmp(f, head, IR_CMP_SGT, iv, zero)->result;
    IrValId next = ir_build_binary(f, body, IR_SUB, IR_I16, iv, one)->result;
    IrValId addr = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, base, iv, 0, scale, 0)->result;
    IrValId prior = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, base, next, 0, scale, 0)->result;
    IrInst *read = ir_build_load(f, body, IR_U8, AS_NONE, addr, AS_NEAR, IR_MEM_VOLATILE, 1u);
    IrInst *read_prior = ir_build_load(f, body, IR_U8, AS_NONE, prior, AS_NEAR, IR_MEM_VOLATILE, 1u);
    IrValId end = ir_build_ptr_add(f, exit_bb, IR_PTR16, AS_NEAR, base, iv, 0, scale, 0)->result;
    IrInst *last = ir_build_load(f, exit_bb, IR_U8, AS_NONE, end, AS_NEAR, IR_MEM_VOLATILE, 1u);
    const IrInst *address;
    const IrInst *guard;

    ir_build_br(f, entry, head->id, &first, 1u);
    ir_build_cond_br(f, head, test, body->id, NULL, 0, exit_bb->id, NULL, 0);
    ir_build_br(f, body, head->id, &next, 1u);
    ir_build_ret(f, exit_bb, IR_VAL_NONE);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    address = f->values[read_prior->ops[0]].def_inst;
    assert(address && address->op == IR_PTR_ADD && address->op_count == 1u);
    assert(address->ops[0] == read->ops[0] && address->u.ptr_add.imm_offset == -(int32_t)scale);
    assert(f->values[last->ops[0]].is_param);
    guard = f->values[body->last->ops[0]].def_inst;
    assert((f->values[guard->ops[0]].type == IR_PTR16) == pointer_guard);
    ir_func_destroy(f);
}

static void test_table_exit_guard(void)
{
    IrFunc *f = ir_func_create("table_guard", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrSlotId table = ir_func_add_slot(f, "table", 4, 2, IR_VOID, AS_NONE);
    IrSlotId data = ir_func_add_slot(f, "data", 4, 2, IR_VOID, AS_NONE);
    IrValId zero = ir_build_const(f, entry, IR_I16, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_I16, 1)->result;
    IrValId two = ir_build_const(f, entry, IR_I16, 2)->result;
    IrValId table_addr = ir_build_slot_addr(f, entry, table, 0)->result;
    IrValId data_addr = ir_build_slot_addr(f, entry, data, 0)->result;
    IrValId iv = ir_block_add_param(f, header, IR_I16, AS_NONE);
    IrValId test = ir_build_cmp(f, header, IR_CMP_SLT, iv, two)->result;
    IrValId target = ir_build_ptr_add(f, body, IR_PTR16, AS_STACK, table_addr, iv, 0, 2, 0)->result;
    IrValId element = ir_build_ptr_add(f, body, IR_PTR16, AS_STACK, data_addr, iv, 0, 2, 0)->result;
    IrValId next;
    IrValId slot, loaded;
    unsigned returns = 0;

    ir_build_br(f, entry, header->id, &zero, 1);
    ir_build_cond_br(f, header, test, body->id, NULL, 0, exit->id, NULL, 0);
    ir_build_store(f, body, target, element, AS_STACK, 0, 2);
    next = ir_build_binary(f, body, IR_ADD, IR_I16, iv, one)->result;
    ir_build_br(f, body, header->id, &next, 1);
    slot = ir_build_slot_addr(f, exit, table, 2)->result;
    loaded = ir_build_load(f, exit, IR_PTR16, AS_NEAR, slot, AS_STACK, 0, 2)->result;
    ir_build_store(f, exit, loaded, two, AS_NEAR, 0, 2);
    ir_build_ret(f, exit, test);
    ir_loops_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrInst *ret = f->blocks[i]->last;

        if (ret && ret->op == IR_RET) {
            const IrInst *flag = f->values[ret->ops[0]].def_inst;

            assert(flag && flag->op == IR_CONST && flag->u.imm.u64 == 0u);
            ++returns;
        }
    }

    assert(returns == 1u);
    ir_func_destroy(f);
}

static void check_wrapping_near_cursor(int changing_limit, int narrow_range, int volatile_access)
{
    IrFunc *f = ir_func_create("near_cursor", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *header = ir_func_add_block(f, "header");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId base = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "bytes", 0, -1)->result;
    IrValId limit = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId start = ir_build_const(f, entry, IR_U16, 4u)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1u)->result;
    IrValId iv = ir_block_add_param(f, header, IR_U16, AS_NONE);
    IrValId condition;
    IrValId next;
    IrValId address;
    IrInst *access;
    static Parser parser;

    ir_build_br(f, entry, header->id, &start, 1u);

    if (changing_limit) {
        limit = ir_build_load(f, header, IR_U16, AS_NONE, base, AS_NEAR, IR_MEM_VOLATILE, 2u)->result;
    }

    if (narrow_range) {
        f->values[base].known.valid = 1;
        f->values[base].known.umax = 8191;
        f->values[limit].known.valid = 1;
        f->values[limit].known.umax = 1024;
    }

    condition = ir_build_cmp(f, header, IR_CMP_ULT, iv, limit)->result;
    ir_build_cond_br(f, header, condition, body->id, NULL, 0, exit_bb->id, NULL, 0);
    address = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, base, iv, 0, 1u, 0)->result;
    access = ir_build_store(f, body, address, iv, AS_NEAR, volatile_access ? IR_MEM_VOLATILE : 0, 2u);
    next = ir_build_binary(f, body, IR_ADD, IR_U16, iv, one)->result;
    ir_build_br(f, body, header->id, &next, 1u);
    ir_build_ret(f, exit_bb, IR_VAL_NONE);
    parser.no_index_elimination = 1;
    parser.no_loop_unroll = 1;
    assert(ir_func_verify(f, stderr));
    ir_loops_optimize(f, &parser);
    assert(ir_func_verify(f, stderr));
    assert((access->ops[0] != address) == (!changing_limit && !narrow_range));
    assert(!!(access->u.mem.flags & IR_MEM_VOLATILE) == volatile_access);
    ir_func_destroy(f);
}


static void check_carried_fields(int offset, unsigned flags, int disabled)
{
    Symbol object = {0};
    static Parser parser;
    IrFunc *f = ir_func_create("carry_fields", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *body = ir_func_add_block(f, "loop");
    IrBlock *exit = ir_func_add_block(f, "done");
    IrValId ptr[2], next[2];
    IrInst *load[2], *store[2];
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId done = ir_build_const(f, entry, IR_U16, 4)->result;
    IrValId cmp;
    int carried = offset == 2 && !flags && !disabled;

    ptr[0] = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, &object, NULL, "state", 0, -1)->result;
    ptr[1] = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, &object, NULL, "state", offset, -1)->result;
    ir_build_br(f, entry, body->id, NULL, 0);

    for (unsigned i = 0; i < 2u; ++i) {
        load[i] = ir_build_load(f, body, IR_U16, AS_NONE, ptr[i], AS_NEAR, flags, 2u);
        next[i] = ir_build_binary(f, body, i ? IR_ADD : IR_LSHR, IR_U16, load[i]->result, one)->result;
        store[i] = ir_build_store(f, body, ptr[i], next[i], AS_NEAR, flags, 2u);
    }

    cmp = ir_build_cmp(f, body, IR_CMP_NE, next[1], done)->result;
    ir_build_cond_br(f, body, cmp, body->id, NULL, 0, exit->id, NULL, 0);
    ir_build_ret(f, exit, next[0]);
    parser.no_register_loops = disabled;
    assert(ir_func_verify(f, stderr));
    ir_loops_optimize(f, &parser);
    assert(ir_func_verify(f, stderr));

    for (unsigned i = 0; i < 2u; ++i) {
        assert(load[i]->block_id == (carried ? entry->id : body->id));
        assert(store[i]->block_id == (carried ? exit->id : body->id));
    }

    ir_func_destroy(f);
}

static void check_short_reads(int pointer, int start, int step, int stop,
                              IrCmpPred pred, IrType compare_type, int reverse_test, unsigned trips)
{
    IrFunc *f = ir_func_create("short_reads", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *body = ir_func_add_block(f, "loop");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR24, AS_FAR, 0)->result;
    IrValId initial, end, iv, ptr, next, read, cmp, left, right;
    unsigned loads = 0;

    if (pointer) {
        initial = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, base, IR_VAL_NONE, start, 1, 0)->result;
        end = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, base, IR_VAL_NONE, stop, 1, 0)->result;
        iv = ir_block_add_param(f, body, IR_PTR24, AS_FAR);
        ptr = iv;
        next = ir_build_ptr_add(f, body, IR_PTR24, AS_FAR, iv, IR_VAL_NONE, step, 1, 0)->result;
        left = ir_build_unary(f, body, IR_PTR_TO_INT, compare_type, next)->result;
        right = ir_build_unary(f, entry, IR_PTR_TO_INT, compare_type, end)->result;
    } else {
        IrValId stride = ir_build_const(f, entry, IR_U16, (uint16_t)step)->result;

        initial = ir_build_const(f, entry, IR_U16, (uint16_t)start)->result;
        right = ir_build_const(f, entry, IR_U16, (uint16_t)stop)->result;
        iv = ir_block_add_param(f, body, IR_U16, AS_NONE);
        ptr = ir_build_ptr_add(f, body, IR_PTR24, AS_FAR, base, iv, 0, 1, 0)->result;
        next = ir_build_binary(f, body, IR_ADD, IR_U16, iv, stride)->result;
        left = next;
    }

    ir_build_br(f, entry, body->id, &initial, 1u);
    read = ir_build_load(f, body, IR_U16, AS_NONE, ptr, AS_FAR, IR_MEM_VOLATILE, 2u)->result;
    cmp = ir_build_cmp(f, body, pred, reverse_test ? right : left, reverse_test ? left : right)->result;
    ir_build_cond_br(f, body, cmp, body->id, &next, 1u, exit->id, NULL, 0);
    ir_build_ret(f, exit, read);
    assert(ir_func_verify(f, stderr));
    assert(ir_unroll_short_loops(f) == (trips != 0u));
    assert(ir_func_verify(f, stderr));

    for (uint32_t i = 0; i < f->block_count; ++i) {
        for (const IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_LOAD) {
                assert(inst->u.mem.flags & IR_MEM_VOLATILE);
                assert(inst->u.mem.access_bytes == 2u);
                ++loads;
            }
        }
    }

    assert(loads == (trips ? trips : 1u));
    ir_func_destroy(f);
}

static void check_short_pointer_fill(uint32_t flags, int32_t end_offset, int unrolled)
{
    IrFunc *f = ir_func_create("short_pointer_fill", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *body = ir_func_add_block(f, "loop");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId value = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId first = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, IR_VAL_NONE, -4, 1u, 0)->result;
    IrValId end = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, IR_VAL_NONE, end_offset, 1u, 0)->result;
    IrValId cursor = ir_block_add_param(f, body, IR_PTR16, AS_NEAR);
    IrValId next, cmp;
    unsigned stores = 0;

    ir_build_br(f, entry, body->id, &first, 1u);
    ir_build_store(f, body, cursor, value, AS_NEAR, flags, 2u);
    next = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, cursor, IR_VAL_NONE, 2, 1u, 0)->result;
    cmp = ir_build_cmp(f, body, IR_CMP_NE, next, end)->result;
    ir_build_cond_br(f, body, cmp, body->id, &next, 1u, exit->id, NULL, 0u);
    ir_build_ret(f, exit, IR_VAL_NONE);

    assert(ir_unroll_short_loops(f) == unrolled);
    ir_cfg_simplify(f);
    assert(ir_func_verify(f, stderr));

    if (unrolled) {
        for (const IrInst *inst = entry->first; inst; inst = inst->next) {
            if (inst->op != IR_STORE) {
                continue;
            }

            assert(inst->ops[1] == value);

            if (stores == 0u) {
                assert(inst->ops[0] == first);
            } else {
                const IrInst *address = f->values[inst->ops[0]].def_inst;

                assert(address->op == IR_PTR_ADD && address->ops[0] == first);
                assert(address->u.ptr_add.imm_offset == (int32_t)(stores * 2u));
                assert(!(address->u.ptr_add.flags & IR_MEM_NOWRAP));
            }

            ++stores;
        }

        assert(stores == 5u);
    }

    ir_func_destroy(f);
}

int main(void)
{
    check_short_reads(0, 65534, 1, 1, IR_CMP_NE, IR_U16, 0, 3);
    check_short_reads(0, 2, -1, -2, IR_CMP_SLT, IR_U16, 1, 4);
    check_short_reads(0, 0, 1, 5, IR_CMP_ULT, IR_U16, 0, 5); // the general unroller takes up to 10 memory trips
    check_short_reads(0, 4, 0, 8, IR_CMP_NE, IR_U16, 0, 0);
    check_short_reads(0, 4, 1, 5, IR_CMP_NE, IR_U16, 0, 1);
    check_short_reads(1, 0xFFFFFE, 1, 1, IR_CMP_NE, IR_U32, 0, 3);
    check_short_reads(1, 1, -1, 0xFFFFFF, IR_CMP_NE, IR_U32, 1, 2);
    check_short_reads(1, 0, 1, 0x10003, IR_CMP_NE, IR_U16, 0, 0);
    check_short_reads(1, 0, 1, 3, IR_CMP_ULT, IR_U32, 0, 0);
    check_short_pointer_fill(0, 6, 1);
    check_short_pointer_fill(IR_MEM_VOLATILE, 6, 0);
    check_short_pointer_fill(0, 8, 0);
    check_carried_fields(2, 0, 0);
    check_carried_fields(1, 0, 0);
    check_carried_fields(-1, 0, 0);
    check_carried_fields(2, IR_MEM_VOLATILE, 0);
    check_carried_fields(2, IR_MEM_MMIO, 0);
    check_carried_fields(2, 0, 1);
    check_wrapping_near_cursor(0, 0, 0);
    check_wrapping_near_cursor(0, 0, 1);
    check_wrapping_near_cursor(1, 0, 0);
    check_wrapping_near_cursor(0, 1, 0);

    test_table_exit_guard();
    test_strength_reduction_and_lftr();
    test_decrementing_far_strength_reduction();
    check_signed_guard(1, 14, 1, 1, IR_CMP_SLE, IR_CMP_ULE);
    check_signed_guard(0, INT16_MAX, 1, 1, IR_CMP_SLE, IR_CMP_SLE);
    check_signed_guard(-1, 14, 1, 1, IR_CMP_SLE, IR_CMP_SLE);
    check_signed_guard(3, 128, 2, 1, IR_CMP_SLT, IR_CMP_ULT);
    check_signed_guard(0, INT16_MAX, 1, 1, IR_CMP_SLT, IR_CMP_ULT);
    check_signed_guard(0, INT16_MAX, 2, 1, IR_CMP_SLT, IR_CMP_SLT);
    check_signed_guard(-1, 128, 1, 1, IR_CMP_SLT, IR_CMP_SLT);
    check_signed_guard(0, -1, 1, 1, IR_CMP_SLT, IR_CMP_SLT);
    check_signed_guard(0, 128, -1, 1, IR_CMP_SLT, IR_CMP_SLT);
    check_signed_guard(128, 127, 1, 0, IR_CMP_SLT, IR_CMP_SLT);
    check_pointer_end(128, 0, 1);
    check_pointer_end(128, 1, 1);
    check_pointer_end(16384, 0, 0);
    test_rotated_reduction();
    check_clipped_range(IR_I16, -3, 9, IR_CMP_SLE, 5, 1, 0, 6);
    check_clipped_range(IR_I16, -3, 9, IR_CMP_SGE, 5, 0, 0, 5);
    check_clipped_range(IR_U16, 60000, 65535, IR_CMP_ULE, 65530, 1, 0, 65531);
    check_clipped_range(IR_I16, -3, 9, IR_CMP_SLE, 5, 1, 1, 9);
    check_clipped_range(IR_I16, -3, 9, IR_CMP_ULE, 5, 1, 0, 9);
    check_inward_loop(0, 0);
    check_inward_loop(1, 0);
    check_inward_loop(1, 1);
    check_exit_count(0, 1, 0, IR_ADD);
    check_exit_count(65534, -1, 0, IR_ADD);
    check_exit_count(7, -1, 0, IR_SUB);
    check_exit_count(0, 1, 0, IR_SUB);
    check_exit_count(3, 1, 0, IR_ADD);
    check_exit_count(0, 2, 0, IR_ADD);
    check_exit_count(0, 1, 1, IR_ADD);
    check_shared_far_stream(1, 0, 0);
    check_shared_far_stream(2, 0, 0);
    check_shared_far_stream(1, 1, 0);
    check_shared_far_stream(2, 1, 0);
    check_shared_far_stream(1, 0, 1);
    check_descending_addresses(32767, 2u, 1);
    check_descending_addresses(32767, 3u, 0);
    check_descending_addresses(-1, 1u, 0);
    puts("test_loops: OK");
    return 0;
}
