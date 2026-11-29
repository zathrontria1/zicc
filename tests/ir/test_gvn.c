// Unit tests for ir_gvn_optimize (CSE, algebraic identities, divmod pairing)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_cse_and_algebraic(void)
{
    IrFunc *f = ir_func_create("gvn_cse", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId a1 = ir_build_binary(f, entry, IR_ADD, IR_U16, x, y)->result;
    IrValId a2 = ir_build_binary(f, entry, IR_ADD, IR_U16, y, x)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0)->result;
    IrValId a2z = ir_build_binary(f, entry, IR_ADD, IR_U16, a2, zero)->result;
    IrValId sum = ir_build_binary(f, entry, IR_ADD, IR_U16, a1, a2z)->result;
    const IrInst *inst;
    uint32_t add_count = 0;

    ir_build_ret(f, entry, sum);

    assert(ir_func_verify(f, stderr));

    ir_gvn_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // Only 2 IR_ADD instructions should remain: a1 = x + y and sum = a1 + a1
    for (inst = entry->first; inst; inst = inst->next) {
        if (inst->op == IR_ADD) {
            ++add_count;
        }
    }

    assert(add_count == 2u);
    ir_func_destroy(f);
}

static void test_divmod_pairing(void)
{
    IrFunc *f = ir_func_create("gvn_divmod", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId q = ir_build_binary(f, entry, IR_UDIV, IR_U16, x, y)->result;
    IrValId r = ir_build_binary(f, entry, IR_UMOD, IR_U16, x, y)->result;
    IrValId sum = ir_build_binary(f, entry, IR_ADD, IR_U16, q, r)->result;
    const IrInst *inst;
    int saw_divmod_rem = 0;
    int saw_umod = 0;

    ir_build_ret(f, entry, sum);

    assert(ir_func_verify(f, stderr));

    ir_gvn_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst->op == IR_DIVMOD_REM) {
            saw_divmod_rem = 1;
        }

        if (inst->op == IR_UMOD) {
            saw_umod = 1;
        }
    }

    assert(saw_divmod_rem && !saw_umod);
    ir_func_destroy(f);
}

static void test_remainder_before_sibling_quotients(void)
{
    IrFunc *f = ir_func_create("remainder_before_branches", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *a = ir_func_add_block(f, "a");
    IrBlock *b = ir_func_add_block(f, "b");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrInst *rem = ir_build_binary(f, entry, IR_UMOD, IR_U16, x, y);
    IrValId flag = ir_build_unary(f, entry, IR_BOOL, IR_I1, rem->result)->result;
    IrValId q1, q2, sum;
    IrInst *quotient;

    ir_build_cond_br(f, entry, flag, a->id, NULL, 0, b->id, NULL, 0);
    q1 = ir_build_binary(f, a, IR_UDIV, IR_U16, x, y)->result;
    sum = ir_build_binary(f, a, IR_ADD, IR_U16, q1, rem->result)->result;
    ir_build_ret(f, a, sum);
    q2 = ir_build_binary(f, b, IR_UDIV, IR_U16, x, y)->result;
    ir_build_ret(f, b, q2);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    quotient = rem->prev;
    assert(rem->op == IR_DIVMOD_REM && quotient && quotient->op == IR_UDIV);
    assert(rem->ops[0] == quotient->result);
    assert(a->last->prev->op == IR_ADD && a->last->prev->ops[0] == quotient->result);
    assert(b->last->op == IR_RET && b->last->ops[0] == quotient->result);
    ir_func_destroy(f);
}

static void test_near_to_far_and_load_cse(void)
{
    IrFunc *f = ir_func_create("gvn_mem", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *next = ir_func_add_block(f, "next");
    IrValId near_p = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId rom_p = ir_build_param(f, entry, IR_PTR24, AS_ROM, 1)->result;
    IrValId other_p = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 2)->result;
    IrValId far_wrap = ir_build_cast(f, entry, IR_NEAR_TO_FAR, IR_PTR24, AS_FAR, near_p)->result;
    IrValId ld1 = ir_build_load(f, entry, IR_U16, AS_NONE, far_wrap, AS_FAR, IR_MEM_NONE, 2)->result;
    IrValId ld2 = ir_build_load(f, entry, IR_U16, AS_NONE, near_p, AS_NEAR, IR_MEM_NONE, 2)->result;
    IrValId r1 = ir_build_load(f, entry, IR_U16, AS_NONE, rom_p, AS_ROM, IR_MEM_NONE, 2)->result;
    IrValId s1 = ir_build_binary(f, entry, IR_ADD, IR_U16, ld1, ld2)->result;
    IrValId ld_fwd;
    IrValId r2;
    IrValId ld_after_alias;
    IrValId s2;
    IrValId s3;
    const IrInst *inst;
    uint32_t load_count = 0;
    int saw_near_to_far = 0;

    // Store to near_p forwards s1 into ld_fwd; store to other_p invalidates near_p, not AS_ROM
    ir_build_store(f, entry, near_p, s1, AS_NEAR, IR_MEM_NONE, 2);
    ld_fwd = ir_build_load(f, entry, IR_U16, AS_NONE, near_p, AS_NEAR, IR_MEM_NONE, 2)->result;
    ir_build_store(f, entry, other_p, ld_fwd, AS_NEAR, IR_MEM_NONE, 2);
    ir_build_br(f, entry, next->id, NULL, 0);

    r2 = ir_build_load(f, next, IR_U16, AS_NONE, rom_p, AS_ROM, IR_MEM_NONE, 2)->result;
    ld_after_alias = ir_build_load(f, next, IR_U16, AS_NONE, near_p, AS_NEAR, IR_MEM_NONE, 2)->result;
    s2 = ir_build_binary(f, next, IR_ADD, IR_U16, r1, r2)->result;
    s3 = ir_build_binary(f, next, IR_ADD, IR_U16, s2, ld_after_alias)->result;
    ir_build_ret(f, next, s3);

    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    // Remaining loads must be: ld1, r1, and ld_after_alias (ld2, ld_fwd, r2 eliminated)
    // far_wrap must be stripped from ld1 and DCE'd
    for (inst = entry->first; inst; inst = inst->next) {
        if (inst->op == IR_LOAD) {
            ++load_count;
        }

        if (inst->op == IR_NEAR_TO_FAR) {
            saw_near_to_far = 1;
        }
    }

    for (inst = next->first; inst; inst = inst->next) {
        if (inst->op == IR_LOAD) {
            ++load_count;
        }
    }

    assert(!saw_near_to_far);
    assert(load_count == 3u);
    ir_func_destroy(f);
}

static void test_widen_before_offset(void)
{
    IrFunc *f = ir_func_create("far_offset", IR_PTR24, AS_FAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId p = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId wide = ir_build_cast(f, entry, IR_NEAR_TO_FAR, IR_PTR24, AS_FAR, p)->result;
    IrValId next = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, wide, IR_VAL_NONE, 3, 1, 0)->result;
    const IrInst *result;

    ir_build_ret(f, entry, next);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    // At $7e:fffe the far result must carry into bank $7f
    result = f->values[entry->last->ops[0]].def_inst;
    assert(result->op == IR_PTR_ADD && result->type == IR_PTR24);
    assert(f->values[result->ops[0]].def_inst->op == IR_NEAR_TO_FAR);
    ir_func_destroy(f);
}

static void check_address_comparison(IrType type, const char *rhs_name, int32_t lhs_offset,
                                     int32_t rhs_offset, IrCmpPred predicate, int expected)
{
    IrFunc *f = ir_func_create("address_compare", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrAddrSpace space = type == IR_PTR16 ? AS_NEAR : AS_FAR;
    IrValId lhs = ir_build_sym_addr(f, entry, type, space, NULL, NULL, "table", lhs_offset, -1)->result;
    IrValId rhs = ir_build_sym_addr(f, entry, type, space, NULL, NULL, rhs_name, rhs_offset, -1)->result;
    IrValId cmp = ir_build_cmp(f, entry, predicate, lhs, rhs)->result;
    const IrInst *result;

    ir_build_ret(f, entry, cmp);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    result = f->values[entry->last->ops[0]].def_inst;

    if (expected < 0) {
        assert(result->op == IR_CMP);
    } else {
        assert(result->op == IR_CONST);
        assert(result->u.imm.u64 == (uint64_t)expected);
    }

    ir_func_destroy(f);
}

static void test_common_branch_prefix(IrOp other_op)
{
    IrFunc *f = ir_func_create("common_arms", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId address = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId flag = ir_build_load(f, entry, IR_I1, AS_NONE, address, AS_NEAR, IR_MEM_VOLATILE, 1)->result;
    IrValId a = ir_build_const(f, yes, IR_U16, 3u)->result;
    IrValId b = ir_build_const(f, no, IR_U16, 3u)->result;
    IrValId left = ir_build_binary(f, yes, IR_ADD, IR_U16, x, a)->result;
    IrValId right = ir_build_binary(f, no, other_op, IR_U16, x, b)->result;
    IrValId merged = ir_block_add_param(f, join, IR_U16, AS_NONE);
    IrInst *load = f->values[flag].def_inst;
    uint32_t bi;
    unsigned adds = 0;
    unsigned branches = 0;

    ir_build_cond_br(f, entry, flag, yes->id, NULL, 0, no->id, NULL, 0);
    ir_build_br(f, yes, join->id, &left, 1);
    ir_build_br(f, no, join->id, &right, 1);
    ir_build_ret(f, join, merged);
    ir_gvn_optimize(f, NULL);
    ir_cfg_simplify(f);
    assert(ir_func_verify(f, stderr));
    assert(f->values[flag].def_inst == load && load->block_id == entry->id);

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            adds += inst->op == IR_ADD;
            branches += inst->op == IR_COND_BR;
        }
    }

    assert(adds == 1u);
    assert(branches == (unsigned)(other_op != IR_ADD));
    ir_func_destroy(f);
}

static void check_loop_entry_calculations(void)
{
    IrFunc *f = ir_func_create("loop_entry_values", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *pre = ir_func_add_block(f, "preheader");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId count = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId flag = ir_build_param(f, entry, IR_I1, AS_NONE, 2)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrInst *initial = ir_build_binary(f, entry, IR_LSHR, IR_U16, count, one);
    IrInst *end = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, count, 0, 1, 0);
    IrValId current = ir_block_add_param(f, body, IR_U16, AS_NONE);
    IrValId next;

    ir_build_cond_br(f, entry, flag, pre->id, NULL, 0, exit->id, NULL, 0);
    ir_build_store(f, pre, base, count, AS_NEAR, IR_MEM_VOLATILE, 2);
    ir_build_br(f, pre, body->id, &initial->result, 1);
    ir_build_store(f, body, end->result, current, AS_NEAR, IR_MEM_VOLATILE, 2);
    next = ir_build_binary(f, body, IR_SUB, IR_U16, current, one)->result;
    ir_build_cond_br(f, body, flag, body->id, &next, 1, exit->id, NULL, 0);
    ir_build_ret(f, exit, IR_VAL_NONE);
    body->loop_depth = 1;
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(initial->block_id == pre->id);
    assert(end->block_id == pre->id);
    ir_func_destroy(f);
}

static void check_selected_store(int aliased_write, uint32_t load_flags, uint32_t store_flags)
{
    IrFunc *f = ir_func_create("selected_store", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *keep = ir_func_add_block(f, "keep");
    IrBlock *change = ir_func_add_block(f, "change");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId address = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId alias = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId flag = ir_build_param(f, entry, IR_I1, AS_NONE, 2)->result;
    IrValId old = ir_build_load(f, entry, IR_U16, AS_NONE, address, AS_NEAR, load_flags, 2)->result;
    IrValId replacement = ir_build_const(f, entry, IR_U16, 42)->result;
    IrValId selected = ir_block_add_param(f, join, IR_U16, AS_NONE);
    IrInst *store;

    ir_build_cond_br(f, entry, flag, keep->id, NULL, 0, change->id, NULL, 0);

    if (aliased_write) {
        ir_build_store(f, keep, alias, replacement, AS_NEAR, 0, 2);
    }

    ir_build_br(f, keep, join->id, &old, 1);
    ir_build_br(f, change, join->id, &replacement, 1);
    store = ir_build_store(f, join, address, selected, AS_NEAR, store_flags, 2);
    ir_build_ret(f, join, selected);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (aliased_write || load_flags || store_flags) {
        assert(store->block_id == join->id);
        assert(join->last->ops[0] == selected);
    } else {
        assert(store->block_id == change->id);
        assert(f->values[join->last->ops[0]].def_inst->op == IR_LOAD);
        assert(join->param_count == 0u);
    }

    ir_func_destroy(f);
}

static void check_fixed_local_elements(int escape, int overlap, uint32_t flags)
{
    IrFunc *f = ir_func_create("local_elements", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *update = ir_func_add_block(f, "update");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrSlotId slot = ir_func_add_slot(f, "words", 8, 2, IR_VOID, AS_NONE);
    IrValId address = ir_build_slot_addr(f, entry, slot, 2)->result;
    IrValId other = ir_build_slot_addr(f, entry, slot, overlap ? 3 : 2)->result;
    IrValId predicate = ir_build_param(f, entry, IR_I1, AS_NONE, 0)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId two = ir_build_const(f, entry, IR_U16, 2)->result;
    IrValId value;
    unsigned reads = 0;

    ir_build_store(f, entry, address, one, AS_STACK, 0, 2);

    if (escape) {
        IrValId saved = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "saved", 0, -1)->result;

        ir_build_store(f, entry, saved, address, AS_NEAR, 0, 2);
    }

    ir_build_cond_br(f, entry, predicate, update->id, NULL, 0, exit->id, NULL, 0);
    ir_build_store(f, update, other, two, AS_STACK, 0, 2);
    ir_build_br(f, update, exit->id, NULL, 0);
    value = ir_build_load(f, exit, IR_U16, AS_NONE, address, AS_STACK, flags, 2)->result;
    ir_build_ret(f, exit, value);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            reads += inst->op == IR_LOAD;
        }
    }

    assert(reads == (unsigned)(escape || overlap || flags));

    if (!reads) {
        assert(exit->last->op == IR_RET && f->values[exit->last->ops[0]].is_param);
    }

    ir_func_destroy(f);
}

static void check_local_store(int32_t offset, uint32_t flags, int escape, int parameter, int keep_store)
{
    IrFunc *f = ir_func_create("local_store", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "local", 8, 2, IR_VOID, AS_NONE);
    IrValId addr = ir_build_slot_addr(f, entry, slot, offset)->result;
    IrValId value = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrInst *local_store = ir_build_store(f, entry, addr, value, AS_STACK, flags, 2);
    const IrInst *inst;
    int found = 0;

    f->slots[slot].is_param = (uint8_t)parameter;

    if (escape) {
        IrValId saved = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "saved", 0, -1)->result;

        ir_build_store(f, entry, saved, addr, AS_NEAR, 0, 2);
    }

    ir_build_ret(f, entry, IR_VAL_NONE);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst == local_store) {
            found = 1;
        }
    }

    assert(found == keep_store);
    ir_func_destroy(f);
}

static void test_slot_read_between_pointer_stores(void)
{
    IrFunc *f = ir_func_create("slot_between_stores", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "word", 2u, 2u, IR_U16, AS_NONE);
    IrValId ptr = ir_build_slot_addr(f, entry, slot, 0)->result;
    IrValId first = ir_build_const(f, entry, IR_U16, 19)->result;
    IrValId second = ir_build_const(f, entry, IR_U16, 41)->result;
    IrInst *store = ir_build_store(f, entry, ptr, first, AS_STACK, 0, 2);
    IrValId before = ir_build_slot_load(f, entry, IR_U16, AS_NONE, slot, 0, 0)->result;
    IrValId after;
    IrValId diff;
    IrInst *inst;
    int kept = 0;

    ir_build_store(f, entry, ptr, second, AS_STACK, 0, 2);
    after = ir_build_slot_load(f, entry, IR_U16, AS_NONE, slot, 0, 0)->result;
    diff = ir_build_binary(f, entry, IR_SUB, IR_U16, after, before)->result;
    ir_build_ret(f, entry, diff);
    ir_gvn_optimize(f, NULL);

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst == store) {
            kept = 1;
        }
    }

    assert(kept);
    assert(ir_func_verify(f, stderr));
    ir_func_destroy(f);
}

static void check_word_byte_read(int high, unsigned word_flags, unsigned byte_flags, int nowrap, int clobber)
{
    IrFunc *f = ir_func_create("word_byte_read", IR_U16, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrValId p = ir_build_param(f, b, IR_PTR16, AS_NEAR, 0u)->result;
    IrValId q = ir_build_param(f, b, IR_PTR16, AS_NEAR, 1u)->result;
    IrValId word = ir_build_load(f, b, IR_U16, AS_NONE, p, AS_NEAR, word_flags, 2u)->result;
    IrValId addr = p;
    IrValId byte, widened, sum;
    const IrInst *inst;
    unsigned reads = 0;

    if (high) {
        addr = ir_build_ptr_add(f, b, IR_PTR16, AS_NEAR, p, IR_VAL_NONE, 1, 1u,
                                nowrap ? IR_MEM_NOWRAP : 0)->result;
    }

    if (clobber) {
        ir_build_store(f, b, q, word, AS_NEAR, 0u, 2u);
    }

    byte = ir_build_load(f, b, IR_U8, AS_NONE, addr, AS_NEAR, byte_flags, 1u)->result;
    widened = ir_build_cast(f, b, IR_ZEXT, IR_U16, AS_NONE, byte)->result;
    sum = ir_build_binary(f, b, IR_ADD, IR_U16, word, widened)->result;
    ir_build_ret(f, b, sum);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (inst = b->first; inst; inst = inst->next) {
        if (inst->op == IR_LOAD) {
            ++reads;
        }
    }

    assert(reads == (clobber || word_flags || byte_flags || (high && !nowrap) ? 2u : 1u));
    ir_func_destroy(f);
}

static void check_local_word_bytes(unsigned flags, int replace_high)
{
    IrFunc *f = ir_func_create("local_word_bytes", IR_U16, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrSlotId slot = ir_func_add_slot(f, "pair", 2u, 1u, IR_VOID, AS_NONE);
    IrValId low = ir_build_slot_addr(f, b, slot, 0)->result;
    IrValId high = ir_build_slot_addr(f, b, slot, 1)->result;
    IrValId a = ir_build_const(f, b, IR_I8, 0x80u)->result;
    IrValId c = ir_build_const(f, b, IR_I8, 0x7fu)->result;
    IrValId read;
    const IrInst *result;

    ir_build_store(f, b, low, a, AS_STACK, 0, 1u);
    ir_build_store(f, b, high, c, AS_STACK, 0, 1u);

    if (replace_high) {
        ir_build_store(f, b, high, a, AS_STACK, 0, 1u);
    }

    read = ir_build_load(f, b, IR_U16, AS_NONE, low, AS_STACK, flags, 2u)->result;
    ir_build_ret(f, b, read);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    result = f->values[b->last->ops[0]].def_inst;

    if (flags) {
        assert(result->op == IR_LOAD && result->u.mem.flags == flags);
    } else {
        assert(result->op == IR_CONST && result->u.imm.u64 == (replace_high ? 0x8080u : 0x7f80u));
    }

    ir_func_destroy(f);
}

static void check_shared_word_comparison(IrCmpPred pred, unsigned count, int keep_bytes)
{
    IrFunc *f = ir_func_create("shared_word_cmp", IR_I1, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, b, IR_U16, AS_NONE, 0u)->result;
    IrValId y = ir_build_param(f, b, IR_U16, AS_NONE, 1u)->result;
    IrValId dst = ir_build_param(f, b, IR_PTR16, AS_NEAR, 2u)->result;
    IrValId eight = ir_build_const(f, b, IR_U16, 8u)->result;
    IrValId second = ir_build_const(f, b, IR_U16, count)->result;
    IrValId left = ir_build_binary(f, b, IR_LSHR, IR_U16, x, eight)->result;
    IrValId right = ir_build_binary(f, b, IR_LSHR, IR_U16, y, second)->result;
    IrInst *cmp;
    const IrInst *operand;
    int projected = !keep_bytes && count == 8u && (pred == IR_CMP_EQ || pred == IR_CMP_NE);

    ir_build_store(f, b, dst, x, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_store(f, b, dst, y, AS_NEAR, IR_MEM_VOLATILE, 2u);

    if (keep_bytes) {
        ir_build_store(f, b, dst, left, AS_NEAR, IR_MEM_VOLATILE, 2u);
        ir_build_store(f, b, dst, right, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    cmp = ir_build_cmp(f, b, pred, left, right);
    ir_build_ret(f, b, cmp->result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    operand = f->values[cmp->ops[0]].def_inst;
    assert((operand && operand->op == IR_AND && f->values[operand->ops[0]].def_inst->op == IR_XOR) == projected);
    ir_func_destroy(f);
}

static void check_repeated_condition(int inverted, int extra_entry, int side_effect)
{
    IrFunc *f = ir_func_create("repeated_condition", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *guard = ir_func_add_block(f, "guard");
    IrBlock *other = ir_func_add_block(f, "other");
    IrBlock *rhs = ir_func_add_block(f, "rhs");
    IrBlock *join = ir_func_add_block(f, "join");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrBlock *bail = ir_func_add_block(f, "bail");
    IrValId enter = ir_build_param(f, entry, IR_I1, AS_NONE, 0u)->result;
    IrValId p = ir_build_param(f, entry, IR_I1, AS_NONE, 1u)->result;
    IrValId q = ir_build_param(f, entry, IR_I1, AS_NONE, 2u)->result;
    IrValId route = ir_build_param(f, entry, IR_I1, AS_NONE, 4u)->result;
    IrValId out = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 3u)->result;
    IrValId t = ir_build_const(f, entry, IR_U16, 3u)->result;
    IrValId n = ir_build_const(f, entry, IR_U16, 5u)->result;
    IrValId y = ir_block_add_param(f, yes, IR_U16, AS_NONE);
    IrValId z = ir_block_add_param(f, no, IR_U16, AS_NONE);
    IrInst *first;
    IrInst *second;

    ir_build_cond_br(f, entry, enter, guard->id, NULL, 0u, other->id, NULL, 0u);
    first = ir_build_cond_br(f, guard, p, inverted ? rhs->id : join->id, NULL, 0u,
                            inverted ? join->id : rhs->id, NULL, 0u);
    ir_build_cond_br(f, other, route, extra_entry ? rhs->id : yes->id, extra_entry ? NULL : &n,
                     extra_entry ? 0u : 1u, no->id, &t, 1u);
    second = ir_build_cond_br(f, rhs, q, join->id, NULL, 0u, bail->id, NULL, 0u);

    if (side_effect) {
        ir_build_store(f, join, out, t, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    ir_build_cond_br(f, join, p, yes->id, &t, 1u, no->id, &n, 1u);
    ir_build_ret(f, yes, y);
    ir_build_ret(f, no, z);
    ir_build_ret(f, bail, t);
    ir_func_rebuild_cfg(f);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert((inverted ? first->u.cond_br.false_target : first->u.cond_br.true_target) ==
           (side_effect ? join->id : (inverted ? no->id : yes->id)));
    assert(second->u.cond_br.true_target ==
           (side_effect || extra_entry ? join->id : (inverted ? yes->id : no->id)));

    if (!side_effect && !extra_entry) {
        const IrValList *args = inverted ? &first->u.cond_br.false_args : &first->u.cond_br.true_args;

        assert(args->count == 1u && args->items[0] == (inverted ? n : t));
        assert(second->u.cond_br.true_args.count == 1u);
        assert(second->u.cond_br.true_args.items[0] == (inverted ? t : n));
    }

    ir_func_destroy(f);
}

static void check_high_byte_comparison(int two_words)
{
    IrFunc *f = ir_func_create("high_byte_cmp", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId lhs = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrType rhs_type = two_words ? IR_U16 : IR_U8;
    IrValId rhs = ir_build_param(f, entry, rhs_type, AS_NONE, 1)->result;
    IrValId dst = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 2)->result;
    IrValId eight = ir_build_const(f, entry, IR_U16, 8)->result;
    IrValId left = ir_build_binary(f, entry, IR_LSHR, IR_U16, lhs, eight)->result;
    IrValId right;
    IrInst *cmp;
    uint32_t capacity;

    if (two_words) {
        right = ir_build_binary(f, entry, IR_LSHR, IR_U16, rhs, eight)->result;
        ir_build_store(f, entry, dst, right, AS_NEAR, IR_MEM_VOLATILE, 2u);
    } else {
        right = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, rhs)->result;
    }

    ir_build_store(f, entry, dst, left, AS_NEAR, IR_MEM_VOLATILE, 2u);
    cmp = ir_build_cmp(f, entry, IR_CMP_NE, left, right);
    capacity = f->value_cap;

    // The inserted byte truncation must grow the table before reading the other operand
    while (!two_words && f->value_count < capacity) {
        ir_build_undef(f, entry, IR_U16, AS_NONE);
    }

    ir_build_ret(f, entry, cmp->result);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (two_words) {
        assert(cmp->ops[0] == left && cmp->ops[1] == right);
    } else {
        assert(f->value_cap > capacity);
        assert(f->values[cmp->ops[0]].type == IR_U8 && cmp->ops[1] == rhs);
    }

    ir_func_destroy(f);
}

static void check_word_interval(int observe_rhs, int mixed_order)
{
    IrFunc *f = ir_func_create("word_interval", IR_I1, AS_NONE);
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *rhs = ir_func_add_block(f, "rhs");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId arg = ir_build_param(f, head, IR_I16, AS_NONE, 0)->result;
    IrValId low = ir_build_const(f, head, IR_I16, 0xfffbu)->result;
    IrValId test = ir_build_cmp(f, head, IR_CMP_SLE, low, arg)->result;
    IrValId zero = ir_build_const(f, head, IR_I1, 0)->result;
    IrValId high = ir_build_const(f, rhs, IR_I16, 9)->result;
    IrValId result = ir_block_add_param(f, join, IR_I1, AS_NONE);
    IrCmpPred upper = mixed_order ? IR_CMP_ULT : IR_CMP_SLT;
    IrInst *second;

    ir_build_cond_br(f, head, test, rhs->id, NULL, 0, join->id, &zero, 1);

    if (observe_rhs) {
        IrValId ptr = ir_build_sym_addr(f, rhs, IR_PTR16, AS_NEAR, NULL, NULL, "out", 0, -1)->result;

        ir_build_store(f, rhs, ptr, arg, AS_NEAR, IR_MEM_VOLATILE, 2);
    }

    second = ir_build_cmp(f, rhs, upper, arg, high);
    ir_build_br(f, rhs, join->id, &second->result, 1);
    ir_build_ret(f, join, result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (observe_rhs || mixed_order) {
        assert(head->last->op == IR_COND_BR);
    } else {
        assert(head->last->op == IR_BR);
        assert(second->u.cmp.pred == IR_CMP_ULT);
        assert(f->values[second->ops[1]].def_inst->u.imm.u64 == 14);
    }

    ir_func_destroy(f);
}

static void check_sentinel_pair(IrType type, IrCmpPred comparison, unsigned first_value,
                                unsigned second_value, int different_args, int side_effect,
                                IrCmpPred expected)
{
    IrFunc *f = ir_func_create("sentinel_pair", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *middle = ir_func_add_block(f, "middle");
    IrBlock *matched = ir_func_add_block(f, "matched");
    IrBlock *other = ir_func_add_block(f, "other");
    IrValId input = ir_build_param(f, entry, type, AS_NONE, 0)->result;
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId first = ir_build_const(f, entry, type, first_value)->result;
    IrValId value = ir_build_const(f, entry, IR_U16, 5)->result;
    IrValId alternative = ir_build_const(f, entry, IR_U16, 9)->result;
    IrValId result = ir_block_add_param(f, matched, IR_U16, AS_NONE);
    IrInst *cmp = ir_build_cmp(f, entry, comparison, input, first);
    IrValId second = ir_build_const(f, middle, type, second_value)->result;
    IrValId next;
    IrValId arg = different_args ? alternative : value;

    if (side_effect) {
        ir_build_store(f, middle, ptr, value, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    next = ir_build_cmp(f, middle, comparison, input, second)->result;

    if (comparison == IR_CMP_EQ) {
        ir_build_cond_br(f, entry, cmp->result, matched->id, &value, 1u, middle->id, NULL, 0u);
        ir_build_cond_br(f, middle, next, matched->id, &arg, 1u, other->id, NULL, 0u);
    } else {
        ir_build_cond_br(f, entry, cmp->result, middle->id, NULL, 0u, matched->id, &value, 1u);
        ir_build_cond_br(f, middle, next, other->id, NULL, 0u, matched->id, &arg, 1u);
    }

    ir_build_ret(f, matched, result);
    ir_build_ret(f, other, alternative);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(cmp->op == IR_CMP && cmp->u.cmp.pred == expected);
    ir_func_destroy(f);
}



static void check_wrapped_field(int32_t offset, int nowrap, int shared, int bounded)
{
    IrFunc *f = ir_func_create("near_field", IR_PTR16, AS_NEAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId array = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, NULL, NULL, "positions", 0, -1)->result;
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId base = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, array, index, 0, 1u, 0)->result;
    IrInst *field;

    ir_build_store(f, entry, base, index, AS_NEAR, IR_MEM_VOLATILE, 2u);

    if (shared) {
        ir_build_load(f, entry, IR_U16, AS_NONE, base, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    if (bounded) {
        f->values[array].known.valid = 1;
        f->values[array].known.umax = 0x2000;
        f->values[index].known.valid = 1;
        f->values[index].known.umax = 0x100;
    }

    field = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, array, index, offset, 1u, nowrap ? IR_MEM_NOWRAP : 0);
    ir_build_ret(f, entry, field->result);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (shared && !bounded && !nowrap) {
        assert(field->op_count == 1u && field->ops[0] == base && field->u.ptr_add.imm_offset == offset);
    } else {
        assert(field->op_count == 2u && field->ops[0] == array && field->ops[1] == index);
    }

    ir_func_destroy(f);
}

static void check_field_after_wrapping_step(int nowrap)
{
    IrFunc *f = ir_func_create("field_after_wrapping_step", IR_PTR16, AS_NEAR);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *read = ir_func_add_block(f, "read");
    IrBlock *skip = ir_func_add_block(f, "skip");
    IrValId base = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId flag = ir_build_param(f, entry, IR_I1, AS_NONE, 1)->result;
    IrValId next = ir_build_ptr_add(f, entry, IR_PTR16, AS_NEAR, base, IR_VAL_NONE, 4, 1u, 0)->result;
    IrInst *field;

    ir_build_cond_br(f, entry, flag, read->id, NULL, 0, skip->id, NULL, 0);
    ir_build_ret(f, skip, next);
    ir_build_load(f, read, IR_U16, AS_NONE, next, AS_NEAR, IR_MEM_VOLATILE, 2u);
    field = ir_build_ptr_add(f, read, IR_PTR16, AS_NEAR, next, IR_VAL_NONE, 2, 1u,
                             nowrap ? IR_MEM_NOWRAP : 0);
    ir_build_ret(f, read, field->result);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(field->ops[0] == (nowrap ? next : base));
    assert(field->u.ptr_add.imm_offset == (nowrap ? 2 : 6));
    ir_func_destroy(f);
}

static void check_affine_word(int same_base, int subtract)
{
    IrFunc *f = ir_func_create("affine_word", IR_U16, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, b, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, b, IR_U16, AS_NONE, 1)->result;
    IrValId bias = ir_build_const(f, b, IR_U16, 65534)->result;
    IrValId scale = ir_build_const(f, b, IR_U16, subtract ? 14 : 10)->result;
    IrValId term = ir_build_binary(f, b, IR_ADD, IR_U16, x, bias)->result;
    IrValId scaled = ir_build_binary(f, b, IR_MUL, IR_U16, term, scale)->result;
    IrValId other = ir_build_binary(f, b, IR_SUB, IR_U16, bias, same_base ? x : y)->result;
    IrValId result = ir_build_binary(f, b, subtract ? IR_SUB : IR_ADD, IR_U16, scaled, other)->result;
    const IrInst *sum, *product;

    ir_build_ret(f, b, result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    sum = f->values[b->last->ops[0]].def_inst;
    product = f->values[sum->ops[0]].def_inst;

    if (same_base) {
        assert(sum->op == IR_ADD && product->op == IR_MUL && product->ops[0] == x);
        assert(f->values[sum->ops[1]].def_inst->u.imm.u64 == (subtract ? 65510u : 65514u));
        assert(f->values[product->ops[1]].def_inst->u.imm.u64 == (subtract ? 15u : 9u));
    } else {
        assert(f->values[sum->ops[1]].def_inst->op == IR_SUB);
    }

    ir_func_destroy(f);
}

static void check_word_input_byte_arithmetic(void)
{
    IrFunc *f = ir_func_create("word_input_byte_math", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId word = ir_build_load(f, entry, IR_U16, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 2u)->result;
    IrValId three = ir_build_const(f, entry, IR_U16, 3)->result;
    IrValId result = ir_build_binary(f, entry, IR_SUB, IR_U16, word, three)->result;
    IrValId byte = ir_build_cast(f, entry, IR_TRUNC, IR_U8, AS_NONE, result)->result;
    unsigned byte_steps = 0;
    unsigned loads = 0;

    ir_build_store(f, entry, ptr, word, AS_NEAR, IR_MEM_VOLATILE, 2u);
    ir_build_ret(f, entry, byte);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (const IrInst *inst = entry->first; inst; inst = inst->next) {
        byte_steps += inst->op == IR_SUB && inst->type == IR_U8;

        if (inst->op == IR_LOAD) {
            assert(inst->u.mem.access_bytes == 2u && inst->u.mem.flags == IR_MEM_VOLATILE);
            ++loads;
        }

        if (inst->op == IR_STORE) {
            assert(inst->ops[1] == word && inst->u.mem.access_bytes == 2u);
        }
    }

    assert(loads == 1u && byte_steps == 1u);
    ir_func_destroy(f);
}

static void check_nested_byte_arithmetic(IrOp op, int shared, int inverted, int cast)
{
    IrFunc *f = ir_func_create("byte_arithmetic", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId byte = ir_build_load(f, entry, IR_U8, AS_NONE, ptr, AS_NEAR, IR_MEM_VOLATILE, 1u)->result;
    IrValId word = ir_build_cast(f, entry, IR_ZEXT, IR_U16, AS_NONE, byte)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId mask = ir_build_const(f, entry, IR_U16, 15)->result;
    IrValId step;
    IrValId masked, result;
    unsigned byte_steps = 0;
    unsigned word_steps = 0;
    unsigned reads = 0;
    uint32_t capacity;

    if (inverted) {
        word = ir_build_unary(f, entry, IR_NOT, IR_U16, word)->result;
    }

    step = ir_build_binary(f, entry, op, IR_U16, word, one)->result;

    if (shared) {
        ir_build_store(f, entry, ptr, step, AS_NEAR, IR_MEM_VOLATILE, 2u);
    }

    if (cast) {
        step = ir_build_cast(f, entry, IR_ZEXT, IR_I16, AS_NONE, step)->result;
        mask = ir_build_const(f, entry, IR_I16, 15)->result;
    }

    masked = ir_build_binary(f, entry, IR_AND, cast ? IR_I16 : IR_U16, step, mask)->result;
    result = ir_build_cast(f, entry, IR_TRUNC, IR_U8, AS_NONE, masked)->result;
    capacity = f->value_cap;

    // The first inserted byte instruction must grow the table
    while (f->value_count < capacity) {
        ir_build_undef(f, entry, IR_U16, AS_NONE);
    }

    ir_build_ret(f, entry, result);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (const IrInst *inst = entry->first; inst; inst = inst->next) {
        byte_steps += inst->op == op && inst->type == IR_U8;
        word_steps += inst->op == op && inst->type == IR_U16;
        reads += inst->op == IR_LOAD && inst->u.mem.flags == IR_MEM_VOLATILE && inst->u.mem.access_bytes == 1u;
    }

    assert(reads == 1u);
    assert(byte_steps == (unsigned)!shared && word_steps == (unsigned)shared);
    assert(shared || f->value_cap > capacity);
    ir_func_destroy(f);
}



static void check_chained_masks(IrOp op, uint16_t expected)
{
    IrFunc *f = ir_func_create("chained_masks", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId a = ir_build_const(f, entry, IR_U16, 0x7241)->result;
    IrValId b = ir_build_const(f, entry, IR_U16, 0x33A0)->result;
    IrValId inner = ir_build_binary(f, entry, op, IR_U16, x, a)->result;
    IrValId result = ir_build_binary(f, entry, op, IR_U16, inner, b)->result;
    const IrInst *folded;

    ir_build_ret(f, entry, result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    folded = f->values[entry->last->ops[0]].def_inst;
    assert(folded && folded->op == op && folded->ops[0] == x);
    assert(f->values[folded->ops[1]].def_inst->u.imm.u64 == expected);
    ir_func_destroy(f);
}

static void check_far_distance(int wide, int different_base, unsigned scale)
{
    IrType result_type = wide ? IR_I32 : IR_U16;
    IrFunc *f = ir_func_create("far_distance", result_type, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId base = ir_build_param(f, entry, IR_PTR24, AS_FAR, 0)->result;
    IrValId other = ir_build_param(f, entry, IR_PTR24, AS_FAR, 1)->result;
    IrValId index = ir_build_param(f, entry, IR_U16, AS_NONE, 2)->result;
    IrValId address = ir_build_ptr_add(f, entry, IR_PTR24, AS_FAR, base, index, 0, scale, 0)->result;
    IrValId lhs = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U32, AS_NONE, address)->result;
    IrValId rhs = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U32, AS_NONE, different_base ? other : base)->result;
    IrValId left = ir_build_cast(f, entry, IR_ZEXT, IR_I32, AS_NONE, lhs)->result;
    IrValId right = ir_build_cast(f, entry, IR_ZEXT, IR_I32, AS_NONE, rhs)->result;
    IrValId diff = ir_build_binary(f, entry, IR_SUB, IR_I32, left, right)->result;
    IrValId result = wide ? diff : ir_build_cast(f, entry, IR_TRUNC, IR_U16, AS_NONE, diff)->result;

    ir_build_ret(f, entry, result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    if (wide) {
        assert(f->values[entry->last->ops[0]].def_inst->op == IR_SUB);
    } else {
        assert((entry->last->ops[0] == index) == (!different_base && scale == 1u));
    }

    ir_func_destroy(f);
}

static void check_incoming_equality(int swapped, IrCmpPred second, int distinct_operand)
{
    IrFunc *f = ir_func_create("incoming_equality", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *yes = ir_func_add_block(f, "yes");
    IrBlock *no = ir_func_add_block(f, "no");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId z = ir_build_param(f, entry, IR_U16, AS_NONE, 2)->result;
    IrValId guard = ir_build_cmp(f, entry, IR_CMP_NE, x, y)->result;
    IrBlock *arms[] = {yes, no};

    ir_build_cond_br(f, entry, guard, yes->id, NULL, 0, no->id, NULL, 0);

    for (unsigned i = 0; i < 2u; ++i) {
        IrValId other = distinct_operand ? z : y;
        IrCmpPred pred = second;
        IrValId test;

        if (i == 1u && second != IR_CMP_ULT) {
            pred = second == IR_CMP_EQ ? IR_CMP_NE : IR_CMP_EQ;
        }

        test = ir_build_cmp(f, arms[i], pred, swapped ? other : x, swapped ? x : other)->result;

        ir_build_ret(f, arms[i], test);
    }

    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (unsigned i = 0; i < 2u; ++i) {
        const IrInst *result = f->values[arms[i]->last->ops[0]].def_inst;

        if (distinct_operand || second == IR_CMP_ULT) {
            assert(result && result->op == IR_CMP);
        } else {
            assert(result && result->op == IR_CONST);
            assert(result->u.imm.u64 == (second == IR_CMP_NE));
        }
    }

    ir_func_destroy(f);
}

static void check_short_circuit_load(int store, unsigned flags)
{
    IrFunc *f = ir_func_create("short_circuit_load", IR_U8, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId left = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId other = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId first = ir_build_load(f, entry, IR_U8, AS_NONE, left, AS_NEAR, 0, 1)->result;
    IrValId test = ir_build_unary(f, entry, IR_BOOL, IR_I1, first)->result;
    IrValId second, compare, result;

    ir_build_cond_br(f, entry, test, right->id, NULL, 0, join->id, NULL, 0);
    second = ir_build_load(f, right, IR_U8, AS_NONE, other, AS_NEAR, flags, 1)->result;

    if (store) {
        ir_build_store(f, right, left, second, AS_NEAR, 0, 1);
    }

    compare = ir_build_cmp(f, right, IR_CMP_EQ, first, second)->result;
    ir_build_cond_br(f, right, compare, exit->id, NULL, 0, join->id, NULL, 0);
    ir_build_ret(f, exit, second);
    result = ir_build_load(f, join, IR_U8, AS_NONE, left, AS_NEAR, 0, 1)->result;
    ir_build_ret(f, join, result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(join->last->ops[0] == (store || flags ? result : first));
    ir_func_destroy(f);
}

// Both edges into a join pass x and x >> 8, so the join's own x >> 8 reuses that second param
static void check_param_reuse(uint32_t right_shift, int fold)
{
    IrFunc *f = ir_func_create("param_reuse", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *left = ir_func_add_block(f, "left");
    IrBlock *right = ir_func_add_block(f, "right");
    IrBlock *join = ir_func_add_block(f, "join");
    IrValId a = ir_build_param(f, entry, IR_U16, AS_NONE, 0u)->result;
    IrValId b = ir_build_param(f, entry, IR_U16, AS_NONE, 1u)->result;
    IrValId flag = ir_build_param(f, entry, IR_I1, AS_NONE, 2u)->result;
    IrValId x = ir_block_add_param(f, join, IR_U16, AS_NONE);
    IrValId col = ir_block_add_param(f, join, IR_U16, AS_NONE);
    IrValId left_eight = ir_build_const(f, left, IR_U16, 8)->result;
    IrValId left_col = ir_build_binary(f, left, IR_LSHR, IR_U16, a, left_eight)->result;
    IrValId right_shift_by = ir_build_const(f, right, IR_U16, right_shift)->result;
    IrValId right_col = ir_build_binary(f, right, IR_LSHR, IR_U16, b, right_shift_by)->result;
    IrValId left_args[2] = {a, left_col};
    IrValId right_args[2] = {b, right_col};
    IrValId join_eight = ir_build_const(f, join, IR_U16, 8)->result;
    IrInst *again = ir_build_binary(f, join, IR_LSHR, IR_U16, x, join_eight);
    IrValId sum = ir_build_binary(f, join, IR_ADD, IR_U16, again->result, col)->result;
    const IrInst *inst;
    uint32_t shifts = 0;

    ir_build_cond_br(f, entry, flag, left->id, NULL, 0, right->id, NULL, 0);
    ir_build_br(f, left, join->id, left_args, 2);
    ir_build_br(f, right, join->id, right_args, 2);
    ir_build_ret(f, join, sum);
    assert(ir_func_verify(f, stderr));
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (inst = join->first; inst; inst = inst->next) {
        if (inst->op == IR_LSHR) {
            ++shifts;
        }
    }

    assert(shifts == (fold ? 0u : 1u));
    ir_func_destroy(f);
}

static void check_extended_equality(IrCmpPred pred, int literal, int two_bytes, int narrow)
{
    IrFunc *f = ir_func_create("extended_equality", IR_I1, AS_NONE);
    IrBlock *b = ir_func_add_block(f, "entry");
    IrValId left = ir_build_param(f, b, IR_I8, AS_NONE, 0u)->result;
    IrValId extended = ir_build_cast(f, b, IR_SEXT, IR_I16, AS_NONE, left)->result;
    IrValId right;
    IrInst *cmp;

    if (two_bytes) {
        IrValId other = ir_build_param(f, b, IR_I8, AS_NONE, 1u)->result;

        right = ir_build_cast(f, b, IR_SEXT, IR_I16, AS_NONE, other)->result;
    } else {
        right = ir_build_const(f, b, IR_I16, (uint16_t)literal)->result;
    }

    cmp = ir_build_cmp(f, b, pred, extended, right);
    ir_build_ret(f, b, cmp->result);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));
    assert(f->values[cmp->ops[0]].type == (narrow ? IR_I8 : IR_I16));
    assert(f->values[cmp->ops[1]].type == f->values[cmp->ops[0]].type);
    ir_func_destroy(f);
}

int main(void)
{
    check_extended_equality(IR_CMP_EQ, -128, 0, 1);
    check_extended_equality(IR_CMP_NE, 127, 0, 1);
    check_extended_equality(IR_CMP_EQ, -129, 0, 0);
    check_extended_equality(IR_CMP_NE, 128, 0, 0);
    check_extended_equality(IR_CMP_SLT, -7, 0, 0);
    check_extended_equality(IR_CMP_NE, 0, 1, 1);
    check_incoming_equality(0, IR_CMP_EQ, 0);
    check_incoming_equality(1, IR_CMP_NE, 0);
    check_incoming_equality(1, IR_CMP_EQ, 1);
    check_incoming_equality(0, IR_CMP_ULT, 0);
    check_short_circuit_load(0, 0);
    check_short_circuit_load(1, 0);
    check_short_circuit_load(0, IR_MEM_VOLATILE);
    check_short_circuit_load(0, IR_MEM_MMIO);
    check_chained_masks(IR_OR, 0x7241 | 0x33A0);
    check_chained_masks(IR_AND, 0x7241 & 0x33A0);
    check_chained_masks(IR_XOR, 0x7241 ^ 0x33A0);
    check_far_distance(0, 0, 1);
    check_far_distance(0, 1, 1);
    check_far_distance(0, 0, 2);
    check_far_distance(1, 0, 1);
    check_nested_byte_arithmetic(IR_ADD, 0, 0, 0);
    check_nested_byte_arithmetic(IR_SUB, 0, 0, 0);
    check_nested_byte_arithmetic(IR_XOR, 0, 1, 0);
    check_nested_byte_arithmetic(IR_ADD, 1, 0, 0);
    check_nested_byte_arithmetic(IR_ADD, 0, 0, 1);
    check_word_input_byte_arithmetic();

    check_word_interval(0, 0);
    check_word_interval(0, 1);
    check_word_interval(1, 0);
    check_word_byte_read(0, 0u, 0u, 0, 0);
    check_word_byte_read(1, 0u, 0u, 1, 0);
    check_word_byte_read(1, 0u, 0u, 0, 0);
    check_word_byte_read(1, 0u, 0u, 1, 1);
    check_word_byte_read(1, IR_MEM_VOLATILE, 0u, 1, 0);
    check_word_byte_read(1, 0u, IR_MEM_MMIO, 1, 0);
    check_local_word_bytes(0u, 0);
    check_local_word_bytes(0u, 1);
    check_local_word_bytes(IR_MEM_VOLATILE, 0);
    check_shared_word_comparison(IR_CMP_EQ, 8u, 0);
    check_shared_word_comparison(IR_CMP_NE, 8u, 0);
    check_shared_word_comparison(IR_CMP_NE, 8u, 1);
    check_shared_word_comparison(IR_CMP_ULT, 8u, 0);
    check_shared_word_comparison(IR_CMP_EQ, 7u, 0);
    check_repeated_condition(0, 0, 0);
    check_repeated_condition(1, 0, 0);
    check_repeated_condition(0, 1, 0);
    check_repeated_condition(0, 0, 1);
    check_high_byte_comparison(0);
    check_high_byte_comparison(1);

    check_loop_entry_calculations();
    check_selected_store(0, 0, 0);
    check_selected_store(1, 0, 0);
    check_selected_store(0, IR_MEM_VOLATILE, 0);
    check_selected_store(0, 0, IR_MEM_VOLATILE);
    test_slot_read_between_pointer_stores();
    check_fixed_local_elements(0, 0, 0);
    check_fixed_local_elements(1, 0, 0);
    check_fixed_local_elements(0, 1, 0);
    check_fixed_local_elements(0, 0, IR_MEM_VOLATILE);
    check_local_store(2, 0, 0, 0, 0);
    check_local_store(2, IR_MEM_VOLATILE, 0, 0, 1);
    check_local_store(2, 0, 1, 0, 1);
    check_local_store(2, 0, 0, 1, 1);
    check_local_store(7, 0, 0, 0, 1);
    check_affine_word(0, 0);
    check_affine_word(1, 0);
    check_affine_word(1, 1);
    check_field_after_wrapping_step(0);
    check_field_after_wrapping_step(1);
    test_cse_and_algebraic();
    test_divmod_pairing();
    test_remainder_before_sibling_quotients();
    test_near_to_far_and_load_cse();
    test_widen_before_offset();
    test_common_branch_prefix(IR_ADD);
    test_common_branch_prefix(IR_XOR);
    check_address_comparison(IR_PTR16, "table", 1, 513, IR_CMP_NE, 1);
    check_address_comparison(IR_PTR16, "table", -1, 65535, IR_CMP_EQ, 1);
    check_address_comparison(IR_PTR16, "other", 1, 513, IR_CMP_NE, -1);
    check_address_comparison(IR_PTR16, "table", 1, 513, IR_CMP_ULT, -1);
    check_address_comparison(IR_PTR24, "table", 0, 65536, IR_CMP_EQ, -1);
    check_sentinel_pair(IR_U8, IR_CMP_NE, 254, 255, 0, 0, IR_CMP_ULT);
    check_sentinel_pair(IR_U8, IR_CMP_EQ, 255, 254, 0, 0, IR_CMP_UGE);
    check_sentinel_pair(IR_U16, IR_CMP_NE, 1, 0, 0, 0, IR_CMP_UGT);
    check_sentinel_pair(IR_U16, IR_CMP_EQ, 0, 1, 0, 0, IR_CMP_ULE);
    check_sentinel_pair(IR_U8, IR_CMP_NE, 253, 255, 0, 0, IR_CMP_NE);
    check_sentinel_pair(IR_U8, IR_CMP_NE, 254, 255, 1, 0, IR_CMP_NE);
    check_sentinel_pair(IR_U8, IR_CMP_NE, 254, 255, 0, 1, IR_CMP_NE);
    check_wrapped_field(2, 0, 1, 0);
    check_wrapped_field(22, 0, 1, 0);
    check_wrapped_field(65540, 0, 1, 0);
    check_wrapped_field(22, 0, 1, 1);
    check_wrapped_field(2, 1, 1, 0);
    check_wrapped_field(2, 0, 0, 0);
    check_wrapped_field(2, 0, 1, 1);
    check_param_reuse(8u, 1);
    check_param_reuse(7u, 0);
    puts("test_gvn: OK");
    return 0;
}
