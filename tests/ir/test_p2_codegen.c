// Pass checks for guarded counters, page comparisons and branch-only arithmetic

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_page_comparison(unsigned left_offset, unsigned right_offset, IrCmpPred pred)
{
    IrFunc *f = ir_func_create("page_comparison", IR_I1, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId y = ir_build_param(f, entry, IR_U16, AS_NONE, 1)->result;
    IrValId a = ir_build_const(f, entry, IR_U16, left_offset)->result;
    IrValId b = ir_build_const(f, entry, IR_U16, right_offset)->result;
    IrValId eight = ir_build_const(f, entry, IR_U16, 8)->result;
    IrValId left = ir_build_binary(f, entry, IR_ADD, IR_U16, x, a)->result;
    IrValId right = ir_build_binary(f, entry, IR_ADD, IR_U16, y, b)->result;
    IrValId hi_left = ir_build_binary(f, entry, IR_LSHR, IR_U16, left, eight)->result;
    IrValId hi_right = ir_build_binary(f, entry, IR_LSHR, IR_U16, right, eight)->result;
    IrValId cmp = ir_build_cmp(f, entry, pred, hi_left, hi_right)->result;
    unsigned adds = 0;
    int cancels = left_offset == right_offset && !(left_offset & 255u) &&
                  (pred == IR_CMP_EQ || pred == IR_CMP_NE);

    ir_build_ret(f, entry, cmp);
    ir_gvn_optimize(f, NULL);
    assert(ir_func_verify(f, stderr));

    for (const IrInst *inst = entry->first; inst; inst = inst->next) {
        adds += inst->op == IR_ADD;
    }

    assert((adds == 0u) == cancels);
    ir_func_destroy(f);
}

static void check_guarded_counter(unsigned variant)
{
    IrFunc *f = ir_func_create("guarded_counter", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *guarded = ir_func_add_block(f, "guarded");
    IrBlock *exit = ir_func_add_block(f, "exit");
    Symbol counter = {0}, other = {0};
    IrValId unknown = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId address = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR,
                                       &counter, NULL, "counter", 0, -1)->result;
    IrValId other_address = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR,
                                             &other, NULL, "other", 0, -1)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0)->result;
    IrValId loaded = ir_build_load(f, entry, IR_U16, AS_NONE, address, AS_NEAR,
                                  variant == 4u ? IR_MEM_VOLATILE : 0u, 2)->result;
    IrValId next = ir_build_binary(f, entry, variant == 6u ? IR_ADD : IR_SUB,
                                  IR_U16, loaded, one)->result;
    IrValId alive;
    IrInst *half;

    ir_build_store(f, entry, address, next, AS_NEAR,
                   variant == 5u ? IR_MEM_VOLATILE : 0u, 2);
    alive = ir_build_cmp(f, entry, IR_CMP_NE, next, zero)->result;
    ir_build_cond_br(f, entry, alive, guarded->id, NULL, 0, exit->id, NULL, 0);

    if (variant >= 1u && variant <= 3u) {
        IrValId target = variant == 1u ? address : variant == 2u ? other_address : unknown;

        ir_build_store(f, guarded, target, one, AS_NEAR, 0, 2);
    }

    half = ir_build_binary(f, guarded, IR_LSHR, IR_U16, next, one);
    ir_build_store(f, guarded, address, half->result, AS_NEAR, 0, 2);
    ir_build_br(f, guarded, exit->id, NULL, 0);
    ir_build_ret(f, exit, IR_VAL_NONE);
    ir_sink_single_use_loads(f);
    assert(ir_func_verify(f, stderr));
    assert((half->ops[0] != next) == (variant == 0u || variant == 2u || variant == 6u));

    if (half->ops[0] != next) {
        const IrInst *reload = f->values[half->ops[0]].def_inst;

        assert(reload->op == IR_LOAD && reload->ops[0] == address);
    }

    ir_func_destroy(f);
}

static void check_branch_arithmetic(int repeated)
{
    IrFunc *f = ir_func_create("branch_arithmetic", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *guarded = ir_func_add_block(f, "guarded");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId x = ir_build_param(f, entry, IR_U16, AS_NONE, 0)->result;
    IrValId dst = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId eight = ir_build_const(f, entry, IR_U16, 8)->result;
    IrInst *shift = ir_build_binary(f, entry, IR_LSHR, IR_U16, x, eight);

    ir_build_cond_br(f, entry, x, guarded->id, NULL, 0, exit->id, NULL, 0);
    ir_build_store(f, guarded, dst, shift->result, AS_NEAR, IR_MEM_VOLATILE, 2);

    if (repeated) {
        ir_build_cond_br(f, guarded, x, guarded->id, NULL, 0, exit->id, NULL, 0);
    } else {
        ir_build_br(f, guarded, exit->id, NULL, 0);
    }

    ir_build_ret(f, exit, IR_VAL_NONE);
    ir_sink_single_use_loads(f);
    assert(ir_func_verify(f, stderr));
    assert((shift->block_id == guarded->id) == !repeated);
    ir_func_destroy(f);
}

static void check_computed_bound(void)
{
    IrFunc *f = ir_func_create("computed_bound", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *check = ir_func_add_block(f, "check");
    IrBlock *clamp = ir_func_add_block(f, "clamp");
    IrBlock *exit = ir_func_add_block(f, "exit");
    IrValId source = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId position = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 1)->result;
    IrValId raw_bound = ir_build_load(f, entry, IR_U16, AS_NONE, source, AS_NEAR, 0, 2)->result;
    IrValId padding = ir_build_const(f, entry, IR_U16, 32)->result;
    IrInst *bound = ir_build_binary(f, entry, IR_ADD, IR_U16, raw_bound, padding);
    IrValId value = ir_build_load(f, entry, IR_U16, AS_NONE, position, AS_NEAR, 0, 2)->result;
    IrValId zero = ir_build_const(f, entry, IR_U16, 0)->result;
    IrValId negative = ir_build_cmp(f, entry, IR_CMP_SLT, value, zero)->result;
    IrValId beyond;

    ir_build_cond_br(f, entry, negative, exit->id, NULL, 0, check->id, NULL, 0);
    beyond = ir_build_cmp(f, check, IR_CMP_UGT, value, bound->result)->result;
    ir_build_cond_br(f, check, beyond, clamp->id, NULL, 0, exit->id, NULL, 0);
    ir_build_store(f, clamp, position, bound->result, AS_NEAR, 0, 2);
    ir_build_br(f, clamp, exit->id, NULL, 0);
    ir_build_ret(f, exit, IR_VAL_NONE);
    ir_sink_single_use_loads(f);
    assert(ir_func_verify(f, stderr));

    // Building the bound after reading position would make A save and reload position
    assert(bound->block_id == entry->id);
    ir_func_destroy(f);
}

static void check_version_budget(int large)
{
    IrFunc *f = ir_func_create("version_budget", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *head = ir_func_add_block(f, "head");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *guarded = ir_func_add_block(f, "guarded");
    IrBlock *latch = ir_func_add_block(f, "latch");
    IrBlock *exit = ir_func_add_block(f, "exit");
    Symbol objects[3] = {0};
    IrValId roots[3], lanes[3], next[3];
    IrValId end = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId limit = ir_build_cast(f, entry, IR_PTR_TO_INT, IR_U16, AS_NONE, end)->result;
    IrValId one = ir_build_const(f, entry, IR_U16, 1)->result;
    IrValId position, more, value;

    for (unsigned i = 0; i < 3u; ++i) {
        objects[i].type.base = TY_INT;
        objects[i].type.array = 32;
        roots[i] = ir_build_sym_addr(f, entry, IR_PTR16, AS_NEAR, &objects[i], NULL,
                                    i == 0 ? "positions" : i == 1 ? "ages" : "velocities", 0, -1)->result;
        lanes[i] = ir_block_add_param(f, head, IR_PTR16, AS_NEAR);
    }

    ir_build_br(f, entry, head->id, roots, 3);
    position = ir_build_cast(f, head, IR_PTR_TO_INT, IR_U16, AS_NONE, lanes[0])->result;
    more = ir_build_cmp(f, head, IR_CMP_NE, position, limit)->result;
    ir_build_cond_br(f, head, more, body->id, NULL, 0, exit->id, NULL, 0);
    value = ir_build_load(f, body, IR_U16, AS_NONE, lanes[1], AS_NEAR, 0, 2)->result;
    ir_build_cond_br(f, body, value, guarded->id, NULL, 0, latch->id, NULL, 0);

    for (unsigned i = 0; i < (large ? 60u : 1u); ++i) {
        ir_build_store(f, guarded, lanes[2], one, AS_NEAR, IR_MEM_VOLATILE, 2);
    }

    ir_build_br(f, guarded, latch->id, NULL, 0);

    for (unsigned i = 0; i < 3u; ++i) {
        next[i] = ir_build_ptr_add(f, latch, IR_PTR16, AS_NEAR, lanes[i], IR_VAL_NONE, 4, 1, 0)->result;
    }

    ir_build_br(f, latch, head->id, next, 3);
    ir_build_ret(f, exit, IR_VAL_NONE);
    assert(ir_version_parallel_near_loops(f, NULL) == !large);
    assert(ir_func_verify(f, stderr));
    ir_func_destroy(f);
}

static void check_stride_cursor(unsigned stride)
{
    IrFunc *f = ir_func_create("stride_cursor", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("stride_cursor", 1);
    MirBlock *root = mir_func_add_block(mf, "entry");
    MirBlock *alternate = mir_func_add_block(mf, "alternate");
    MirBlock *entry = mir_func_add_block(mf, "pre");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    unsigned x_steps = 0;

    mf->ir_func = f;
    body->loop_depth = 1;
    mir_emit(mf, root, M65_LDA, AM_DP, MW_A16, mop_dp(12));
    mir_emit(mf, root, M65_BNE, AM_REL, MW_ANY, mop_label(entry->id));
    mir_emit(mf, alternate, M65_STA, AM_ABS, MW_A16, mop_sym("observed", 0, 0, 0))->is_volatile = 1;
    mir_emit(mf, alternate, M65_BRA, AM_REL, MW_ANY, mop_label(entry->id));
    mir_emit(mf, entry, M65_LDY, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, body, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_ADC, AM_IMM, MW_A16, mop_imm(16));
    mir_emit(mf, body, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_LDA, AM_ABS_X, MW_A16, mop_sym("$0000", 0, 0, 0))->is_volatile = 1;

    for (unsigned i = 0; i < stride; ++i) {
        mir_emit(mf, body, M65_INY, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, body, M65_CPY, AM_IMM, MW_ANY, mop_imm(32));
    mir_emit(mf, body, M65_BCC, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, exit, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            x_steps += inst->op == M65_INX;
        }
    }

    assert(x_steps == stride);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void check_cold_allocation(void)
{
    MirFunc *mf = mir_func_create("cold_allocation", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *hot = mir_func_add_block(mf, "hot");
    MirBlock *cold = mir_func_add_block(mf, "cold");
    uint32_t values[17];

    hot->loop_depth = 1;
    cold->loop_depth = 1;
    cold->cold = 1;

    for (unsigned i = 0; i < 17u; ++i) {
        values[i] = mir_func_add_vreg(mf, RC_DP_WORD, 2, 0);
        mir_emit(mf, entry, M65_LDA, AM_IMM, MW_A16, mop_imm(i));
        mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_vreg(values[i]));
    }

    mir_emit(mf, hot, M65_CLC, AM_IMP, MW_ANY, mop_none());

    for (unsigned i = 1; i < 17u; ++i) {
        mir_emit(mf, hot, M65_ADC, AM_DP, MW_A16, mop_vreg(values[i]));
    }

    for (unsigned i = 0; i < 5u; ++i) {
        mir_emit(mf, cold, M65_ADC, AM_DP, MW_A16, mop_vreg(values[0]));
    }

    mir_emit(mf, cold, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_regalloc(mf, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(mf->vregs[values[0]].tier == TIER_STACK);

    for (unsigned i = 1; i < 17u; ++i) {
        assert(mf->vregs[values[i]].tier == TIER_DP);
    }

    mir_func_destroy(mf);
}

static void check_store_order(int offset, int volatile_store)
{
    IrFunc *f = ir_func_create("store_order", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("store_order", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    int first_offset = -1;

    mf->ir_func = f;
    mir_emit(mf, entry, M65_LDX, AM_IMM, MW_ANY, mop_imm(4));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16, mop_sym("positions", 0, 0, 0));
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(10));
    mir_emit(mf, entry, M65_STA, AM_ABS_X, MW_A16,
             mop_sym("positions", offset, 0, 0))->is_volatile = (uint8_t)volatile_store;
    mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, entry, M65_LSR, AM_ACC, MW_A16, mop_none());
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = entry->first; inst; inst = inst->next) {
        if (inst->op == M65_STA && inst->mode == AM_ABS_X && first_offset < 0) {
            first_offset = inst->src.offset;
        }
    }

    assert(first_offset == (offset == 2 && !volatile_store ? 2 : 0));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_page_comparison(0x100, 0x100, IR_CMP_NE);
    check_page_comparison(0xff00, 0xff00, IR_CMP_EQ);
    check_page_comparison(0x101, 0x101, IR_CMP_NE);
    check_page_comparison(0x100, 0x200, IR_CMP_NE);
    check_page_comparison(0x100, 0x100, IR_CMP_ULT);

    for (unsigned variant = 0; variant < 7u; ++variant) {
        check_guarded_counter(variant);
    }

    check_branch_arithmetic(0);
    check_branch_arithmetic(1);
    check_computed_bound();
    check_version_budget(0);
    check_version_budget(1);
    check_stride_cursor(3);
    check_stride_cursor(4);
    check_cold_allocation();
    check_store_order(2, 0);
    check_store_order(1, 0);
    check_store_order(2, 1);
    puts("test_p2_codegen: OK");
    return 0;
}
