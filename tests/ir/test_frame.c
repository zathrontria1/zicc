// Frame lowering keeps stack arguments at the right offset after optimizing Y

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_y_save_and_stack_argument(int writes_y)
{
    MirFunc *mf = mir_func_create("stack_argument", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    uint32_t slot = mir_func_add_slot(mf, "argument", 2, 2);
    MirInst *load;
    MirInst *ret;

    mf->slots[slot].is_param = 1;
    mf->saves_y = 1;

    if (writes_y) {
        mir_emit(mf, entry, M65_INY, AM_IMP, MW_ANY, mop_none());
    }

    load = mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_stack(slot, 0));
    ret = mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr));
    assert(mf->saves_y == writes_y);
    assert(load->src.kind == MOP_IMM && load->src.imm == (writes_y ? 5 : 3));

    if (writes_y) {
        assert(entry->first->op == M65_PHY && ret->prev->op == M65_PLY);
    } else {
        assert(entry->first == load && ret->prev == load);
    }

    mir_func_destroy(mf);
}

static void test_chained_inline_guard_return(void)
{
    MirFunc *mf = mir_func_create("inline_guard", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *check = mir_func_add_block(mf, "second_test");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *early = mir_func_add_block(mf, "early");

    mir_emit(mf, entry, M65_CPX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(early->id));
    mir_emit(mf, check, M65_BPL, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, check, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_TAY, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, early, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr));
    assert(entry->first->op == M65_CPX && early->first->op == M65_RTS);
    assert(check->first->op == M65_BPL && check->first->next == check->last);
    assert(body->first->op == M65_PHY && body->last->prev->op == M65_PLY);

    mir_func_destroy(mf);
}

static void test_guard_copy_flags(int needs_entry_flags, int needs_body_flags)
{
    MirFunc *mf = mir_func_create("guard_flags", 1);
    MirBlock *entry = mir_func_add_block(mf, "guard");
    MirBlock *early = mir_func_add_block(mf, "early");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirInst *save = mir_emit(mf, entry, M65_TXY, AM_IMP, MW_ANY, mop_none());
    MirInst *guard_copy = NULL;
    MirInst *early_copy;
    MirInst *ret;

    if (!needs_entry_flags) {
        guard_copy = mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A16, mop_none());
    }

    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(body->id));
    early_copy = mir_emit(mf, early, M65_TYA, AM_IMP, MW_A16, mop_none());
    ret = mir_emit(mf, early, M65_RTS, AM_IMP, MW_ANY, mop_none());

    if (needs_body_flags) {
        mir_emit(mf, body, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, body, M65_PLP, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(mf, body, M65_TYX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_DEX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, MP_CALL, AM_ABS, MW_A16, mop_sym("_work", 0, 0, 0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);
    assert(mir_func_verify(mf, stderr));

    if (needs_entry_flags || needs_body_flags) {
        assert(entry->first->op == M65_PHY && save->prev == entry->first);
        assert(early_copy->op == M65_TYA && ret->prev->op == M65_PLY);
    } else {
        assert(entry->first == guard_copy && guard_copy->op == M65_TXA);
        assert(early->first == ret);
        assert(body->first->op == M65_PHY && body->first->next == save);
        assert(save->next->op == M65_DEX);
    }

    mir_func_destroy(mf);
}

static void test_shared_guard_arm(int shared_return)
{
    MirFunc *mf = mir_func_create("shared_guard", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *check = mir_func_add_block(mf, "second_test");
    MirBlock *early = mir_func_add_block(mf, "early");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *shared = shared_return ? early : body;
    MirInst *save = mir_emit(mf, entry, M65_TXY, AM_IMP, MW_ANY, mop_none());

    mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_BMI, AM_REL, MW_ANY, mop_label(shared->id));
    mir_emit(mf, check, M65_CMP, AM_IMM, MW_A16, mop_imm(2));
    mir_emit(mf, check, M65_BCS, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, early, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, early, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_TYX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_DEX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, MP_CALL, AM_ABS, MW_A16, mop_sym("_work", 0, 0, 0));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);

    assert(mir_func_verify(mf, stderr) && mf->block_count == 4u);
    assert(entry->first->op == M65_TXA && early->first == early->last);
    assert(early->last->op == M65_RTS && body->first->op == M65_PHY);
    assert(body->first->next == save && save->next->op == M65_DEX);
    mir_func_destroy(mf);
}

typedef enum { SIMPLE_BODY, MASK_BANK, OVERLAPPING_STORE, VOLATILE_RELOAD, LIVE_X } GuardBody;

static void test_guarded_stack_arguments(int volatile_arg, int early_reads_argument, int body_uses_a, GuardBody use)
{
    IrFunc *f = ir_func_create("guarded_arguments", IR_U16, AS_NONE);
    MirFunc *mf = mir_func_create("guarded_arguments", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *early = mir_func_add_block(mf, "early");
    uint32_t slot = mir_func_add_slot(mf, "word", 2, 2);
    int delayed = !volatile_arg && !early_reads_argument && !body_uses_a;
    MirInst *load;
    MirInst *store;
    MirInst *reload;

    mf->ir_func = f;
    mf->slots[slot].is_param = 1;
    mir_emit(mf, entry, M65_TAY, AM_IMP, MW_A16, mop_none());
    load = mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_stack(slot, 0));
    load->is_volatile = (uint8_t)volatile_arg;
    store = mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(16));
    mir_emit(mf, entry, M65_TYA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(early->id));
    mir_emit(mf, entry, M65_BMI, AM_REL, MW_ANY, mop_label(early->id));

    if (body_uses_a) {
        mir_emit(mf, entry, M65_STA, AM_ABS, MW_A16, mop_sym("_seen", 0, 0, 0));
    }

    if (use != SIMPLE_BODY) {
        mir_emit(mf, entry, use == LIVE_X ? M65_STX : M65_STZ, AM_DP, MW_A16,
                 mop_dp(use == OVERLAPPING_STORE ? 15 : 18));
    }

    reload = mir_emit(mf, entry, M65_LDA, AM_DP, MW_A16, mop_dp(16));
    reload->is_volatile = use == VOLATILE_RELOAD;

    if (use != SIMPLE_BODY) {
        mir_emit(mf, entry, M65_AND, AM_IMM, MW_A16, mop_imm(255));
        mir_emit(mf, entry, M65_STA, AM_DP, MW_A16, mop_dp(16));
    }
    mir_emit(mf, body, M65_DEY, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());

    if (early_reads_argument) {
        mir_emit(mf, early, M65_LDA, AM_DP, MW_A16, mop_dp(16));
    } else {
        mir_emit(mf, early, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    }

    mir_emit(mf, early, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);
    mir_peephole_post(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(load->src.kind == MOP_IMM && load->src.imm == 5);
    assert(entry->first->op == (delayed ? (use == LIVE_X ? M65_ORA : M65_TAX) : M65_PHY));
    assert((early->last->prev->op == M65_PLY) == !delayed);
    assert((reload->prev == NULL && reload->next == NULL) ==
           (delayed && use != OVERLAPPING_STORE && use != VOLATILE_RELOAD));
    assert((store->prev == NULL && store->next == NULL) == (use == MASK_BANK || use == LIVE_X));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void test_two_argument_guard_spills(int volatile_arg)
{
    IrFunc *f = ir_func_create("two_argument_guard", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("two_argument_guard", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *body = mir_func_add_block(mf, "body");
    MirBlock *exit = mir_func_add_block(mf, "exit");
    uint32_t arg = mir_func_add_slot(mf, "arg", 2, 2);
    uint32_t saved_a = mir_func_add_slot(mf, "saved_a", 2, 2);
    uint32_t saved_arg = mir_func_add_slot(mf, "saved_arg", 2, 2);
    MirInst *load_arg, *save_arg, *first_use;
    MirInst *scan;

    mf->ir_func = f;
    mf->slots[arg].is_param = 1;
    mf->slots[saved_a].is_spill = 1;
    mf->slots[saved_arg].is_spill = 1;
    mir_emit(mf, entry, M65_STA, AM_STACK, MW_A16, mop_stack(saved_a, 0));
    mir_emit(mf, entry, M65_TXY, AM_IMP, MW_ANY, mop_none());
    load_arg = mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_stack(arg, 0));
    load_arg->is_volatile = (uint8_t)volatile_arg;
    save_arg = mir_emit(mf, entry, M65_STA, AM_STACK, MW_A16, mop_stack(saved_arg, 0));
    mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_stack(saved_a, 0));
    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, entry, M65_LDA, AM_STACK, MW_A16, mop_stack(saved_arg, 0));
    mir_emit(mf, entry, M65_BNE, AM_REL, MW_ANY, mop_label(body->id));
    mir_emit(mf, entry, M65_RTS, AM_IMP, MW_A16, mop_none());

    first_use = mir_emit(mf, body, M65_LDA, AM_STACK, MW_A16, mop_stack(saved_a, 0));
    mir_emit(mf, body, M65_ADC, AM_STACK, MW_A16, mop_stack(saved_arg, 0));
    mir_emit(mf, body, M65_STA, AM_ABS_Y, MW_A16, mop_sym("$0000", 0, 0, 0));
    mir_emit(mf, body, M65_BRA, AM_REL, MW_ANY, mop_label(exit->id));
    mir_emit(mf, exit, M65_RTS, AM_IMP, MW_A16, mop_none());

    mir_frame_lower(mf);
    assert(mir_func_verify(mf, stderr));

    for (scan = entry->first; scan && scan != load_arg; scan = scan->next) {
    }

    assert((scan == load_arg) == volatile_arg);
    assert((!first_use->prev && !first_use->next) == !volatile_arg);

    if (!volatile_arg) {
        assert(entry->first->op == M65_STA && entry->first->mode == AM_DP);
        assert(save_arg->next->op == M65_LDA && save_arg->next->mode == AM_DP);
        assert(save_arg->next->next->op == M65_STA && save_arg->next->next->mode == AM_STACK);
        assert(save_arg->next->next->next->op == M65_ADC);
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

static void test_return_after_teardown(IrType type, uint32_t frame_size, int variable)
{
    IrFunc *f = ir_func_create("frame_result", type, AS_NONE);
    MirFunc *mf = mir_func_create("frame_result", 1);
    MirBlock *body = mir_func_add_block(mf, "return");
    uint32_t local = mir_func_add_slot(mf, "local", frame_size, 2);
    MirInst *value;
    MirInst *ret;

    mf->ir_func = f;

    // Read the local once so frame lowering keeps it instead of dropping it as unused
    if (!variable) {
        mir_emit(mf, body, M65_LDA, AM_STACK, MW_A16, mop_stack(local, 0));
    }

    if (type == IR_U32) {
        mir_emit(mf, body, M65_LDX, AM_IMM, MW_ANY, mop_imm(0x9876));
    }

    if (variable) {
        value = mir_emit(mf, body, M65_LDA, AM_STACK, MW_A16, mop_stack(local, 0));
    } else {
        value = mir_emit(mf, body, M65_LDA, AM_IMM, MW_A16, mop_imm(0x1234));
    }

    ret = mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_frame_lower(mf);
    assert(mir_func_verify(mf, stderr) && mf->frame_bytes == frame_size);

    if (variable) {
        assert(ret->prev != value && ret->prev->op == M65_LDA);
        assert(ret->prev->src.kind == MOP_DP_SLOT && ret->prev->src.dp_addr == 2);
    } else if (type == IR_U16 && frame_size <= 4u) {
        assert(ret->prev->op == M65_PLX && ret->prev->prev == value);
    } else {
        assert(ret->prev == value && value->prev->op == (frame_size <= 4u ? M65_PLA : M65_TCS));
        assert(value->src.imm == 0x1234);
    }

    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    test_y_save_and_stack_argument(0);
    test_y_save_and_stack_argument(1);
    test_chained_inline_guard_return();
    test_guard_copy_flags(0, 0);
    test_guard_copy_flags(1, 0);
    test_guard_copy_flags(0, 1);
    test_shared_guard_arm(0);
    test_shared_guard_arm(1);
    test_guarded_stack_arguments(0, 0, 0, SIMPLE_BODY);
    test_guarded_stack_arguments(1, 0, 0, SIMPLE_BODY);
    test_guarded_stack_arguments(0, 1, 0, SIMPLE_BODY);
    test_guarded_stack_arguments(0, 0, 1, SIMPLE_BODY);
    test_guarded_stack_arguments(0, 0, 0, MASK_BANK);
    test_guarded_stack_arguments(0, 0, 0, OVERLAPPING_STORE);
    test_guarded_stack_arguments(0, 0, 0, VOLATILE_RELOAD);
    test_guarded_stack_arguments(0, 0, 0, LIVE_X);
    test_two_argument_guard_spills(0);
    test_two_argument_guard_spills(1);
    test_return_after_teardown(IR_U16, 2, 0);
    test_return_after_teardown(IR_U16, 10, 0);
    test_return_after_teardown(IR_U32, 4, 0);
    test_return_after_teardown(IR_U32, 10, 0);
    test_return_after_teardown(IR_U32, 10, 1);
    puts("test_frame: OK");
    return 0;
}
