// Check how short and distant early returns are placed around a work block

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_guard_returns(unsigned padding, int shared, int cold_first)
{
    MirFunc *mf = mir_func_create("shared_return", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *check = mir_func_add_block(mf, "check");
    MirBlock *work = mir_func_add_block(mf, "work");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirBlock *other = mir_func_add_block(mf, "other");
    MirBlock *cold = mir_func_add_block(mf, "cold");
    MirBlock *first_exit = shared ? cold : mir_func_add_block(mf, "first_exit");
    MirInst *marker, *first_marker = NULL, *first_work, *second_check;
    int saw_marker = 0, saw_first = 0, saw_work = 0, saw_check = 0;

    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(first_exit->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(check->id));
    second_check = mir_emit(mf, check, M65_LDA, AM_LONG, MW_A16, mop_sym("_port", 0, 0, 1));
    second_check->is_volatile = 1;
    mir_emit(mf, check, M65_BMI, AM_REL, MW_ANY, mop_label(cold->id));
    mir_emit(mf, check, M65_BRA, AM_REL, MW_ANY, mop_label(work->id));
    first_work = mir_emit(mf, work, M65_LDA, AM_LONG, MW_A16, mop_sym("_input", 0, 0, 1));
    first_work->is_volatile = 1;

    for (unsigned i = 0; i < padding; ++i) {
        mir_emit(mf, work, MP_RAW, AM_IMP, MW_ANY, mop_none())->text = "    nop";
    }

    mir_emit(mf, work, M65_BNE, AM_REL, MW_ANY, mop_label(other->id));
    mir_emit(mf, work, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(mf, done, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, other, M65_LDA, AM_IMM, MW_A16, mop_imm(2));
    mir_emit(mf, other, M65_RTS, AM_IMP, MW_A16, mop_none());
    marker = mir_emit(mf, cold, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(mf, cold, M65_RTS, AM_IMP, MW_A16, mop_none());

    if (!shared) {
        first_marker = mir_emit(mf, first_exit, M65_LDA, AM_IMM, MW_A16, mop_imm(3));
        mir_emit(mf, first_exit, M65_RTS, AM_IMP, MW_A16, mop_none());
    }

    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t i = 0; i < mf->block_count; ++i) {
        for (const MirInst *inst = mf->blocks[i]->first; inst; inst = inst->next) {
            if (inst == marker || inst == first_marker) {
                assert(saw_check && saw_work != cold_first);
                saw_marker |= inst == marker;
                saw_first |= inst == first_marker;
            } else if (inst == second_check) {
                saw_check = 1;
            } else if (inst == first_work) {
                saw_work = 1;
            }
        }
    }

    assert(saw_work && saw_marker && (shared || saw_first));
    mir_func_destroy(mf);
}

static void check_matching_returns(unsigned padding, int pinned, MirOp other_ret, int other_value, unsigned exits)
{
    MirFunc *mf = mir_func_create("constant_returns", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *left = mir_func_add_block(mf, "left");
    MirBlock *right = mir_func_add_block(mf, "right");
    unsigned count = 0;

    if (pinned) {
        mir_emit(mf, entry, M65_PEA, AM_ABS, MW_ANY, mop_label(right->id));
        mir_emit(mf, entry, M65_PLA, AM_IMP, MW_A16, mop_none());
    }

    for (unsigned i = 0; i < padding; ++i) {
        mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A16, mop_sym("_port", 0, 0, 0))->is_volatile = 1;
    }

    mir_emit(mf, entry, M65_BCC, AM_REL, MW_ANY, mop_label(left->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(right->id));
    mir_emit(mf, left, M65_LDA, AM_IMM, MW_A16, mop_imm(17));
    mir_emit(mf, left, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, right, M65_LDA, AM_IMM, MW_A16, mop_imm(other_value));
    mir_emit(mf, right, other_ret, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            count += inst->op == M65_RTS || inst->op == M65_RTL;
        }
    }

    assert(count == exits);
    mir_func_destroy(mf);
}


int main(void)
{
    check_matching_returns(0u, 0, M65_RTS, 17, 1u);
    check_matching_returns(0u, 0, M65_RTS, 18, 2u);
    check_matching_returns(0u, 1, M65_RTS, 17, 2u);
    check_matching_returns(0u, 0, M65_RTL, 17, 2u);
    check_matching_returns(50u, 0, M65_RTS, 17, 2u);

    check_guard_returns(8u, 1, 0);
    check_guard_returns(160u, 1, 1);
    check_guard_returns(160u, 0, 1);
    puts("test_layout: OK");
    return 0;
}
