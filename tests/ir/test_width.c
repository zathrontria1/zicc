// Byte-sized work may continue on fallthrough while a branch leads to a word-sized return

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_width_at_individual_edges(void)
{
    MirFunc *mf = mir_func_create("byte_or_word", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *bytes = mir_func_add_block(mf, "bytes");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *first;
    MirInst *branch;
    MirInst *second_branch;
    MirInst *store;
    MirInst *call;
    MirBlock *edge;

    first = mir_emit(mf, entry, M65_LDA, AM_ABS, MW_A8, mop_sym("_byte", 0, 0, 0));
    branch = mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(mf, entry, M65_CPX, AM_IMM, MW_ANY, mop_imm(16));
    second_branch = mir_emit(mf, entry, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
    store = mir_emit(mf, entry, M65_STA, AM_ABS, MW_A8, mop_sym("_copy", 0, 0, 0));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(bytes->id));
    mir_emit(mf, bytes, M65_INC, AM_ACC, MW_A8, mop_none());
    call = mir_emit(mf, bytes, M65_JSR, AM_ABS, MW_ANY, mop_sym("_sink", 0, 0, 0));
    mir_emit(mf, bytes, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_width_place(mf);

    assert(mir_func_verify(mf, stderr));
    assert(first->prev == entry->first && first->prev->op == M65_SEP);
    assert(branch->prev == first && store->prev == second_branch);
    assert(bytes->entry_m8 && call->prev->op == M65_REP);
    assert(!done->entry_m8);
    edge = mf->blocks[branch->src.label_block];
    assert(edge->entry_m8 && edge->first->op == M65_REP);
    assert(edge->last->op == M65_BRA && edge->last->src.label_block == done->id);
    mir_func_destroy(mf);
}

static void test_byte_exchange_width(void)
{
    MirFunc *mf = mir_func_create("exchange_width", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *low = mir_emit(mf, b, M65_STA, AM_ABS, MW_A8, mop_sym("_low", 0, 0, 0));
    MirInst *exchange = mir_emit(mf, b, M65_XBA, AM_IMP, MW_A16, mop_none());
    MirInst *high = mir_emit(mf, b, M65_STA, AM_ABS, MW_A8, mop_sym("_high", 0, 0, 0));

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_width_place(mf);
    assert(mir_func_verify(mf, stderr));
    assert(low->next == exchange && exchange->next == high);
    assert(low->prev->op == M65_SEP && high->next->op == M65_REP);
    mir_func_destroy(mf);
}

static void test_skipped_byte_store(int word_on_backedge)
{
    MirFunc *mf = mir_func_create("skip_store", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *head = mir_func_add_block(mf, "head");
    MirBlock *store = mir_func_add_block(mf, "store");
    MirBlock *step = mir_func_add_block(mf, "step");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *inst;
    unsigned switches = 0;
    MirInst *backedge;
    unsigned bi;

    head->loop_depth = store->loop_depth = step->loop_depth = 1;
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, head, M65_CPX, AM_IMM, MW_A16, mop_imm(3));
    mir_emit(mf, head, M65_BEQ, AM_REL, MW_ANY, mop_label(step->id));
    mir_emit(mf, store, M65_STA, AM_ABS_X, MW_A8, mop_sym("_bytes", 0, 0, 0));

    if (word_on_backedge) {
        mir_emit(mf, step, M65_STA, AM_ABS, MW_A16, mop_sym("_word", 0, 0, 0));
    }

    mir_emit(mf, step, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, step, M65_CPX, AM_IMM, MW_A16, mop_imm(6));
    backedge = mir_emit(mf, step, M65_BNE, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_width_place(mf);
    assert(mir_func_verify(mf, stderr));
    assert(head->entry_m8 == !word_on_backedge);

    for (bi = head->id; bi <= step->id; ++bi) {
        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            switches += inst->op == M65_SEP || inst->op == M65_REP;

            if (inst == backedge) {
                break;
            }
        }
    }

    assert(word_on_backedge || switches == 0);
    mir_func_destroy(mf);
}

static void test_mixed_width_loop_latch(void)
{
    MirFunc *mf = mir_func_create("mixed_width_loop", 1);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *head = mir_func_add_block(mf, "head");
    MirBlock *patch = mir_func_add_block(mf, "patch");
    MirBlock *latch = mir_func_add_block(mf, "latch");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *skip, *leave_word, *back;

    head->loop_depth = patch->loop_depth = latch->loop_depth = 1;
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, head, M65_LDA, AM_ABS_X, MW_A8, mop_sym("_groups", 0, 0, 0));
    skip = mir_emit(mf, head, M65_BNE, AM_REL, MW_ANY, mop_label(latch->id));
    mir_emit(mf, head, M65_LDA, AM_ABS, MW_A16, mop_sym("_should_patch", 0, 0, 0));
    leave_word = mir_emit(mf, head, M65_BEQ, AM_REL, MW_ANY, mop_label(latch->id));
    mir_emit(mf, patch, M65_STA, AM_ABS_X, MW_A8, mop_sym("_sprites", 0, 0, 0));
    mir_emit(mf, latch, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, latch, M65_CPX, AM_IMM, MW_ANY, mop_imm(8));
    back = mir_emit(mf, latch, M65_BCC, AM_REL, MW_ANY, mop_label(head->id));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_ANY, mop_none());
    mir_width_place(mf);

    assert(mir_func_verify(mf, stderr));
    assert(head->entry_m8 && latch->entry_m8);
    assert(skip->src.label_block == latch->id && back->src.label_block == head->id);
    assert(leave_word->src.label_block != latch->id);
    assert(mf->blocks[leave_word->src.label_block]->first->op == M65_SEP);
    assert(back->next && back->next->op == M65_REP);
    mir_func_destroy(mf);
}

int main(void)
{
    test_skipped_byte_store(0);
    test_skipped_byte_store(1);
    test_byte_exchange_width();
    test_width_at_individual_edges();
    test_mixed_width_loop_latch();
    puts("test_width: OK");
    return 0;
}
