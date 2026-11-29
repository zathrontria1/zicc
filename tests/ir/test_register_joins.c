// Check register values shared by all incoming paths at a forward join

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef enum {
    AGREE,
    DIFFERENT_WORD,
    ALIASED_WRITE,
    VOLATILE_READ,
    LOOP_BACKEDGE
} JoinCase;

static void emit_input(MirFunc *mf, MirBlock *path, MirBlock *join, MirBlock *done,
                       MirOp load, int right, JoinCase scenario)
{
    unsigned char word = right && scenario == DIFFERENT_WORD ? 0x0c : 0x0a;

    mir_emit(mf, path, load, AM_DP, MW_A16, mop_dp(word));

    if (load == M65_LDA) {
        mir_emit(mf, path, M65_CMP, AM_IMM, MW_A16, mop_imm(right ? 6 : 5));
        mir_emit(mf, path, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
    } else {
        // Both paths observe distinct hardware locations while still using the index
        MirMode mode = load == M65_LDX ? AM_ABS_X : AM_ABS_Y;
        MirInst *read = mir_emit(mf, path, M65_LDA, mode, MW_A16, mop_imm(right ? 0x1000 : 0x2000));

        read->is_volatile = 1;
    }

    if (right && scenario == ALIASED_WRITE) {
        mir_emit(mf, path, M65_STA, AM_IND_DP, MW_A16, mop_dp(0x12));
    }

    mir_emit(mf, path, M65_BRA, AM_REL, MW_ANY, mop_label(join->id));
}

static void test_join(MirOp load, JoinCase scenario)
{
    MirFunc *mf = mir_func_create("register_join", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *left = mir_func_add_block(mf, "left");
    MirBlock *right = mir_func_add_block(mf, "right");
    MirBlock *join = mir_func_add_block(mf, "join");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirInst *reload;
    int reads_word = 0;
    uint32_t i;

    mir_emit(mf, entry, M65_CMP, AM_IMM, MW_A16, mop_imm(3));
    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(right->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(left->id));
    emit_input(mf, left, join, done, load, 0, scenario);
    emit_input(mf, right, join, done, load, 1, scenario);
    reload = mir_emit(mf, join, M65_LDA, AM_DP, MW_A16, mop_dp(0x0a));
    reload->is_volatile = scenario == VOLATILE_READ;
    mir_emit(mf, join, M65_STA, AM_ABS, MW_A16, mop_sym("_result", 0, 0, 0));

    if (scenario == LOOP_BACKEDGE) {
        MirInst *clobber = mir_emit(mf, join, load, AM_ABS, MW_A16, mop_sym("_other", 0, 0, 0));

        clobber->is_volatile = 1;
        mir_emit(mf, join, M65_BNE, AM_REL, MW_ANY, mop_label(join->id));
    }

    mir_emit(mf, done, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (i = 0; i < mf->block_count; ++i) {
        const MirInst *inst;

        for (inst = mf->blocks[i]->first; inst; inst = inst->next) {
            if (inst == reload && inst->op == M65_LDA && inst->mode == AM_DP) {
                reads_word = 1;
            }
        }
    }

    assert(reads_word == (scenario != AGREE));
    mir_func_destroy(mf);
}

static void test_join_flags(int clobber_flags)
{
    MirFunc *mf = mir_func_create("join_flags", 0);
    MirBlock *entry = mir_func_add_block(mf, "entry");
    MirBlock *left = mir_func_add_block(mf, "left");
    MirBlock *right = mir_func_add_block(mf, "right");
    MirBlock *join = mir_func_add_block(mf, "join");
    MirBlock *done = mir_func_add_block(mf, "done");
    MirBlock *paths[] = {left, right};
    MirInst *reload;
    int kept_reload = 0;
    uint32_t i;

    mir_emit(mf, entry, M65_BEQ, AM_REL, MW_ANY, mop_label(right->id));
    mir_emit(mf, entry, M65_BRA, AM_REL, MW_ANY, mop_label(left->id));

    for (i = 0; i < 2; ++i) {
        MirBlock *block = paths[i];

        mir_emit(mf, block, M65_LDA, AM_DP, MW_A16, mop_dp(0x0a));
        mir_emit(mf, block, M65_STX, AM_ABS, MW_A16, mop_sym(i ? "_first" : "_second", 0, 0, 0));

        if (i == 1u && clobber_flags) {
            mir_emit(mf, block, M65_CMP, AM_IMM, MW_A16, mop_imm(9));
        }

        mir_emit(mf, block, M65_BCS, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(mf, block, M65_BRA, AM_REL, MW_ANY, mop_label(join->id));
    }

    reload = mir_emit(mf, join, M65_LDA, AM_DP, MW_A16, mop_dp(0x0a));
    mir_emit(mf, join, M65_BMI, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(mf, join, M65_EOR, AM_IMM, MW_A16, mop_imm(0x1234));
    mir_emit(mf, done, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (i = 0; i < mf->block_count; ++i) {
        const MirInst *inst;

        for (inst = mf->blocks[i]->first; inst; inst = inst->next) {
            kept_reload |= inst == reload && inst->op == M65_LDA;
        }
    }

    assert(kept_reload == clobber_flags);
    mir_func_destroy(mf);
}

int main(void)
{
    const MirOp loads[] = { M65_LDA, M65_LDX, M65_LDY };
    size_t i;

    for (i = 0; i < sizeof loads / sizeof loads[0]; ++i) {
        test_join(loads[i], AGREE);
        test_join(loads[i], DIFFERENT_WORD);
        test_join(loads[i], ALIASED_WRITE);
        test_join(loads[i], VOLATILE_READ);
        test_join(loads[i], LOOP_BACKEDGE);
    }

    test_join_flags(0);
    test_join_flags(1);
    puts("Branch join register tests passed");
    return 0;
}
