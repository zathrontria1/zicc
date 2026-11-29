// Private helper inputs can be saved when each field is loaded

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

typedef enum {
    INDEPENDENT,
    VOLATILE_FIELD,
    DESTINATION_IS_POINTER,
    ODD_POINTER,
    LIVE_ACCUMULATOR,
    LIVE_FLAGS
} CopyCase;

static void check_private_copies(CopyCase kind)
{
    MirFunc *mf = mir_func_create("copy_fields", 1);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirInst *other;
    MirInst *store;
    uint8_t pointer = kind == DESTINATION_IS_POINTER ? 2 : kind == ODD_POINTER ? 3 : 14;
    int passed_other = 0;
    int stored_before_other = 0;

    mir_emit(mf, body, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(18));
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(10));
    other = mir_emit(mf, body, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(pointer));
    other->is_volatile = kind == VOLATILE_FIELD;
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(6));
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(10));
    store = mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(4));

    if (kind == LIVE_ACCUMULATOR) {
        mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_output", 0, 0, 0))->is_volatile = 1;
    } else if (kind == LIVE_FLAGS) {
        MirBlock *early = mir_func_add_block(mf, "early");

        mir_emit(mf, body, M65_BEQ, AM_REL, MW_ANY, mop_label(early->id));
        mir_emit(mf, early, M65_RTS, AM_IMP, MW_A16, mop_none());
    }

    mir_emit_call(mf, body, "__mul16x32", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (MirInst *inst = body->first; inst; inst = inst->next) {
        if (inst == other) {
            passed_other = 1;
        }

        if (inst == store) {
            stored_before_other = !passed_other;
        }
    }

    assert(passed_other);
    assert(stored_before_other == (kind == INDEPENDENT));
    mir_func_destroy(mf);
}

static void check_index_operand(MirOp operation, MirOp save, int overlap)
{
    MirFunc *mf = mir_func_create("index_operand", 1);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirInst *high;
    MirInst *combine;
    int swapped = operation != M65_SBC && !overlap;

    mir_emit(mf, body, save, AM_DP, MW_ANY, mop_dp(4));
    mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(8));
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_ADC, AM_DP, MW_A16, mop_dp(10));
    mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_low", 0, 0, 0))->is_volatile = 1;

    if (overlap) {
        mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(3))->is_volatile = 1;
    }

    high = mir_emit(mf, body, M65_LDA, AM_DP, MW_A16, mop_dp(12));
    combine = mir_emit(mf, body, operation, AM_DP, MW_A16, mop_dp(4));
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(combine->op == operation && combine->src.dp_addr == (swapped ? 12u : 4u));
    assert(high->op == (swapped ? (save == M65_STX ? M65_TXA : M65_TYA) : M65_LDA));
    mir_func_destroy(mf);
}

static void check_commutative_store(MirOp op, int read_old_word)
{
    MirFunc *mf = mir_func_create("stage_index", 1);
    MirBlock *b = mir_func_add_block(mf, "entry");
    MirInst *store = mir_emit(mf, b, M65_STA, AM_DP, MW_A16, mop_dp(4));

    mir_emit(mf, b, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, b, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, b, op, AM_DP, MW_A16, mop_dp(4));
    mir_emit(mf, b, M65_STA, AM_ABS, MW_A16, mop_sym("out", 0, 0, 0))->is_volatile = 1;

    if (read_old_word) {
        mir_emit(mf, b, M65_LDA, AM_DP, MW_A16, mop_dp(4));
    }

    mir_emit(mf, b, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(store->op == (op == M65_SBC || read_old_word ? M65_STA : M65_STX));
    mir_func_destroy(mf);
}

int main(void)
{
    check_commutative_store(M65_ADC, 0);
    check_commutative_store(M65_ADC, 1);
    check_commutative_store(M65_SBC, 0);

    for (CopyCase kind = INDEPENDENT; kind <= LIVE_FLAGS; ++kind) {
        check_private_copies(kind);
    }

    check_index_operand(M65_ADC, M65_STX, 0);
    check_index_operand(M65_EOR, M65_STY, 0);
    check_index_operand(M65_AND, M65_STX, 0);
    check_index_operand(M65_ORA, M65_STY, 0);
    check_index_operand(M65_SBC, M65_STX, 0);
    check_index_operand(M65_ADC, M65_STY, 1);
    puts("test_private_copies: OK");
    return 0;
}
