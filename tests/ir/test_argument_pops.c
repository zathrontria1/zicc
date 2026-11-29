// Check live return registers and flags while removing outgoing arguments

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_pops(MirOp reload, int bytes, uint32_t live, int forced_y, MirOp expected)
{
    IrFunc *f = ir_func_create("pop_arguments", IR_VOID, AS_NONE);
    MirFunc *mf = mir_func_create("pop_arguments", 1);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirInst *adjust;
    unsigned pops = 0;
    int delta = 0;

    mf->ir_func = f;
    mf->saves_y = 1;
    mf->force_y_frame = (uint8_t)forced_y;

    for (int i = 0; i < bytes; i += 2) {
        mir_emit(mf, body, M65_PEA, AM_IMM, MW_ANY, mop_imm(123));
    }

    mir_emit_call(mf, body, "_wide_result", 0, MR_A | MR_X | MR_FLAGS | MR_MEM);
    mir_emit(mf, body, M65_STA, AM_DP, MW_A16, mop_dp(2));
    mir_emit(mf, body, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(mf, body, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(mf, body, M65_ADC, AM_IMM, MW_A16, mop_imm(bytes));
    adjust = mir_emit(mf, body, M65_TCS, AM_IMP, MW_A16, mop_none());
    adjust->stack_delta = (int16_t)bytes;
    mir_emit(mf, body, reload, AM_DP, reload == M65_LDA ? MW_A16 : MW_ANY, mop_dp(2));

    if (live & MR_A) {
        mir_emit(mf, body, M65_STA, AM_ABS, MW_A16, mop_sym("_a", 0, 0, 0));
    }

    if (live & MR_X) {
        mir_emit(mf, body, M65_STX, AM_ABS, MW_ANY, mop_sym("_x", 0, 0, 0));
    }

    if (live & MR_Y) {
        mir_emit(mf, body, M65_STY, AM_ABS, MW_ANY, mop_sym("_y", 0, 0, 0));
    }

    if (live & MR_C) {
        MirBlock *early = mir_func_add_block(mf, "early");

        mir_emit(mf, body, M65_BCS, AM_REL, MW_ANY, mop_label(early->id));
        mir_emit(mf, early, M65_INC, AM_ABS, MW_A16, mop_sym("_carried", 0, 0, 0));
        mir_emit(mf, early, M65_RTS, AM_IMP, MW_A16, mop_none());
    }

    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));

    for (MirInst *inst = body->first; inst; inst = inst->next) {
        delta += inst->stack_delta;

        if (inst->op == M65_PLX || inst->op == M65_PLY) {
            assert(inst->op == expected);
            ++pops;
        }
    }

    assert(delta == 0 && pops == (expected == M65_NOP ? 0u : (unsigned)bytes / 2u));
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

typedef enum { UNUSED_VALUE, LIVE_A, LIVE_FLAGS, VOLATILE_SOURCE } PushEffect;

static void check_push(MirOp op, MirMode mode, MirWidthReq width, PushEffect effect, MirOp expected)
{
    MirFunc *mf = mir_func_create("push_argument", 1);
    MirBlock *body = mir_func_add_block(mf, "body");
    MirOpnd value = mode == AM_DP ? mop_dp(8) : mode == AM_IMM ? mop_imm(0x8123) : mop_none();
    MirInst *source = mir_emit(mf, body, op, mode, width, value);
    MirInst *push = mir_emit(mf, body, M65_PHA, AM_IMP, width, mop_none());

    if (effect == LIVE_A) {
        mir_emit(mf, body, M65_STA, AM_ABS, width, mop_sym("_live", 0, 0, 0));
    } else if (effect == LIVE_FLAGS) {
        mir_emit(mf, body, M65_PHP, AM_IMP, MW_ANY, mop_none());
        mir_emit(mf, body, M65_PLP, AM_IMP, MW_ANY, mop_none());
    } else if (effect == VOLATILE_SOURCE) {
        source->is_volatile = 1;
    }

    mir_emit(mf, body, M65_PLA, AM_IMP, width, mop_none());
    mir_emit(mf, body, M65_RTS, AM_IMP, MW_A16, mop_none());
    mir_peephole_optimize(mf, NULL);
    assert(mir_func_verify(mf, stderr));
    assert(push->op == expected && push->stack_delta == (width == MW_A8 ? -1 : -2));

    if (expected == M65_PEI || expected == M65_PEA) {
        assert(push->mode == (expected == M65_PEI ? AM_IND_DP : AM_IMM));
        assert(push->src.kind == value.kind && push->src.imm == value.imm && push->src.dp_addr == value.dp_addr);
    }

    mir_func_destroy(mf);
}

int main(void)
{
    check_pops(M65_LDA, 2, MR_A | MR_Y, 0, M65_PLX);
    check_pops(M65_LDA, 4, MR_A | MR_X, 0, M65_PLY);
    check_pops(M65_LDA, 6, MR_A | MR_X, 0, M65_PLY);
    check_pops(M65_LDY, 4, MR_X | MR_Y, 0, M65_PLY);
    check_pops(M65_LDX, 4, MR_X | MR_Y, 0, M65_PLX);
    check_pops(M65_LDA, 4, MR_A | MR_X | MR_Y, 0, M65_NOP);
    check_pops(M65_LDY, 4, MR_A | MR_X | MR_Y, 0, M65_NOP);
    check_pops(M65_LDA, 4, MR_A | MR_X | MR_C, 0, M65_NOP);
    check_pops(M65_LDA, 4, MR_A | MR_X, 1, M65_NOP);
    check_push(M65_LDA, AM_IMM, MW_A16, UNUSED_VALUE, M65_PEA);
    check_push(M65_LDA, AM_DP, MW_A16, UNUSED_VALUE, M65_PEI);
    check_push(M65_TYA, AM_IMP, MW_A16, UNUSED_VALUE, M65_PHY);
    check_push(M65_TXA, AM_IMP, MW_A16, UNUSED_VALUE, M65_PHX);
    check_push(M65_LDA, AM_DP, MW_A16, LIVE_A, M65_PHA);
    check_push(M65_TYA, AM_IMP, MW_A16, LIVE_FLAGS, M65_PHA);
    check_push(M65_LDA, AM_DP, MW_A16, VOLATILE_SOURCE, M65_PHA);
    check_push(M65_LDA, AM_IMM, MW_A8, UNUSED_VALUE, M65_PHA);
    puts("test_argument_pops: OK");
    return 0;
}
