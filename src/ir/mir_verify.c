// Mechanical 65816 MIR verifier checking structure, addressing modes, and M8/M16 state

#include "mir.h"
#include <stdarg.h>
#include <stdlib.h>

typedef struct {
    FILE *err;
    const MirFunc *mf;
    int errors;
} MirVerifier;

static void mv_error(MirVerifier *v, const char *fmt, ...)
{
    va_list args;

    ++v->errors;

    if (!v->err) {
        return;
    }

    fprintf(v->err, "mir verify error in %s: ", v->mf->name);
    va_start(args, fmt);
    vfprintf(v->err, fmt, args);
    va_end(args);
    fputc('\n', v->err);
}

static void check_opnd(MirVerifier *v, uint32_t bid, const MirOpnd *o, const char *what)
{
    if (o->kind == MOP_VREG) {
        if (v->mf->regalloc_done) {
            mv_error(v, "L%u: %s still contains unallocated vreg r%u after regalloc",
                     bid, what, o->vreg);
        } else if (o->vreg == 0 || o->vreg >= v->mf->vreg_count) {
            mv_error(v, "L%u: %s references invalid vreg r%u", bid, what, o->vreg);
        }
    } else if (o->kind == MOP_STACK_SLOT) {
        if (o->slot_id >= v->mf->slot_count) {
            mv_error(v, "L%u: %s references invalid stack slot %u", bid, what, o->slot_id);
        }
    } else if (o->kind == MOP_LABEL) {
        if (o->label_block >= v->mf->block_count) {
            mv_error(v, "L%u: %s targets invalid block L%u", bid, what, o->label_block);
        }
    }
}

static void verify_width_states(MirVerifier *v)
{
    uint32_t n = v->mf->block_count;
    int8_t *in_state; // -1 = unknown, 0 = M16, 1 = M8
    uint32_t *work;
    uint32_t head = 0;
    uint32_t tail = 0;
    uint32_t i;

    if (n == 0) {
        return;
    }

    in_state = malloc(n * sizeof *in_state);
    work = malloc((n * 4u + 16u) * sizeof *work);

    if (!in_state || !work) {
        free(in_state);
        free(work);
        return;
    }

    for (i = 0; i < n; ++i) {
        in_state[i] = -1;
    }

    // Function entry always starts in M16 (A=16-bit, X/Y=16-bit)
    in_state[0] = 0;
    work[tail++] = 0;

    while (head < tail) {
        uint32_t bid = work[head++];
        const MirBlock *b = v->mf->blocks[bid];
        const MirInst *inst;
        int8_t cur = in_state[bid];

        {
            int falls_through = 1;

            for (inst = b->first; inst; inst = inst->next) {
                if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                    cur = 1;
                    continue;
                }

                if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                    cur = 0;
                    continue;
                }

                if (inst->width_req == MW_A8 && cur != 1) {
                    mv_error(v, "L%u: %s requires M8 but accumulator is M16",
                             bid, mir_op_name(inst->op));
                } else if (inst->width_req == MW_A16 && cur != 0) {
                    mv_error(v, "L%u: %s requires M16 but accumulator is M8",
                             bid, mir_op_name(inst->op));
                }

                if ((inst->op == M65_RTS || inst->op == M65_RTL ||
                     inst->op == MP_TAILCALL || inst->op == MP_CALL ||
                     inst->op == M65_JSR || inst->op == M65_JSL) &&
                    cur != 0) {
                    mv_error(v, "L%u: %s reached in M8 mode (ABI requires M16)",
                             bid, mir_op_name(inst->op));
                }

                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                    inst->src.label_block < n) {
                    uint32_t sid = inst->src.label_block;

                    if (in_state[sid] == -1) {
                        in_state[sid] = cur;

                        if (tail < n * 4u + 16u) {
                            work[tail++] = sid;
                        }
                    } else if (in_state[sid] != cur) {
                        mv_error(v, "L%u -> L%u: conflicting M8/M16 width on CFG join", bid, sid);
                    }
                }

                if (mir_op_is_terminator(inst->op)) {
                    falls_through = 0;
                }
            }

            if (falls_through && bid + 1u < n) {
                uint32_t sid = bid + 1u;

                if (in_state[sid] == -1) {
                    in_state[sid] = cur;

                    if (tail < n * 4u + 16u) {
                        work[tail++] = sid;
                    }
                } else if (in_state[sid] != cur) {
                    mv_error(v, "L%u -> L%u: conflicting M8/M16 width on CFG join", bid, sid);
                }
            }
        }
    }

    free(in_state);
    free(work);
}

int mir_func_verify(MirFunc *mf, FILE *err)
{
    MirVerifier v;
    uint32_t bi;

    v.err = err;
    v.mf = mf;
    v.errors = 0;

    if (!mf) {
        return 0;
    }

    if (mf->block_count == 0) {
        mv_error(&v, "MIR function has no basic blocks");
        return 0;
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        const MirInst *inst;
        const MirInst *prev = NULL;
        uint32_t count = 0;

        if (!b) {
            mv_error(&v, "block slot %u is NULL", bi);
            continue;
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->prev != prev) {
                mv_error(&v, "L%u: broken prev pointer at inst %u", bi, inst->id);
            }

            if (!mir_op_mode_valid(inst->op, inst->mode)) {
                mv_error(&v, "L%u: invalid addressing mode %s for opcode %s",
                         bi, mir_mode_name(inst->mode), mir_op_name(inst->op));
            }

            if (inst->src.sym_mod == SYM_MOD_BANK_BASE &&
                (!inst->src.sym || inst->src.offset < 0 || inst->src.offset > 0xFFFF ||
                 (inst->mode != AM_LONG && inst->mode != AM_LONG_X))) {
                mv_error(&v, "L%u: invalid bank-base operand for %s", bi, mir_op_name(inst->op));
            }

            check_opnd(&v, bi, &inst->src, mir_op_name(inst->op));

            if (inst->op == MP_COPY) {
                check_opnd(&v, bi, &inst->dst, "COPY dst");
            }

            prev = inst;
            ++count;
        }

        if (prev != b->last) {
            mv_error(&v, "L%u: b->last does not match list tail", bi);
        }

        if (count != b->inst_count) {
            mv_error(&v, "L%u: inst_count %u does not match actual count %u",
                     bi, b->inst_count, count);
        }
    }

    if (v.errors == 0 && mf->width_placed) {
        mir_func_rebuild_cfg(mf);
        verify_width_states(&v);
    }

    return v.errors == 0;
}
