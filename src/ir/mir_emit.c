// Structured ca65 assembly emitter for 65816 MIR functions

#include "ir_backend.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const MirFunc *mf;
    const Parser *parser;
    const IrEmitCallbacks *cb;
    void *cb_ctx;
    unsigned *block_labels;
    unsigned *jtab_labels;
    const char *unit;
} EmitCtx;

static void emit_fmt(EmitCtx *ec, const char *fmt, ...)
{
    char buf[512];
    va_list args;
    int n;

    va_start(args, fmt);
    n = vsnprintf(buf, sizeof buf, fmt, args);
    va_end(args);

    if (n > 0 && ec->cb && ec->cb->append_asm) {
        size_t len = (size_t)n < sizeof buf ? (size_t)n : sizeof buf - 1u;

        ec->cb->append_asm(ec->cb_ctx, buf, len);
    }
}

static void format_dp_name(EmitCtx *ec, uint8_t dp_addr, int with_prefix, char *out, size_t cap)
{
    const char *pfx = with_prefix ? "z:" : "";

    if (dp_addr >= 2u && dp_addr < 34u) {
        if (ec->cb && ec->cb->need_arithmetic) {
            ec->cb->need_arithmetic(ec->cb_ctx);
        }

        if (dp_addr == 2u) {
            snprintf(out, cap, "%s__arith_lhs", pfx);
        } else if (dp_addr == 6u) {
            snprintf(out, cap, "%s__arith_rhs", pfx);
        } else if (dp_addr < 6u) {
            snprintf(out, cap, "%s__arith_lhs+%u", pfx, (unsigned)(dp_addr - 2u));
        } else if (dp_addr < 10u) {
            snprintf(out, cap, "%s__arith_rhs+%u", pfx, (unsigned)(dp_addr - 6u));
        } else {
            snprintf(out, cap, "%s__arith_lhs+%u", pfx, (unsigned)(dp_addr - 2u));
        }
    } else {
        snprintf(out, cap, "%s$%02X", pfx, (unsigned)dp_addr);
    }
}

static void format_sym_expr(const MirOpnd *o, char *out, size_t cap)
{
    if (o->offset > 0) {
        snprintf(out, cap, "%s+$%04X", o->sym, (unsigned)o->offset);
    } else if (o->offset < 0) {
        snprintf(out, cap, "%s-$%04X", o->sym, (unsigned)(-o->offset));
    } else {
        snprintf(out, cap, "%s", o->sym);
    }
}

static int is_long_call_target(const Parser *p, const char *name, int explicit_long)
{
    const char *list;
    int far_call;
    size_t n;

    if (explicit_long) {
        return 1;
    }

    if (!p || !name) {
        return 0;
    }

    list = p->long_calls;
    far_call = p->long_return || !strcmp(name, "main");
    n = strlen(name);

    if (p->source_lto) {
        const Function *f;

        for (f = p->functions; f; f = f->next) {
            if (!strcmp(f->symbol->asm_name, name) && !f->symbol->inline_omit &&
                (!f->symbol->inline_hint || f->symbol->internal || f->symbol->inline_external)) {
                list = NULL;
                break;
            }
        }
    }

    while (list && *list) {
        const char *end = strchr(list, ',');
        size_t len = end ? (size_t)(end - list) : strlen(list);

        if (len == n && !strncmp(list, name, n)) {
            far_call = 1;
            break;
        }

        list = end ? end + 1 : NULL;
    }

    return far_call;
}

static const char *invert_branch_op(MirOp op)
{
    switch (op) {
    case M65_BEQ:
        return "bne";
    case M65_BNE:
        return "beq";
    case M65_BCC:
        return "bcs";
    case M65_BCS:
        return "bcc";
    case M65_BMI:
        return "bpl";
    case M65_BPL:
        return "bmi";
    case M65_BVC:
        return "bvs";
    case M65_BVS:
        return "bvc";
    default:
        return NULL;
    }
}

static void emit_inst(EmitCtx *ec, const MirInst *inst, int cur_m8)
{
    char opnd[256];
    const char *mnem;

    if (inst->op == MP_UNREACHABLE) {
        return;
    }

    if (inst->op == MP_COMMENT) {
        if (inst->text) {
            emit_fmt(ec, "; %s\n", inst->text);
        }

        return;
    }

    if (inst->op == MP_RAW) {
        if (inst->text) {
            emit_fmt(ec, "%s\n", inst->text);
        }

        return;
    }

    if (inst->op == MP_INLINE_MARK) {
        const char *callee = inst->text ? inst->text : "fn";

        emit_fmt(ec, "; inlined call: %s %s\n", ec->mf->name, callee);
        emit_fmt(ec, ".export __inlined_%s_%u_%s\n", ec->unit, inst->aux, callee);
        emit_fmt(ec, "__inlined_%s_%u_%s:\n", ec->unit, inst->aux, callee);
        return;
    }

    if (inst->op == MP_MVN) {
        emit_fmt(ec, "    mvn %s, %s\n", inst->text ? inst->text : "#$7E",
                 inst->text2 ? inst->text2 : "#$7E");
        return;
    }

    if (inst->op == MP_CALL) {
        const char *target = inst->text ? inst->text : inst->src.sym;

        if (is_long_call_target(ec->parser, target, inst->is_long_call)) {
            emit_fmt(ec, "    jsl %s\n", target);
        } else {
            emit_fmt(ec, "    jsr .loword(%s)\n", target);
        }

        return;
    }

    if (inst->op == MP_TAILCALL) {
        const char *target = inst->text ? inst->text : inst->src.sym;

        if (is_long_call_target(ec->parser, target, inst->is_long_call)) {
            emit_fmt(ec, "    jml %s\n", target);
        } else {
            emit_fmt(ec, "    jmp .loword(%s)\n", target);
        }

        return;
    }

    if (inst->op == M65_RTI && ec->mf->is_interrupt) {
        emit_fmt(ec, "    jmp .loword(__return_%s)\n", ec->mf->name);
        return;
    }

    mnem = mir_op_name(inst->op);

    if (inst->mode == AM_IMP) {
        emit_fmt(ec, "    %s\n", mnem);
        return;
    }

    if (inst->mode == AM_ACC) {
        emit_fmt(ec, "    %s a\n", mnem);
        return;
    }

    if (inst->mode == AM_REL) {
        unsigned lbl = ec->block_labels[inst->src.label_block];
        const char *inv = invert_branch_op(inst->op);

        if (inst->op == M65_BRA) {
            emit_fmt(ec, "    jmp .loword(__cg_%s_%u)\n", ec->unit, lbl);
        } else if (inv) {
            // Emit long-safe inverted branch over jmp; relax.c folds in-range targets to short
            emit_fmt(ec, "    %s :+\n    jmp .loword(__cg_%s_%u)\n:\n", inv, ec->unit, lbl);
        } else {
            emit_fmt(ec, "    %s __cg_%s_%u\n", mnem, ec->unit, lbl);
        }

        return;
    }

    if (inst->op == M65_PEA) {
        if (inst->src.kind == MOP_LABEL) {
            unsigned lbl = ec->block_labels[inst->src.label_block];

            if (inst->aux == 1u) {
                emit_fmt(ec, "    pea .loword(__cg_%s_%u-1)\n", ec->unit, lbl);
            } else {
                emit_fmt(ec, "    pea .loword(__cg_%s_%u)\n", ec->unit, lbl);
            }
        } else if (inst->src.sym) {
            char sym_expr[200];

            format_sym_expr(&inst->src, sym_expr, sizeof sym_expr);

            if (inst->src.sym_mod == SYM_MOD_LOWORD) {
                emit_fmt(ec, "    pea .loword(%s)\n", sym_expr);
            } else if (inst->src.sym_mod == SYM_MOD_BANKBYTE) {
                emit_fmt(ec, "    pea .bankbyte(%s)\n", sym_expr);
            } else if (inst->src.sym_mod == SYM_MOD_HIWORD) {
                emit_fmt(ec, "    pea .hiword(%s)\n", sym_expr);
            } else {
                emit_fmt(ec, "    pea %s\n", sym_expr);
            }
        } else {
            emit_fmt(ec, "    pea $%04X\n", (unsigned)(inst->src.imm & 0xFFFF));
        }

        return;
    }

    if (inst->mode == AM_IMM) {
        if (inst->src.sym) {
            char sym_expr[200];

            format_sym_expr(&inst->src, sym_expr, sizeof sym_expr);

            if (inst->src.sym_mod == SYM_MOD_LOWORD) {
                snprintf(opnd, sizeof opnd, "#.loword(%s)", sym_expr);
            } else if (inst->src.sym_mod == SYM_MOD_BANKBYTE) {
                snprintf(opnd, sizeof opnd, "#.bankbyte(%s)", sym_expr);
            } else if (inst->src.sym_mod == SYM_MOD_HIWORD) {
                snprintf(opnd, sizeof opnd, "#.hiword(%s)", sym_expr);
            } else {
                snprintf(opnd, sizeof opnd, "#%s", sym_expr);
            }
        } else if (inst->op == M65_SEP || inst->op == M65_REP) {
            snprintf(opnd, sizeof opnd, "#$%02X", (unsigned)(inst->src.imm & 0xFF));
        } else if (cur_m8 && inst->width_req == MW_A8) {
            snprintf(opnd, sizeof opnd, "#$%02X", (unsigned)(inst->src.imm & 0xFF));
        } else {
            snprintf(opnd, sizeof opnd, "#$%04X", (unsigned)(inst->src.imm & 0xFFFF));
        }

        emit_fmt(ec, "    %s %s\n", mnem, opnd);

        if (inst->op == M65_SEP && (inst->src.imm & 0x20)) {
            emit_fmt(ec, ".a8\n");
        } else if (inst->op == M65_REP && (inst->src.imm & 0x20)) {
            emit_fmt(ec, ".a16\n");
        }

        return;
    }

    if (inst->mode == AM_STACK) {
        emit_fmt(ec, "    %s %d,s\n", mnem, inst->src.imm);
        return;
    }

    if (inst->mode == AM_DP || inst->mode == AM_DP_X || inst->mode == AM_DP_Y) {
        if (inst->src.kind == MOP_DP_SLOT) {
            format_dp_name(ec, inst->src.dp_addr, 1, opnd, sizeof opnd);
        } else {
            char sym_expr[200];

            format_sym_expr(&inst->src, sym_expr, sizeof sym_expr);
            snprintf(opnd, sizeof opnd, "z:%s", sym_expr);
        }

        if (inst->mode == AM_DP_X) {
            emit_fmt(ec, "    %s %s,x\n", mnem, opnd);
        } else if (inst->mode == AM_DP_Y) {
            emit_fmt(ec, "    %s %s,y\n", mnem, opnd);
        } else {
            emit_fmt(ec, "    %s %s\n", mnem, opnd);
        }

        return;
    }

    if (inst->mode == AM_ABS || inst->mode == AM_ABS_X || inst->mode == AM_ABS_Y) {
        char sym_expr[200];

        if (inst->src.sym) {
            format_sym_expr(&inst->src, sym_expr, sizeof sym_expr);

            if (inst->src.sym[0] == '$') {
                snprintf(opnd, sizeof opnd, "a:%s", sym_expr);
            } else {
                snprintf(opnd, sizeof opnd, "a:.loword(%s)", sym_expr);
            }
        } else {
            snprintf(opnd, sizeof opnd, "a:$%04X", (unsigned)(inst->src.imm & 0xFFFF));
        }

        if (inst->mode == AM_ABS_X) {
            emit_fmt(ec, "    %s %s,x\n", mnem, opnd);
        } else if (inst->mode == AM_ABS_Y) {
            emit_fmt(ec, "    %s %s,y\n", mnem, opnd);
        } else {
            emit_fmt(ec, "    %s %s\n", mnem, opnd);
        }

        return;
    }

    if (inst->mode == AM_LONG || inst->mode == AM_LONG_X) {
        char sym_expr[200];

        if (inst->src.sym_mod == SYM_MOD_BANK_BASE) {
            if (inst->src.offset) {
                snprintf(opnd, sizeof opnd, "f:.bankbyte(%s)*$10000+$%04X", inst->src.sym,
                         (unsigned)inst->src.offset);
            } else {
                snprintf(opnd, sizeof opnd, "f:.bankbyte(%s)*$10000", inst->src.sym);
            }
        } else if (inst->src.sym) {
            format_sym_expr(&inst->src, sym_expr, sizeof sym_expr);
            snprintf(opnd, sizeof opnd, "f:%s", sym_expr);
        } else {
            snprintf(opnd, sizeof opnd, "f:$%06X", (unsigned)(inst->src.imm & 0xFFFFFF));
        }

        if (inst->mode == AM_LONG_X) {
            emit_fmt(ec, "    %s %s,x\n", mnem, opnd);
        } else {
            emit_fmt(ec, "    %s %s\n", mnem, opnd);
        }

        return;
    }

    if (inst->mode == AM_IND_LONG || inst->mode == AM_IND_LONG_Y) {
        if (inst->src.kind == MOP_SYM && inst->src.sym) {
            format_sym_expr(&inst->src, opnd, sizeof opnd);
        } else {
            format_dp_name(ec, inst->src.dp_addr, 0, opnd, sizeof opnd);
        }

        if (inst->mode == AM_IND_LONG_Y) {
            emit_fmt(ec, "    %s [%s],y\n", mnem, opnd);
        } else {
            emit_fmt(ec, "    %s [%s]\n", mnem, opnd);
        }

        return;
    }

    if (inst->mode == AM_IND_DP || inst->mode == AM_IND_DP_Y) {
        if (inst->src.kind == MOP_SYM && inst->src.sym) {
            format_sym_expr(&inst->src, opnd, sizeof opnd);
        } else {
            format_dp_name(ec, inst->src.dp_addr, 0, opnd, sizeof opnd);
        }

        if (inst->mode == AM_IND_DP_Y) {
            emit_fmt(ec, "    %s (%s),y\n", mnem, opnd);
        } else {
            emit_fmt(ec, "    %s (%s)\n", mnem, opnd);
        }

        return;
    }

    if (inst->mode == AM_IND_STACK_Y) {
        emit_fmt(ec, "    %s (%d,s),y\n", mnem, inst->src.imm);
        return;
    }

    if (inst->mode == AM_IND_ABS_X) {
        uint32_t tid = (uint32_t)inst->src.imm;

        emit_fmt(ec, "    %s (.loword(__cg_%s_%u),x)\n", mnem, ec->unit, ec->jtab_labels[tid]);
        return;
    }
}

// Later passes can narrow a load or replace it with a register transfer
static int reads_word(const MirInst *inst, int m8)
{
    if (inst->is_volatile || inst->mode == AM_IMM || inst->mode == AM_IMP || inst->mode == AM_ACC) {
        return 0;
    }

    switch (inst->op) {
    case M65_LDX:
    case M65_LDY:
    case M65_CPX:
    case M65_CPY:
        return 1;
    case M65_LDA:
    case M65_ADC:
    case M65_SBC:
    case M65_AND:
    case M65_ORA:
    case M65_EOR:
    case M65_CMP:
    case M65_BIT:
        return !m8 && inst->width_req == MW_A16;
    default:
        return 0;
    }
}

void mir_emit_function(const MirFunc *mf, const Parser *p, const IrEmitCallbacks *cb, void *ctx)
{
    EmitCtx ec;
    uint32_t bi;
    unsigned read_index = 0;
    const char *seg = (mf->is_interrupt && mf->interrupt_kind == INT_NMI) ? "NMI_USER" : "CODE";

    ec.mf = mf;
    ec.parser = p;
    ec.cb = cb;
    ec.cb_ctx = ctx;
    ec.unit = (p && p->unit[0]) ? p->unit : "unit";
    ec.block_labels = calloc(mf->block_count ? mf->block_count : 1u, sizeof *ec.block_labels);

    if (!ec.block_labels) {
        fputs("zicc: out of memory in mir_emit_function\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        ec.block_labels[bi] = (cb && cb->alloc_label) ? cb->alloc_label(ctx) : (bi + 1u);
    }

    ec.jtab_labels = calloc(mf->jump_table_count ? mf->jump_table_count : 1u, sizeof *ec.jtab_labels);

    if (!ec.jtab_labels) {
        fputs("zicc: out of memory in mir_emit_function\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (bi = 0; bi < mf->jump_table_count; ++bi) {
        ec.jtab_labels[bi] = (cb && cb->alloc_label) ? cb->alloc_label(ctx) : (mf->block_count + bi + 1u);
    }

    emit_fmt(&ec, ".segment \"%s\"\n", seg);
    emit_fmt(&ec, ".export %s\n", mf->name);
    emit_fmt(&ec, "%s:\n", mf->name);

    if (mf->is_interrupt) {
        static const char *const names[] = {"", "nmi", "irq", "brk", "cop"};

        if (mf->interrupt_kind >= 1 && mf->interrupt_kind <= 4) {
            emit_fmt(&ec, ".export __vector_%s := %s\n", names[mf->interrupt_kind], mf->name);
        }

        if (mf->interrupt_kind == INT_NMI) {
            emit_fmt(&ec, ".export __nmi_entry := %s\n", mf->name);
        }

        emit_fmt(&ec, "    jml __interrupt_body_%s\n__interrupt_body_%s:\n", mf->name, mf->name);
        emit_fmt(&ec, "    rep #$30\n    pha\n    phx\n    phy\n    phd\n    pea $0000\n"
                      "    pld\n    phb\n    sep #$20\n.a8\n    lda #$7E\n    pha\n"
                      "    plb\n    rep #$20\n.a16\n");

        if (mf->ir_func && mf->ir_func->uses_wide) {
            emit_fmt(&ec, "    cld\n");
        }
    }

    {
        int asm_m8 = 0;

        for (bi = 0; bi < mf->block_count; ++bi) {
            const MirBlock *b = mf->blocks[bi];
            const MirInst *inst;
            int cur_m8 = b->entry_m8 ? 1 : 0;

            if (bi > 0) {
                emit_fmt(&ec, "__cg_%s_%u = *\n", ec.unit, ec.block_labels[bi]);
            }

            // Keep ca65's linear .a8/.a16 directive synchronized with each block's entry width
            if (cur_m8 != asm_m8) {
                emit_fmt(&ec, "%s\n", cur_m8 ? ".a8" : ".a16");
                asm_m8 = cur_m8;
            }

            for (inst = b->first; inst; inst = inst->next) {
                if (inst->op == M65_BRA && inst->mode == AM_REL &&
                    inst->src.kind == MOP_LABEL && inst->src.label_block == bi + 1u &&
                    inst->next == NULL) {
                    continue;
                }

                if (inst->op == M65_SEP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                    cur_m8 = 1;
                    asm_m8 = 1;
                } else if (inst->op == M65_REP && inst->mode == AM_IMM && (inst->src.imm & 0x20)) {
                    cur_m8 = 0;
                    asm_m8 = 0;
                }

                if (inst->src.ignored_read_byte && reads_word(inst, cur_m8)) {
                    const char *lane = inst->src.ignored_read_byte == MIR_IGNORE_HIGH ? "hi" : "lo";

                    emit_fmt(&ec, "__zicc_ignore_read_%s_%s_%u_%u:\n",
                             lane, ec.unit, ec.block_labels[0], ++read_index);
                }

                emit_inst(&ec, inst, cur_m8);
            }
        }

        if (asm_m8 != 0) {
            emit_fmt(&ec, ".a16\n");
        }
    }

    for (bi = 0; bi < mf->jump_table_count; ++bi) {
        const MirJumpTable *jt = &mf->jump_tables[bi];

        emit_fmt(&ec, "__cg_%s_%u:\n", ec.unit, ec.jtab_labels[bi]);

        for (uint32_t ei = 0; ei < jt->count; ++ei) {
            uint32_t target = jt->targets[ei]->id;

            emit_fmt(&ec, "    .word .loword(__cg_%s_%u)\n", ec.unit, ec.block_labels[target]);
        }
    }

    if (mf->is_interrupt) {
        emit_fmt(&ec, "__return_%s = *\n", mf->name);

        if (mf->interrupt_kind == INT_NMI) {
            emit_fmt(&ec, "__size_%s = * - %s\n.segment \"NMI_END\"\n", mf->name, mf->name);
        }

        emit_fmt(&ec, "    plb\n    pld\n    ply\n    plx\n    pla\n    rti\n");

        if (mf->interrupt_kind != INT_NMI) {
            emit_fmt(&ec, "__size_%s = * - %s\n", mf->name, mf->name);
        }
    } else {
        emit_fmt(&ec, "__size_%s = * - %s\n", mf->name, mf->name);
    }

    if (mf->rodata_count > 0) {
        uint32_t ri;

        emit_fmt(&ec, ".segment \"RODATA\"\n");

        for (ri = 0; ri < mf->rodata_count; ++ri) {
            const MirRodataTable *tbl = &mf->rodata_tables[ri];
            emit_fmt(&ec, "%s:\n", tbl->name);

            for (size_t i = 0; i < tbl->len; ++i) {
                emit_fmt(&ec, "%s$%02X", i % 32u ? "," : "    .byte ", (unsigned)tbl->bytes[i]);

                if (i % 32u == 31u || i + 1u == tbl->len) {
                    emit_fmt(&ec, "\n");
                }
            }
        }

        emit_fmt(&ec, ".segment \"%s\"\n", seg);
    }

    if (!mf->has_unknown_call && !mf->is_interrupt && cb && cb->record_dp_summary &&
        (!p || !p->no_dp_summaries)) {
        char sym_name[140];

        snprintf(sym_name, sizeof sym_name, "%s", mf->name);
        cb->record_dp_summary(ctx, sym_name, mf->dp_used_mask & 0xFFFFu);
    }

    free(ec.block_labels);
    free(ec.jtab_labels);
}
