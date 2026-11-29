// Select MIR for private known-bank loop entries

#include "mir_bank.h"

typedef struct {
    MirFunc *function;
    MirBlock *block;
    MirWidthReq width;
} BankMir;

static BankMir create_bank_mir(const char *name, int long_return, unsigned frame_bytes)
{
    BankMir out = {mir_func_create(name, 0), NULL, MW_A16};

    out.function->is_internal = 1;
    out.function->is_long_return = (uint8_t)long_return;
    out.function->saves_y = 1;
    out.function->regalloc_done = 1;
    out.function->width_placed = 1;
    out.function->frame_lowered = 1;
    out.function->frame_bytes = frame_bytes;
    return out;
}

static MirBlock *bank_block(BankMir *out, const char *name, int m8)
{
    MirBlock *block = mir_func_add_block(out->function, name);

    block->entry_m8 = (uint8_t)m8;
    block->exit_m8 = (uint8_t)m8;
    return block;
}

static void bank_at(BankMir *out, MirBlock *block)
{
    out->block = block;
    out->width = block->entry_m8 ? MW_A8 : MW_A16;
}

static void bank_inst(BankMir *out, MirOp op, MirMode mode, MirOpnd operand)
{
    mir_emit(out->function, out->block, op, mode, out->width, operand);
}

static void bank_implied(BankMir *out, MirOp op)
{
    bank_inst(out, op, AM_IMP, mop_none());
}

static void bank_immediate(BankMir *out, MirOp op, unsigned value)
{
    bank_inst(out, op, AM_IMM, mop_imm((int32_t)value));
}

static void bank_branch(BankMir *out, MirOp op, MirBlock *target)
{
    bank_inst(out, op, AM_REL, mop_label(target->id));
}

static void bank_width(BankMir *out, int m8)
{
    mir_emit(out->function, out->block, m8 ? M65_SEP : M65_REP, AM_IMM, MW_ANY, mop_imm(0x20));
    out->width = m8 ? MW_A8 : MW_A16;
    out->block->exit_m8 = (uint8_t)m8;
}

static void bank_indexed(BankMir *out, MirOp op, const char *rom_symbol, int in_x, unsigned offset)
{
    if (rom_symbol) {
        MirOpnd operand = mop_sym(rom_symbol, (int32_t)offset, 0, 1);

        operand.sym_mod = SYM_MOD_BANK_BASE;
        bank_inst(out, op, AM_LONG_X, operand);
    } else {
        bank_inst(out, op, in_x ? AM_ABS_X : AM_ABS_Y, mop_imm((int32_t)offset));
    }
}

static void bank_cursor(BankMir *out, MirOp op, const char *rom_symbol, int x, int cursor)
{
    int in_x = x == cursor;

    bank_indexed(out, op, in_x ? rom_symbol : NULL, in_x, 0);
}

static int same_loop_test(const LoopPredicate *a, const LoopPredicate *b)
{
    if (a->kind != b->kind) {
        return 0;
    }

    if (a->kind == LOOP_TEST) {
        return a->reg == b->reg;
    }

    return (a->reg == b->reg && a->other == b->other) ||
           (a->reg == b->other && a->other == b->reg);
}

static void select_loop_test(BankMir *out, const char *rom_symbol, int x,
                             const LoopPredicate *test, int *cached, int *zero_flags)
{
    if (*cached != test->reg) {
        bank_cursor(out, M65_LDA, rom_symbol, x, test->reg);
        *cached = test->reg;
        *zero_flags = 1;
    }

    if (test->kind == LOOP_COMPARE) {
        bank_cursor(out, M65_CMP, rom_symbol, x, test->other);
        *zero_flags = 0;
    } else if (!*zero_flags) {
        bank_immediate(out, M65_CMP, 0);
        *zero_flags = 1;
    }
}

static MirOp loop_alu(int op)
{
    switch (op) {
    case '+': return M65_ADC;
    case '-': return M65_SBC;
    case '&': return M65_AND;
    case '|': return M65_ORA;
    default: return M65_EOR;
    }
}

static void select_loop_body(BankMir *out, const char *rom_symbol, const BankLoopPlan *plan,
                             int cached)
{
    int x = plan->cursor_x;

    for (unsigned i = 0; i < plan->instruction_count; ++i) {
        const LoopInstruction *inst = &plan->instructions[i];

        switch (inst->kind) {
        case LOOP_LOAD:
            if (cached != inst->reg) {
                bank_cursor(out, M65_LDA, rom_symbol, x, inst->reg);
            }

            cached = inst->reg;
            break;
        case LOOP_STORE:
            bank_cursor(out, M65_STA, rom_symbol, x, inst->reg);
            cached = -1;
            break;
        case LOOP_STEP:
            if (inst->reg == x) {
                bank_implied(out, inst->op > 0 ? M65_INX : M65_DEX);
            } else {
                bank_implied(out, inst->op > 0 ? M65_INY : M65_DEY);
            }

            if (cached == inst->reg) {
                cached = -1;
            }

            break;
        case LOOP_LITERAL:
            bank_immediate(out, M65_LDA, inst->value);
            cached = -1;
            break;
        case LOOP_ALU:
            if (inst->op == '+' || inst->op == '-') {
                bank_implied(out, inst->op == '+' ? M65_CLC : M65_SEC);
            }

            bank_immediate(out, loop_alu(inst->op), inst->value);
            cached = -1;
            break;
        case LOOP_SAVE:
        case LOOP_RESTORE:
            bank_implied(out, M65_XBA);
            cached = -1;
            break;
        }
    }
}

static void select_loop_count(BankMir *out, unsigned coefficient, unsigned constant)
{
    int32_t factor = (int16_t)coefficient;
    unsigned magnitude = (unsigned)(factor < 0 ? -factor : factor);

    bank_implied(out, M65_TXA);
    bank_implied(out, M65_SEC);
    bank_inst(out, M65_SBC, AM_STACK, mop_imm(1));

    if (magnitude > 1) {
        unsigned bit = 1;

        bank_implied(out, M65_PHA);

        while (bit <= magnitude / 2) {
            bit *= 2;
        }

        for (bit /= 2; bit; bit /= 2) {
            bank_inst(out, M65_ASL, AM_ACC, mop_none());

            if (magnitude & bit) {
                bank_implied(out, M65_CLC);
                bank_inst(out, M65_ADC, AM_STACK, mop_imm(1));
            }
        }

        bank_implied(out, M65_PLX);
    }

    if (factor < 0) {
        bank_immediate(out, M65_EOR, 0xFFFF);
        bank_inst(out, M65_INC, AM_ACC, mop_none());
    }

    if (constant) {
        bank_implied(out, M65_CLC);
        bank_immediate(out, M65_ADC, constant);
    }
}

static void select_narrow_result(BankMir *out, Type type)
{
    MirBlock *converted;

    if (type.pointers || type.base != TY_CHAR) {
        return;
    }

    bank_immediate(out, M65_AND, 0x00FF);

    if (!type.is_bool && type.is_unsigned) {
        return;
    }

    converted = bank_block(out, "converted", 0);

    if (type.is_bool) {
        bank_branch(out, M65_BEQ, converted);
        bank_immediate(out, M65_LDA, 1);
    } else {
        bank_immediate(out, M65_CMP, 0x0080);
        bank_branch(out, M65_BCC, converted);
        bank_immediate(out, M65_ORA, 0xFF00);
    }

    bank_at(out, converted);
}

MirFunc *mir_select_bank_loop(const char *name, const char *rom_symbol, const BankLoopPlan *plan,
                             int long_return)
{
    BankMir out = create_bank_mir(name, long_return, plan->coefficient ? 2 : 0);
    MirBlock *entry = bank_block(&out, "entry", 0);
    MirBlock *loop = bank_block(&out, "loop", 1);
    MirBlock *end = bank_block(&out, "end", 1);
    MirBlock *flags = NULL;
    int x = plan->cursor_x;
    int cached = -1;
    int zero_flags = 0;
    int reload = 0;

    if (plan->result_test) {
        flags = bank_block(&out, "result_flags", 1);
    }

    bank_at(&out, entry);
    bank_implied(&out, M65_PHY);

    if (plan->coefficient) {
        bank_implied(&out, plan->parameter_x == 0 ? M65_PHX : M65_PHA);
    }

    if (plan->parameter_x == 0) {
        bank_implied(&out, M65_TAY);
    } else {
        bank_implied(&out, M65_TXY);
        bank_implied(&out, M65_TAX);
    }

    bank_width(&out, 1);
    bank_at(&out, loop);

    if (plan->predicate_count) {
        for (unsigned i = 0; i < plan->predicate_count; ++i) {
            const LoopPredicate *test = &plan->predicates[i];
            int same = plan->result_test && same_loop_test(test, plan->result_test);

            select_loop_test(&out, rom_symbol, x, test, &cached, &zero_flags);
            bank_branch(&out, test->op == TOK_EQ ? M65_BNE : M65_BEQ, same ? flags : end);

            if (plan->result_test && !same && test->reg != plan->result_test->reg) {
                reload = 1;
            }
        }
    } else {
        bank_cursor(&out, M65_LDA, rom_symbol, x, plan->sentinel);
        bank_branch(&out, M65_BEQ, end);
        cached = plan->sentinel;
        reload = plan->result_test && plan->sentinel != plan->result_test->reg;
    }

    select_loop_body(&out, rom_symbol, plan, cached);
    bank_branch(&out, M65_BRA, loop);
    bank_at(&out, end);

    for (unsigned i = 0; i < plan->store_count; ++i) {
        const BankLoopStore *store = &plan->stores[i];

        if (i || plan->predicate_count || store->value) {
            bank_immediate(&out, M65_LDA, store->value);
        }

        bank_cursor(&out, M65_STA, rom_symbol, x, store->cursor);
    }

    if (plan->result_test) {
        MirBlock *false_result = bank_block(&out, "result_false", 0);
        MirBlock *done = bank_block(&out, "done", 0);

        cached = reload ? -1 : plan->result_test->reg;
        zero_flags = 0;
        select_loop_test(&out, rom_symbol, x, plan->result_test, &cached, &zero_flags);
        bank_at(&out, flags);
        bank_width(&out, 0);
        bank_branch(&out, plan->result_test->op == TOK_EQ ? M65_BNE : M65_BEQ, false_result);
        bank_immediate(&out, M65_LDA, 1);
        bank_branch(&out, M65_BRA, done);
        bank_at(&out, false_result);
        bank_immediate(&out, M65_LDA, 0);
        bank_at(&out, done);
    } else {
        bank_width(&out, 0);

        if (plan->return_cursor >= 0) {
            bank_implied(&out, plan->return_cursor == x ? M65_TXA : M65_TYA);
        } else if (plan->coefficient) {
            select_loop_count(&out, plan->coefficient, plan->constant);
        } else {
            bank_immediate(&out, M65_LDA, plan->constant);
        }
    }

    select_narrow_result(&out, plan->result_type);

    if (plan->coefficient) {
        bank_implied(&out, M65_PLX);
    }

    bank_implied(&out, M65_PLY);
    bank_implied(&out, long_return ? M65_RTL : M65_RTS);
    return out.function;
}

static void bank_frame(BankMir *out, MirOp op, int offset)
{
    bank_inst(out, op, AM_ABS_Y, mop_imm(offset));
}

static void bank_scratch(BankMir *out, MirOp op, uint8_t address)
{
    bank_inst(out, op, AM_DP, mop_dp(address));
}

MirFunc *mir_select_bank_reduction(const char *name, const char *rom_symbol, unsigned stride,
                                  unsigned quantity_offset, unsigned price_offset,
                                  int long_return)
{
    BankMir out = create_bank_mir(name, long_return, 8);
    MirBlock *entry = bank_block(&out, "entry", 0);
    MirBlock *loop = bank_block(&out, "loop", 0);
    MirBlock *positive = bank_block(&out, "positive", 0);
    MirBlock *done = bank_block(&out, "done", 0);
    MirBlock *empty = bank_block(&out, "empty", 0);
    MirOp return_op = long_return ? M65_RTL : M65_RTS;
    enum { SUM_LO = 1, SUM_HI = 3, CURSOR = 5, REMAINING = 7 };

    out.function->uses_y_frame = 1;
    bank_at(&out, entry);
    bank_immediate(&out, M65_CMP, 0);
    bank_branch(&out, M65_BEQ, empty);
    bank_branch(&out, M65_BMI, empty);

    // Push the remaining count, cursor and two sum words after saving Y
    bank_implied(&out, M65_PHY);
    bank_implied(&out, M65_PHA);
    bank_implied(&out, M65_PHX);
    bank_immediate(&out, M65_PEA, 0);
    bank_immediate(&out, M65_PEA, 0);
    bank_implied(&out, M65_TSC);
    bank_implied(&out, M65_TAY);

    bank_at(&out, loop);
    bank_frame(&out, M65_LDX, CURSOR);
    bank_scratch(&out, M65_STZ, 0x04);
    bank_indexed(&out, M65_LDA, rom_symbol, 1, quantity_offset);
    bank_scratch(&out, M65_STA, 0x02);
    bank_branch(&out, M65_BPL, positive);
    bank_scratch(&out, M65_DEC, 0x04);

    bank_at(&out, positive);
    bank_indexed(&out, M65_LDA, rom_symbol, 1, price_offset);
    bank_scratch(&out, M65_STA, 0x06);
    bank_indexed(&out, M65_LDA, rom_symbol, 1, price_offset + 2);
    bank_scratch(&out, M65_STA, 0x08);
    mir_emit_call(out.function, out.block, "__mul16x32", (uint8_t)long_return,
                  MR_A | MR_X | MR_FLAGS | MR_ALL_DP);

    bank_implied(&out, M65_CLC);
    bank_frame(&out, M65_ADC, SUM_LO);
    bank_frame(&out, M65_STA, SUM_LO);
    bank_implied(&out, M65_TXA);
    bank_frame(&out, M65_ADC, SUM_HI);
    bank_frame(&out, M65_STA, SUM_HI);
    bank_frame(&out, M65_LDA, REMAINING);
    bank_inst(&out, M65_DEC, AM_ACC, mop_none());
    bank_frame(&out, M65_STA, REMAINING);
    bank_branch(&out, M65_BEQ, done);
    bank_frame(&out, M65_LDA, CURSOR);
    bank_implied(&out, M65_CLC);
    bank_immediate(&out, M65_ADC, stride);
    bank_frame(&out, M65_STA, CURSOR);
    bank_branch(&out, M65_BRA, loop);

    bank_at(&out, done);
    bank_frame(&out, M65_LDX, SUM_HI);
    bank_frame(&out, M65_LDA, SUM_LO);
    bank_frame(&out, M65_STA, REMAINING);
    bank_implied(&out, M65_TYA);
    bank_implied(&out, M65_CLC);
    bank_immediate(&out, M65_ADC, REMAINING - 1);
    bank_implied(&out, M65_TCS);
    bank_implied(&out, M65_PLA);
    bank_implied(&out, M65_PLY);
    bank_implied(&out, return_op);

    bank_at(&out, empty);
    bank_immediate(&out, M65_LDA, 0);
    bank_immediate(&out, M65_LDX, 0);
    bank_implied(&out, return_op);
    return out.function;
}
