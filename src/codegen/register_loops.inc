/* Local loop IR: allocate private running byte pointers to X/Y and select
 * one accumulator width for the region. Ordinary frame homes are restored
 * at its boundary. No AST rewriting or function/name-specific recognition. */
#include "../ir/mir_bank.h"

typedef struct {
    Symbol *pointers[2], *counters[8], *remaining;
    int strides[2], deltas[8], sentinel, anchor;
    unsigned pointer_count, counter_count, instruction_count;
    LoopInstruction instructions[128];
    Symbol *indices[2], *temporary;
    Expr *addresses[2];
    Statement *statement;
    int indexed, temporary_live;
    LoopPredicate predicates[8];
    unsigned predicate_count;
} RegisterLoop;

static int loop_mentions(Expr *e, Symbol *symbol)
{
    unsigned i;

    if (!e)
        return 0;
    if (e->kind == EX_OBJECT && e->symbol == symbol)
        return 1;
    if (loop_mentions(e->left, symbol) || loop_mentions(e->right, symbol) ||
        loop_mentions(e->third, symbol))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (loop_mentions(e->args[i], symbol))
            return 1;
    }

    return 0;
}

static int loop_escapes_expr(Expr *e, Symbol *symbol)
{
    unsigned i;

    if (!e)
        return 0;

    if (e->kind == EX_ADDRESS) {
        if (symbol->type.array || structure_object(symbol->type))
            return loop_mentions(e->left, symbol);

        /* Taking &array[i] or &p->member reads a scalar index or pointer */
        Expr *object = e->left;

        while (object->kind == EX_MEMBER && object->op != TOK_ARROW) {
            object = object->left;
        }

        if (object->kind == EX_OBJECT && object->symbol == symbol)
            return 1;
    }

    if (loop_escapes_expr(e->left, symbol) || loop_escapes_expr(e->right, symbol) ||
        loop_escapes_expr(e->third, symbol))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (loop_escapes_expr(e->args[i], symbol))
            return 1;
    }

    return 0;
}

static int loop_escapes(Statement *s, Symbol *symbol)
{
    for (; s; s = s->next) {
        if (loop_escapes_expr(s->expression, symbol) || loop_escapes_expr(s->step, symbol) ||
            loop_escapes(s->initial, symbol) || loop_escapes(s->body, symbol) ||
            loop_escapes(s->alternate, symbol))
            return 1;
    }

    return 0;
}

static int loop_private(Symbol *s)
{
    return s->owner == cg.function->id && !s->type.array && !loop_escapes(cg.function->body, s);
}

static int loop_pointer(RegisterLoop *loop, Symbol *s)
{
    unsigned i;

    if (loop->indexed)
        return -1;

    for (i = 0; i < loop->pointer_count; ++i) {
        if (loop->pointers[i] == s)
            return (int)i;
    }

    if (loop->pointer_count == 2 || s->type.element || s->type.pointers != 1 ||
        s->type.base != TY_CHAR || !loop_private(s))
        return -1;

    i = loop->pointer_count++;
    loop->pointers[i] = s;
    return (int)i;
}

static int loop_index(RegisterLoop *loop, Symbol *s)
{
    if (!loop->indexed)
        return -1;
    if (loop->indices[0] == s)
        return 0;
    if (loop->indices[1] == s)
        return 1;

    return -1;
}

static Symbol *loop_address(Expr *e, int *pre, int *post);

static int loop_cursor(RegisterLoop *loop, Expr *address, int *pre, int *post)
{
    Symbol *s, *index;

    unsigned delta;
    int reg;
    Type element;

    if (!loop->indexed) {
        s = loop_address(address, pre, post);
        return s ? loop_pointer(loop, s) : -1;
    }

    *pre = *post = 0;
    if (address->kind != EX_BINARY || address->op != '+' || address->left->kind != EX_OBJECT ||
        !strength_affine(address->right, &index, &delta) || delta ||
        (reg = loop_index(loop, index)) < 0)
        return -1;

    s = address->left->symbol;
    element = value_type(s->type);

    if (far_pointer(element) || element.pointers != 1 || width(pointed_type(element)) != 1 ||
        element.base != TY_CHAR || (!s->type.array && !loop_private(s)))
        return -1;
    if (loop->pointers[reg] && loop->pointers[reg] != s)
        return -1;

    loop->pointers[reg] = s;
    loop->addresses[reg] = address;
    return reg;
}

static int loop_instruction(RegisterLoop *loop, int kind, int reg, int op, unsigned value)
{
    LoopInstruction *instruction;

    if (loop->instruction_count == 128)
        return 0;

    instruction = &loop->instructions[loop->instruction_count++];
    instruction->kind = kind;
    instruction->reg = reg;
    instruction->op = op;
    instruction->value = value;

    if (kind == LOOP_STEP)
        loop->strides[reg] += op;

    return 1;
}

/* Return a private pointer and its optional prefix/postfix unit update */
static Symbol *loop_address(Expr *e, int *pre, int *post)
{
    *pre = *post = 0;
    if (e->kind == EX_PRE || e->kind == EX_POST) {
        int delta = e->op == TOK_INC ? 1 : -1;

        if (e->kind == EX_PRE)
            *pre = delta;
        else
            *post = delta;

        e = e->left;
    }

    return e->kind == EX_OBJECT ? e->symbol : NULL;
}

static int loop_byte_expression(RegisterLoop *loop, Expr *e)
{
    int reg, pre, post;

    if (e->kind == EX_CAST && !e->type.pointers && reg_width(e->type) == 2)
        return loop_byte_expression(loop, e->left);
    if (e->kind == EX_INT && !e->type.pointers && e->type.base != TY_FLOAT)
        return loop_instruction(loop, LOOP_LITERAL, 0, 0, e->value & 255);
    if (e->kind == EX_OBJECT && e->symbol == loop->temporary && loop->temporary_live) {
        loop->temporary_live = 0;
        return loop_instruction(loop, LOOP_RESTORE, 0, 0, 0);
    }

    if (e->kind == EX_DEREF && width(e->type) == 1) {
        reg = loop_cursor(loop, e->left, &pre, &post);

        if (reg < 0)
            return 0;
        if (pre && !loop_instruction(loop, LOOP_STEP, reg, pre, 0))
            return 0;
        if (!loop_instruction(loop, LOOP_LOAD, reg, 0, 0))
            return 0;

        return !post || loop_instruction(loop, LOOP_STEP, reg, post, 0);
    }

    if (e->kind == EX_BINARY &&
        (e->op == '+' || e->op == '-' || e->op == '&' || e->op == '|' || e->op == '^') &&
        !e->type.pointers && e->type.base != TY_FLOAT && e->right->kind == EX_INT &&
        !e->right->type.pointers && e->right->type.base != TY_FLOAT &&
        loop_byte_expression(loop, e->left))
        return loop_instruction(loop, LOOP_ALU, 0, e->op, e->right->value & 255);

    return 0;
}

static int loop_counter(RegisterLoop *loop, Symbol *s, int delta)
{
    unsigned i;

    if (s->type.pointers || s->type.base != TY_INT || !loop_private(s))
        return 0;

    /* Existing affine cursors must not be left stale by a deferred update */
    for (i = 0; i < cg.cursor_count; ++i) {
        if (cg.cursors[i].index == s)
            return 0;
    }

    for (i = 0; i < loop->counter_count; ++i) {
        if (loop->counters[i] == s)
            break;
    }

    if (i == loop->counter_count) {
        if (i == 8)
            return 0;

        loop->counters[loop->counter_count++] = s;
    }

    loop->deltas[i] += delta;
    return 1;
}

static int loop_expression(RegisterLoop *loop, Expr *e)
{
    Symbol *s;
    int reg, delta, pre, post;

    if ((e->kind == EX_PRE || e->kind == EX_POST) && e->left->kind == EX_OBJECT) {
        s = e->left->symbol;
        delta = e->op == TOK_INC ? 1 : -1;
        reg = loop_index(loop, s);

        if (reg >= 0)
            return loop_instruction(loop, LOOP_STEP, reg, delta, 0);
        if (!s->type.pointers)
            return loop_counter(loop, s, delta);

        reg = loop_pointer(loop, s);
        return reg >= 0 && loop_instruction(loop, LOOP_STEP, reg, delta, 0);
    }

    if (e->kind != EX_ASSIGN)
        return 0;

    if (e->left->kind == EX_OBJECT && e->right->kind == EX_INT && e->right->type.base != TY_FLOAT &&
        !e->right->type.pointers && (e->op == '+' || e->op == '-') &&
        (e->right->value == 1 || e->right->value == 0xFFFFu)) {
        s = e->left->symbol;
        delta = e->right->value == 1 ? 1 : -1;

        if (e->op == '-')
            delta = -delta;

        reg = loop_index(loop, s);

        if (reg >= 0)
            return loop_instruction(loop, LOOP_STEP, reg, delta, 0);
        if (!s->type.pointers)
            return loop_counter(loop, s, delta);

        reg = loop_pointer(loop, s);
        return reg >= 0 && loop_instruction(loop, LOOP_STEP, reg, delta, 0);
    }

    if (!e->op && e->left->kind == EX_OBJECT && width(e->left->type) == 1 &&
        loop_private(e->left->symbol)) {
        s = e->left->symbol;

        if (loop->temporary_live || (loop->temporary && loop->temporary != s) ||
            !loop_byte_expression(loop, e->right))
            return 0;

        loop->temporary = s;
        loop->temporary_live = 1;
        return loop_instruction(loop, LOOP_SAVE, 0, 0, 0);
    }

    if (e->op || e->left->kind != EX_DEREF || width(e->left->type) != 1)
        return 0;

    if (loop->indexed) {
        reg = loop_cursor(loop, e->left->left, &pre, &post);

        if (reg < 0)
            return 0;
        if (!loop_byte_expression(loop, e->right))
            return 0;

        return loop_instruction(loop, LOOP_STORE, reg, 0, 0);
    }

    s = loop_address(e->left->left, &pre, &post);

    if (!s || pre)
        return 0;

    /* Delay the destination postfix update until after the store only when
     * the RHS cannot observe it. A plain destination may be read, but its
     * address must not change while evaluating the RHS. */
    if (loop_mentions(e->right, s)) {
        if (post)
            return 0;

        {
            unsigned before = loop->instruction_count, i;

            if (!loop_byte_expression(loop, e->right))
                return 0;

            reg = loop_pointer(loop, s);

            if (reg < 0)
                return 0;

            for (i = before; i < loop->instruction_count; ++i) {
                if (loop->instructions[i].kind == LOOP_STEP && loop->instructions[i].reg == reg)
                    return 0;
            }
        }
    } else {
        if (!loop_byte_expression(loop, e->right))
            return 0;

        reg = loop_pointer(loop, s);

        if (reg < 0)
            return 0;
    }

    if (!loop_instruction(loop, LOOP_STORE, reg, 0, 0))
        return 0;

    return !post || loop_instruction(loop, LOOP_STEP, reg, post, 0);
}

static int loop_body(RegisterLoop *loop, Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK) {
            if (!loop_body(loop, s->body))
                return 0;
        } else if (s->kind != ST_EMPTY &&
                   (s->kind != ST_EXPR || !loop_expression(loop, s->expression)))
            return 0;
    }

    return 1;
}

static int loop_accessed_outside(Statement *s, Statement *region, Symbol *symbol, int reads_only)
{
    for (; s; s = s->next) {
        if (s == region)
            continue;

        Expr *e = s->expression;

        if (reads_only && s->kind == ST_EXPR && e && e->kind == EX_ASSIGN && !e->op &&
            e->left->kind == EX_OBJECT && e->left->symbol == symbol)
            e = e->right;
        if (loop_mentions(e, symbol) || loop_mentions(s->step, symbol) ||
            loop_accessed_outside(s->initial, region, symbol, reads_only) ||
            loop_accessed_outside(s->body, region, symbol, reads_only) ||
            loop_accessed_outside(s->alternate, region, symbol, reads_only))
            return 1;
    }

    return 0;
}

static int loop_observed_outside(Statement *s, Statement *region, Symbol *symbol)
{
    return loop_accessed_outside(s, region, symbol, 0);
}

/* A byte's extension matters for equality: signed -1 and unsigned 255 must
 * not compare equal merely because their low bytes match. Word casts keep
 * that representation; an explicit char cast selects a new extension. */
static int loop_read_byte(RegisterLoop *loop, Expr *e, int *extension)
{
    int reg;

    if (e->kind == EX_CAST && !e->type.pointers && reg_width(e->type) == 2 &&
        (e->type.base == TY_INT || e->type.base == TY_CHAR)) {
        reg = loop_read_byte(loop, e->left, extension);

        if (e->type.base == TY_CHAR) {
            *extension = !e->type.is_unsigned;
        }

        return reg;
    }

    if (e->kind != EX_DEREF || width(e->type) != 1 || e->left->kind != EX_OBJECT)
        return -1;

    *extension = !e->type.is_unsigned;
    return loop_pointer(loop, e->left->symbol);
}

static int loop_predicate(RegisterLoop *loop, Expr *e, int invert, LoopPredicate *predicate)
{
    int reg, other, extension, other_extension;
    uint32_t value;

    if (e->kind == EX_UNARY && e->op == '!')
        return loop_predicate(loop, e->left, !invert, predicate);

    if (e->kind == EX_BINARY && (e->op == TOK_EQ || e->op == TOK_NE)) {
        Expr *left = e->left, *right = e->right;

        if (integer_constant(left, &value) && !value) {
            Expr *swap = left;

            left = right;
            right = swap;
        }

        reg = loop_read_byte(loop, left, &extension);

        if (reg < 0)
            return 0;

        predicate->reg = reg;
        predicate->op = invert ? (e->op == TOK_EQ ? TOK_NE : TOK_EQ) : e->op;

        if (integer_constant(right, &value) && !value) {
            predicate->kind = LOOP_TEST;
            predicate->other = 0;
            return 1;
        }

        other = loop_read_byte(loop, right, &other_extension);

        if (other < 0 || extension != other_extension)
            return 0;

        predicate->kind = LOOP_COMPARE;
        predicate->other = other;
        return 1;
    }

    reg = loop_read_byte(loop, e, &extension);

    if (reg < 0)
        return 0;

    predicate->kind = LOOP_TEST;
    predicate->reg = reg;
    predicate->other = 0;
    predicate->op = invert ? TOK_EQ : TOK_NE;
    return 1;
}

static int loop_predicates(RegisterLoop *loop, Expr *e)
{
    LoopPredicate predicate;

    if (e->kind == EX_BINARY && e->op == TOK_LAND)
        return loop_predicates(loop, e->left) && loop_predicates(loop, e->right);
    if (loop->predicate_count == 8 || !loop_predicate(loop, e, 0, &predicate))
        return 0;

    loop->predicates[loop->predicate_count++] = predicate;
    return 1;
}

static int loop_plan(RegisterLoop *loop, Statement *s)
{
    Expr *condition = s->expression;
    Symbol *symbol;

    unsigned i;
    int pre, post;

    memset(loop, 0, sizeof *loop);
    loop->sentinel = -1;
    loop->anchor = -1;
    loop->statement = s;

    if (cg.parser->no_register_loops || (s->kind != ST_WHILE && s->kind != ST_FOR) || !condition)
        return 0;
    if (condition->kind == EX_BINARY && condition->op == TOK_NE &&
        condition->right->kind == EX_INT && !condition->right->value)
        condition = condition->left;

    if ((condition->kind == EX_BINARY &&
         (condition->op == TOK_LAND || condition->op == TOK_EQ || condition->op == TOK_NE)) ||
        (condition->kind == EX_UNARY && condition->op == '!')) {
        if (!loop_predicates(loop, condition))
            return 0;
    } else if (condition->kind == EX_DEREF && width(condition->type) == 1) {
        symbol = loop_address(condition->left, &pre, &post);

        if (!symbol || pre || post || (loop->sentinel = loop_pointer(loop, symbol)) < 0)
            return 0;
    } else if (condition->kind == EX_BINARY && condition->op == '<' &&
               condition->left->kind == EX_OBJECT && condition->right->kind == EX_OBJECT &&
               condition->left->type.base == TY_INT && condition->right->type.base == TY_INT &&
               !condition->left->type.pointers && !condition->right->type.pointers &&
               condition->left->type.is_unsigned == condition->right->type.is_unsigned) {
        loop->indexed = 1;
        loop->pointer_count = 2;
        loop->indices[0] = condition->left->symbol;
        loop->indices[1] = condition->right->symbol;

        if (loop->indices[0] == loop->indices[1] || !loop_private(loop->indices[0]) ||
            !loop_private(loop->indices[1]))
            return 0;

        for (i = 0; i < cg.cursor_count; ++i) {
            if (cg.cursors[i].index == loop->indices[0] || cg.cursors[i].index == loop->indices[1])
                return 0;
        }
    } else if (condition->kind == EX_OBJECT && condition->type.base == TY_INT &&
               !condition->type.pointers && loop_private(condition->symbol))
        loop->remaining = condition->symbol;
    else
        return 0;

    if (!loop_body(loop, s->body) || (s->step && !loop_expression(loop, s->step)) ||
        !loop->pointer_count)
        return 0;
    if (loop->temporary_live ||
        (loop->temporary && loop_observed_outside(cg.function->body, s, loop->temporary)))
        return 0;
    if (loop->indexed && (!loop->pointers[0] || !loop->pointers[1] || loop->strides[0] != 1 ||
                          loop->strides[1] != -1))
        return 0;

    for (i = 0; i < loop->pointer_count; ++i) {
        if (loop->strides[i] == 1 || loop->strides[i] == -1) {
            loop->anchor = (int)i;
            break;
        }
    }

    if (loop->counter_count && loop->anchor < 0)
        return 0;

    for (i = 0; i < loop->counter_count; ++i) {
        if (loop->deltas[i] < -4 || loop->deltas[i] > 4)
            return 0;
    }

    if (loop->remaining) {
        for (i = 0; i < loop->counter_count; ++i) {
            if (loop->counters[i] == loop->remaining)
                break;
        }

        if (i == loop->counter_count || loop->deltas[i] != -1)
            return 0;
    }

    return 1;
}

static int loop_has_far(RegisterLoop *loop)
{
    unsigned i;

    for (i = 0; i < loop->pointer_count; ++i) {
        if (far_pointer(loop->pointers[i]->type))
            return 1;
    }

    return 0;
}

/* Lifetime boundary analysis for leaf functions containing one planned loop.
 * If only a scalar result and final byte stores survive, frame homes and
 * deferred counters need not be materialized at all. Parameter snapshots
 * also provide the initial cursor used to recover an induction result. */
static int loop_flatten(Statement *s, Statement **statements, unsigned *count)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK) {
            if (!loop_flatten(s->body, statements, count))
                return 0;
        } else if (s->kind != ST_EMPTY) {
            if (*count == 128)
                return 0;

            statements[(*count)++] = s;
        }
    }

    return 1;
}

static int loop_parameter(Function *f, Symbol *s)
{
    unsigned i;

    for (i = 0; i < (unsigned)f->symbol->param_count; ++i) {
        if (leaf_parameter(f, i) == s)
            return (int)i;
    }

    return -1;
}

typedef struct {
    int parameter;
    unsigned constant;
} LoopBound;

static int loop_initializers(Statement **statements, unsigned count, Symbol **symbols,
                             unsigned *values, unsigned *n)
{
    unsigned i, j;
    Expr *e;
    uint32_t value;

    for (i = 0; i < count; ++i) {
        if (statements[i]->kind != ST_EXPR) {
            return 0;
        }

        e = statements[i]->expression;

        if (e->kind != EX_ASSIGN || e->op || e->left->kind != EX_OBJECT ||
            !integer_constant(e->right, &value) || e->left->symbol->owner != cg.function->id ||
            !e->left->symbol->scope || e->left->type.pointers || e->left->type.base != TY_INT ||
            e->right->type.base == TY_FLOAT)
            return 0;

        for (j = 0; j < *n; ++j) {
            if (symbols[j] == e->left->symbol)
                break;
        }

        if (j == *n) {
            if (j == 128)
                return 0;

            symbols[(*n)++] = e->left->symbol;
        }

        values[j] = value & 65535;
    }

    return 1;
}

/* Reduce pure scalar results to coefficient * iterations + constant, modulo
 * the target word width. Narrowing casts are boundaries, not affine maps. */
static int loop_affine_result(RegisterLoop *loop, Expr *e, Symbol **symbols, unsigned *values,
                              unsigned n, unsigned *coefficient, unsigned *constant)
{
    unsigned i, j, a, b, c, d;
    uint32_t value;

    if (integer_constant(e, &value)) {
        *coefficient = 0;
        *constant = value & 65535;
        return 1;
    }
    if (e->type.pointers || e->type.base == TY_FLOAT)
        return 0;
    if (e->kind == EX_CAST && e->type.base != TY_CHAR)
        return loop_affine_result(loop, e->left, symbols, values, n, coefficient, constant);

    if (e->kind == EX_OBJECT && e->type.base == TY_INT) {
        if (e->symbol == loop->remaining) {
            *coefficient = *constant = 0;
            return 1;
        }

        for (i = 0; i < n; ++i) {
            if (symbols[i] == e->symbol)
                break;
        }

        if (i == n)
            return 0;

        for (j = 0; j < loop->counter_count; ++j) {
            if (loop->counters[j] == e->symbol)
                break;
        }

        *coefficient = j == loop->counter_count ? 0 : (unsigned)loop->deltas[j] & 65535;
        *constant = values[i];
        return 1;
    }

    if (e->kind != EX_BINARY || (e->op != '+' && e->op != '-' && e->op != '*') ||
        !loop_affine_result(loop, e->left, symbols, values, n, &a, &b) ||
        !loop_affine_result(loop, e->right, symbols, values, n, &c, &d))
        return 0;

    if (e->op == '+') {
        *coefficient = (a + c) & 65535;
        *constant = (b + d) & 65535;
    } else if (e->op == '-') {
        *coefficient = (a - c) & 65535;
        *constant = (b - d) & 65535;
    } else {
        if (a && c)
            return 0;

        *coefficient = (a * d + b * c) & 65535;
        *constant = (b * d) & 65535;
    }

    return 1;
}
