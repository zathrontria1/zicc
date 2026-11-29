#include "emit_buffer.inc"

static int known_conversion(Expr *e, Type to)
{
    KnownValue v = e->known;

    if (!v.valid || to.pointers || to.array || reg_width(e->type) != 2)
        return 0;
    if (to.base == TY_CHAR)
        return v.min >= (to.is_unsigned || to.is_bool ? 0 : -128) &&
               v.max <= (to.is_bool       ? 1
                         : to.is_unsigned ? 255
                                          : 127);

    return to.base == TY_INT;
}

static int binary32_integer_literal_bits(Expr *value, Type target, uint32_t *bits)
{
    uint32_t sign = 0;

    if (target.pointers || target.array || target.is_bool ||
        (target.base != TY_CHAR && target.base != TY_INT && target.base != TY_LONG) ||
        value->type.pointers || value->type.base != TY_FLOAT)
        return 0;

    while (value->kind == EX_UNARY && (value->op == '+' || value->op == '-')) {
        if (value->op == '-')
            sign ^= UINT32_C(0x80000000);

        value = value->left;
    }

    return value->kind == EX_INT && binary32_integer_bits(value->value ^ sign, target, bits);
}

static int wide_compare_supported(Expr *e);
static Symbol *wide_fixed_home(Expr *e, unsigned *offset);
static int wide_scalar(Type t);
static int wide_address_safe(Expr *e);
static unsigned expression_references(Expr *e, Symbol *v);
static int wide_value_supported(Expr *e);
static int wide_mixed_narrow_supported(Expr *e);
static int wide_narrow_supported(Expr *e);
static int wide_pointer_supported(Expr *e);
static int wide_address_expression_supported(Expr *e);
static int wide_lvalue_address_supported(Expr *e);
static int wide_discard_supported(Expr *e);
static int narrow_wide_compound_supported(Expr *e);
static int body_equal(Expr *a, Expr *b);
static int body_effect(Expr *e);
static InductionCursor *strength_pointer_plan(Expr *e, unsigned *delta);
/* Named object fields and constant elements of declared arrays have fixed
 * addresses. Their bases cannot be changed by evaluating the RHS. */
static Symbol *near_object_address(Expr *e, unsigned *offset);

static Symbol *fixed_memory_object(Expr *e, unsigned *offset)
{
    Expr *address, *base, *index;
    Symbol *s;
    int64_t n;

    unsigned base_offset = 0, stride, extent;

    if (e->kind == EX_MEMBER && e->op == '.') {
        s = e->left->kind == EX_OBJECT ? e->left->symbol
                                       : fixed_memory_object(e->left, &base_offset);

        if (s) {
            *offset = base_offset + e->value;
            return s;
        }

        return NULL;
    }

    if (e->kind == EX_MEMBER && e->op == TOK_ARROW && !cg.parser->no_strength_reduction &&
        !far_pointer(value_type(e->left->type))) {
        s = near_object_address(e->left, &base_offset);

        if (!s || base_offset + e->value > width(s->type) ||
            (!e->type.array && base_offset + e->value + width(e->type) > width(s->type)))
            return NULL;

        *offset = base_offset + e->value;
        return s;
    }

    if (e->kind != EX_DEREF)
        return NULL;

    address = e->left;

    if (!cg.parser->no_strength_reduction && address->kind != EX_BINARY) {
        base = address;

        while (base->kind == EX_CAST && value_type(base->type).pointers &&
               !far_pointer(value_type(base->type)) && value_type(base->left->type).pointers &&
               !far_pointer(value_type(base->left->type))) {
            base = base->left;
        }

        if (base->kind == EX_OBJECT && base->type.array && !base->type.banked &&
            width(e->type) <= width(base->symbol->type)) {
            *offset = 0;
            return base->symbol;
        }
        if (base->kind == EX_ADDRESS && !far_pointer(base->type) && base->left->kind == EX_OBJECT &&
            !base->left->symbol->function && width(e->type) <= width(base->left->type)) {
            *offset = 0;
            return base->left->symbol;
        }
    }

    if (address->kind != EX_BINARY || address->op != '+')
        return NULL;

    base = address->left;

    while (base->kind == EX_CAST && value_type(base->type).pointers &&
           !far_pointer(value_type(base->type)) && value_type(base->left->type).pointers &&
           !far_pointer(value_type(base->left->type))) {
        base = base->left;
    }

    index = address->right;

    if (index->kind != EX_INT || index->type.pointers || index->type.base == TY_FLOAT)
        return NULL;

    if (!cg.parser->no_strength_reduction && base->kind == EX_ADDRESS && !far_pointer(base->type) &&
        base->left->kind == EX_OBJECT && !base->left->symbol->function) {
        base = base->left;
        s = base->symbol;
    } else if (!base->type.array)
        return NULL;
    else if (base->kind == EX_OBJECT && base->symbol->type.array)
        s = base->symbol;
    else if ((base->kind == EX_DEREF || base->kind == EX_MEMBER) &&
             !cg.parser->no_strength_reduction)
        s = fixed_memory_object(base, &base_offset);
    else
        return NULL;

    if (!s)
        return NULL;

    n = index->type.is_unsigned       ? (int64_t)index->value
        : reg_width(index->type) == 4 ? (int32_t)index->value
                                      : (int16_t)index->value;
    stride = width(pointed_type(value_type(address->left->type)));
    extent = width(base->type);

    /* A trailing array may have extra storage in the actual backing object */
    if (base->kind == EX_MEMBER && base_offset <= width(s->type))
        extent = width(s->type) - base_offset;
    if (n < 0 || n * stride + width(e->type) > extent)
        return NULL;

    *offset = base_offset + (unsigned)n * stride;
    return s;
}

static Symbol *direct_memory_object(Expr *e, unsigned *offset)
{
    *offset = 0;
    return e->kind == EX_OBJECT ? e->symbol : fixed_memory_object(e, offset);
}

static Symbol *near_object_address(Expr *e, unsigned *offset)
{
    Symbol *s = NULL;
    Expr *target = NULL;

    *offset = 0;
    while (e->kind == EX_CAST && value_type(e->type).pointers &&
           !far_pointer(value_type(e->type)) && value_type(e->left->type).pointers &&
           !far_pointer(value_type(e->left->type))) {
        e = e->left;
    }

    if (e->kind == EX_ADDRESS && e->left->kind == EX_DEREF && e->left->left->kind == EX_BINARY &&
        e->left->left->op == '+') {
        target = e->left;
        e = target->left;
    }

    if (e->kind == EX_BINARY && e->op == '+') {
        Expr *base = e->left;
        uint32_t n;

        while (base->kind == EX_CAST && value_type(base->type).pointers &&
               !far_pointer(value_type(base->type)) && value_type(base->left->type).pointers &&
               !far_pointer(value_type(base->left->type))) {
            base = base->left;
        }

        if (base->type.array && integer_constant(e->right, &n)) {
            unsigned stride = width(pointed_type(value_type(e->left->type)));

            if (stride && n <= width(base->type) / stride &&
                (s = direct_memory_object(base, offset))) {
                *offset += stride * n;
                return s && !s->function && !s->type.banked ? s : NULL;
            }
        }

        if (!target)
            return NULL;

        e = target;
    } else if (e->kind == EX_ADDRESS)
        e = e->left;
    else if (!e->type.array)
        return NULL;

    s = e->kind == EX_OBJECT ? e->symbol : fixed_memory_object(e, offset);
    return s && !s->function && !s->type.banked ? s : NULL;
}

static int wram_near(Symbol *s)
{
    return s->wram_near && cg.function && !cg.function->symbol->interrupt;
}

static void array_operand(Symbol *s, unsigned offset)
{
    require_frame_home(s);
    s->used = 1;

    if (s->owner && cg.stack_leaf)
        code("%u,s", s->offset + offset + cg.stack_bias);
    else if (s->owner)
        code("%s", frame_operand(s->offset + offset));
    else if (s->dpage) {
        code("z:_%s", s->asm_name);

        if (offset)
            code("+$%04X", offset);
    } else if (!offset && !s->type.array && !structure_object(s->type))
        code(s->type.banked && !wram_near(s) ? "f:_%s" : "a:.loword(_%s)", s->asm_name);
    else
        code(s->type.banked && !wram_near(s) ? "f:_%s+$%04X" : "a:.loword(_%s+$%04X)", s->asm_name,
             offset);
}

/* Collapse dotted nesting to one displacement. Arrow bases are evaluated as
 * pointer values; other roots supply an object address. Neither is re-evaluated. */
static Expr *member_root(Expr *e, unsigned *offset, int *pointer)
{
    *offset = 0;
    *pointer = 0;
    for (;;) {
        if (e->kind == EX_MEMBER) {
            *offset += e->value;
            if (e->op == TOK_ARROW) {
                *pointer = 1;
                return e->left;
            }

            e = e->left;
        } else if (e->kind == EX_DEREF && e->left->kind == EX_BINARY && e->left->op == '+' &&
                   e->left->left->kind == EX_MEMBER && e->left->left->type.array &&
                   e->left->right->kind == EX_INT &&
                   e->left->right->value < e->left->left->type.array) {
            /* A constant element of an embedded array is part of the
             * enclosing object, so its field displacement can stay intact. */
            *offset += e->left->right->value * width(e->type);
            e = e->left->left;
        } else
            return e;
    }
}

enum { CALL_LOW_BYTE = 2 };

static int direct_operand(Expr *e, Type target, unsigned high, int emit);

static unsigned char byte_symbols[1024];

static int narrow_unsigned_value(Expr *e, unsigned bits)
{
    if (e->known.valid && e->known.min >= 0 && e->known.max < (int32_t)(1u << bits))
        return 1;
    if (e->kind == EX_BITFIELD)
        return !e->op && e->type.bit_field_width <= bits;
    if (e->kind == EX_CAST && !e->type.pointers && !e->type.is_bool && e->type.base == TY_INT)
        return narrow_unsigned_value(e->left, bits);

    return 0;
}

static int unsigned_byte_value(Expr *e)
{
    if (e->type.pointers || e->type.array || e->type.base == TY_FLOAT)
        return 0;
    if (narrow_unsigned_value(e, 8))
        return 1;
    if (e->type.base == TY_CHAR)
        return e->type.is_unsigned;
    if (e->kind == EX_INT)
        return e->value <= 255;
    if (e->kind == EX_OBJECT && byte_symbols[e->symbol - cg.parser->symbols])
        return 1;

    return e->kind == EX_CAST && e->type.base == TY_INT && unsigned_byte_value(e->left);
}

enum { MUL_TWO_BIT_RIGHT = 4, MUL_TWO_BIT_LEFT = 5, MUL_KNOWN_S8 = 6, MUL_INLINE_U8 = 7 };

static Type binary_operands(Expr *left, Expr *right, int op)
{
    Type t;

    if (op == '-' && value_type(left->type).pointers && value_type(right->type).pointers)
        return type(far_pointer(common_type(left->type, right->type)) ? TY_LONG : TY_INT, 0);

    t = op == TOK_SHL || op == TOK_SHR ? promoted(left->type)
                                       : common_type(left->type, right->type);

    if ((op == TOK_SHL || op == TOK_SHR) && !t.pointers && t.base == TY_INT)
        t.base = TY_LONG;

    return t;
}

#include "wide.inc"
#include "word_expr.inc"
#include "indexed_operands.inc"


static Expr *word_bits(Expr *e)
{
    while (e && e->kind == EX_CAST && e->type.base == TY_INT && e->left->type.base == TY_INT &&
           !e->type.pointers && !e->left->type.pointers && !e->type.is_bool &&
           !e->left->type.is_bool) {
        e = e->left;
    }

    return e;
}

static int reverse_order(int op)
{
    return op == '<' ? '>' : op == '>' ? '<' : op == TOK_LE ? TOK_GE : TOK_LE;
}

static unsigned increment_step(Type t)
{
    if (t.pointers) {
        return width(pointed_type(t));
    }

    return 1;
}

static int direct_increment(Expr *e)
{
    return !volatile_expression(e) && (e->kind == EX_POST || e->kind == EX_PRE) &&
           e->left->kind == EX_OBJECT && !e->left->symbol->wram &&
           ((width(e->type) == 2 && reg_width(e->type) == 2) ||
            (width(e->type) == 1 && !e->type.pointers && !e->type.is_bool &&
             !e->left->symbol->type.banked));
}

static int constant_address(Expr *e)
{
    return e->kind == EX_INT || e->kind == EX_STRING ||
           (e->kind == EX_OBJECT && function_type(e->type)) ||
           (e->kind == EX_ADDRESS && e->left->kind == EX_OBJECT && !e->left->symbol->owner);
}

/* Integer offsets from a function address include the carry out of the
 * address bank. Keep the function identity and unsigned byte displacement. */
static Symbol *function_address_relocation(Expr *e, uint32_t *offset)
{
    if (!e || e->type.pointers || e->type.base != TY_LONG || !e->type.is_unsigned)
        return NULL;

    Expr *address = e;

    *offset = 0;
    if (e->kind == EX_BINARY && e->op == '+') {
        address = e->left;

        if (!integer_constant(e->right, offset)) {
            address = e->right;

            if (!integer_constant(e->left, offset))
                return NULL;
        }
    }

    if (*offset > 65535 || address->kind != EX_CAST || address->type.pointers ||
        address->type.base != TY_LONG || !address->type.is_unsigned)
        return NULL;

    address = address->left;

    if (address->kind == EX_ADDRESS)
        address = address->left;

    return address->kind == EX_OBJECT && address->symbol->function ? address->symbol : NULL;
}

/* Equality of equally signed byte values needs only their low bytes. The
 * usual signed-int promotion preserves that equality; mixed signedness and
 * other conversions retain full-word comparison. Never widen/narrow volatile
 * accesses or evaluate an arbitrary expression in byte accumulator mode. */
static Expr *comparison_byte(Expr *e, int *is_unsigned)
{
    Symbol *home;

    unsigned offset;

    while (e->kind == EX_CAST && e->type.base == TY_INT && !e->type.pointers &&
           !e->type.is_unsigned && e->left->type.base == TY_CHAR && !e->left->type.pointers) {
        e = e->left;
    }

    if (e->type.pointers || e->type.array)
        return NULL;
    if (volatile_expression(e) &&
        (e->type.base != TY_CHAR || e->type.is_bool ||
         (e->kind != EX_OBJECT && e->kind != EX_MEMBER && e->kind != EX_DEREF)))
        return NULL;
    if (e->type.base != TY_CHAR && !unsigned_byte_value(e))
        return NULL;

    *is_unsigned = e->type.base == TY_CHAR ? e->type.is_unsigned : 1;
    while (e->kind == EX_CAST && !e->left->type.pointers && reg_width(e->left->type) == 2 &&
           (e->left->type.base == TY_CHAR || e->left->type.base == TY_INT)) {
        e = e->left;
    }

    if (e->kind == EX_OBJECT && e->symbol == cg.retained_index &&
        (cg.retained_y == 1 || cg.retained_y == 2))
        return NULL;
    if (e->kind == EX_OBJECT || e->kind == EX_INT)
        return e;

    home = fixed_memory_object(e, &offset);
    return home && !home->type.banked ? e : NULL;
}

typedef struct {
    Expr *value;
    IndexedOperand indexed;
    unsigned high;
    int index;
} ByteComparison;

static int null_pointer_operand(Expr *e)
{
    uint32_t bits;

    while (e->kind == EX_CAST && e->type.pointers) {
        e = e->left;
    }

    return e->kind == EX_INT && e->type.pointers ? !e->value : integer_constant(e, &bits) && !bits;
}

static String *scalar_string_offset(Expr *e, unsigned *offset);
static String *scalar_string_address(Expr *e, unsigned *offset, int bounded);

static Expr *binary32_compare_operand(Expr *e, Type t, Expr *literal)
{
    if (e->kind == EX_UNARY && (e->op == '+' || e->op == '-') && e->left->kind == EX_INT &&
        e->left->type.base == TY_FLOAT && !e->left->type.pointers) {
        *literal = *e->left;
        if (e->op == '-')
            literal->value ^= 0x80000000u;

        return literal;
    }

    if (e->kind != EX_INT || e->type.pointers || e->type.array ||
        (e->type.base != TY_CHAR && e->type.base != TY_INT && e->type.base != TY_LONG))
        return e;

    *literal = *e;
    return convert(literal, t);
}

static int literal_integer_tree(Expr *e);

/* Unsigned word shifts commute with an offset aligned to the discarded bits.
 * The shifted result wraps at 2^(16-count), even if the original sum wraps. */
static int word_shift_pair(Expr *left, Expr *right, unsigned *delta, unsigned *mask)
{
    Expr *offset;
    uint32_t count, other, amount;

    if (cg.parser->no_strength_reduction || cg.parser->no_value_reuse || left->kind != EX_BINARY ||
        right->kind != EX_BINARY || left->op != TOK_SHR || right->op != TOK_SHR ||
        !word_integer(left->type) || !left->type.is_unsigned || !word_integer(right->type) ||
        !right->type.is_unsigned || !integer_constant(left->right, &count) || count < 3 ||
        count > 15 || !integer_constant(right->right, &other) || count != other)
        return 0;

    offset = word_bits(right->left);

    if (offset->kind != EX_BINARY || (offset->op != '+' && offset->op != '-') ||
        !word_integer(offset->type) || !integer_constant(offset->right, &amount) ||
        (amount & ((1u << count) - 1)) ||
        !body_equal(word_bits(left->left), word_bits(offset->left)) || body_effect(left) ||
        body_effect(right))
        return 0;

    *mask = 65535u >> count;
    *delta = ((offset->op == '+' ? amount : 0u - amount) & 65535u) >> count;
    return 1;
}

static String *scalar_string_literal(Expr *e);

static int call_register(Expr *e, unsigned i)
{
    if (e->left) {
        FunctionType *t = value_type(e->left->type).signature;

        return (!t->variadic || i < (unsigned)t->count) && register_parameter(i, e->args[i]->type);
    }

    return register_argument(e->symbol, i, e->args[i]);
}

#include "strength.inc"
#include "lftr.inc"
static int loop_private(Symbol *s);
static unsigned scalar_writes(Statement *s, Symbol *v);
static unsigned scalar_writes_expr(Expr *e, Symbol *v);

#include "shared_elements.inc"
#include "aggregate_copy.inc"
static int body_equal(Expr *a, Expr *b);
static int body_effect(Expr *e);

enum {
    HW_BYTE_NONE,
    HW_BYTE_IMM,
    HW_BYTE_MEM,
    HW_BYTE_INDEXED_READY,
    HW_BYTE_INDEXED,
    HW_BYTE_FAR_INDEXED
};

typedef struct {
    int kind;
    uint32_t imm;
    Symbol *sym;
    unsigned offset;
    Expr *far_idx;
    IndexedOperand iop;
} HwByteOperand;


static Expr *doubled_long_source(Expr *e)
{
    uint32_t factor;

    if (e->kind != EX_BINARY || e->type.base != TY_LONG || e->type.pointers)
        return NULL;
    if ((e->op == TOK_SHL || e->op == '*') && integer_constant(e->right, &factor) &&
        factor == (e->op == TOK_SHL ? 1u : 2u))
        return e->left;
    if (e->op == '*' && integer_constant(e->left, &factor) && factor == 2)
        return e->right;

    return NULL;
}

static int body_discard_effect(Expr *e);
static int body_pure_discard_call(Expr *e);

static int contains_break(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BREAK)
            return 1;
        if (s->kind == ST_WHILE || s->kind == ST_FOR || s->kind == ST_DO || s->kind == ST_SWITCH)
            continue;
        if (contains_break(s->body) || contains_break(s->alternate))
            return 1;
    }

    return 0;
}

#include "register_loops.inc"
#include "far_loops.inc"

static unsigned expression_references(Expr *e, Symbol *v)
{
    unsigned i, n;

    if (!e)
        return 0;

    n = e->kind == EX_OBJECT && e->symbol == v;
    n += expression_references(e->left, v) + expression_references(e->right, v) +
         expression_references(e->third, v);

    for (i = 0; i < e->arg_count; ++i) {
        n += expression_references(e->args[i], v);
    }

    return n;
}

static unsigned statement_references(Statement *s, Symbol *v)
{
    unsigned n = 0;

    for (; s; s = s->next) {
        n += expression_references(s->expression, v) + expression_references(s->step, v);
        n += statement_references(s->initial, v) + statement_references(s->body, v) +
             statement_references(s->alternate, v);
    }

    return n;
}

static Statement *body_single(Statement *s);
#include "dp_counters.inc"
#include "switch.inc"
/* The statement being emitted and its predecessor: a loop's entry assignment
 * is whichever of them is immediately followed by the loop. */
static Statement *loop_previous, *loop_current;

/* Case labels are entry points from an enclosing switch (Duff's device) */
static int statement_has_case(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_CASE)
            return 1;
        if (s->kind != ST_SWITCH &&
            (statement_has_case(s->body) || statement_has_case(s->alternate) ||
             statement_has_case(s->initial)))
            return 1;
    }

    return 0;
}

#include "store_fusion.inc"

static Statement *single_statement(Statement *s)
{
    while (s && s->kind == ST_BLOCK && s->body && !s->body->next) {
        s = s->body;
    }

    return s;
}

static Expr *plain_assignment(Statement *s)
{
    Expr *e;

    s = single_statement(s);
    e = s && s->kind == ST_EXPR ? s->expression : NULL;
    return e && e->kind == EX_ASSIGN && !e->op && e->left->kind == EX_OBJECT ? e : NULL;
}

typedef struct {
    Expr *address;
    Symbol *value;
    Statement *test;
    unsigned limit;
} ByteIncrement;

typedef struct {
    Expr *address;
    Symbol *value;
    Statement *tail;
} ByteGuard;

typedef struct {
    ByteGuard guards[8];
    int16_t delta[8];
    Symbol *base;
    Statement *last;
    unsigned count, large_steps;
    int min, max;
} ByteGuardGroup;

typedef struct {
    Symbol *index, *array;
    Symbol *values[8];
    unsigned adjustment[8];
    unsigned limit;
} GuardRingTail;

#include "word_rows.inc"

/* Initial eight-byte value path: a value lives in arithmetic scratch +0..7.
 * Nested operands are saved on the CPU stack while the RHS is evaluated, so
 * all existing 64-bit assembly helpers see their documented +0/+8 inputs. */
static int wide_scalar(Type t)
{
    return !t.pointers && !t.array && (t.base == TY_LONGLONG || t.base == TY_DOUBLE);
}

static int wide_call_supported(Expr *e);
static int wide_assignment_supported(Expr *e);
static int wide_update_supported(Expr *e);
static int wide_narrow_supported(Expr *e);
static int wide_compare_supported(Expr *e);
static int wide_operand_compatible(Expr *e, Type target);

static int wide_fixed_path_safe(Expr *e)
{
    if (!e)
        return 1;
    if (e->kind == EX_MEMBER)
        return wide_fixed_path_safe(e->left);
    if (e->kind == EX_DEREF && e->left && e->left->kind == EX_BINARY) {
        if (e->left->right && wide_scalar(value_type(e->left->right->type)))
            return 0;

        return wide_fixed_path_safe(e->left->left);
    }

    return 1;
}

static Symbol *wide_fixed_home(Expr *e, unsigned *offset)
{
    *offset = 0;
    while (!cg.parser->no_strength_reduction && e->kind == EX_CAST && e->type.base == TY_LONGLONG &&
           e->left->type.base == TY_LONGLONG && wide_scalar(value_type(e->type)) &&
           wide_scalar(value_type(e->left->type))) {
        e = e->left;
    }

    if (e->kind == EX_OBJECT)
        return e->symbol;
    if (!wide_fixed_path_safe(e))
        return NULL;

    return fixed_memory_object(e, offset);
}

static int wide_address_safe(Expr *e)
{
    unsigned i;

    if (!e)
        return 1;
    if (!e->type.pointers && !e->type.array && e->type.base == TY_DOUBLE)
        return 0;
    if (wide_scalar(value_type(e->type)))
        return 0;
    if (!wide_address_safe(e->left) || !wide_address_safe(e->right) || !wide_address_safe(e->third))
        return 0;

    for (i = 0; i < e->arg_count; ++i) {
        if (!wide_address_safe(e->args[i]))
            return 0;
    }

    return 1;
}

static int wide_lvalue_supported(Expr *e)
{
    unsigned offset;

    if (!e || !wide_scalar(e->type))
        return 0;
    if (wide_fixed_home(e, &offset))
        return 1;

    return (e->kind == EX_DEREF || e->kind == EX_MEMBER) && wide_lvalue_address_supported(e);
}

static int wide_condition_supported(Expr *e);

static int wide_value_supported(Expr *e)
{
    if (!e || e->type.pointers || e->type.array || !numeric(e->type) || e->type.base == TY_FLOAT)
        return 0;

    /* Narrow operands use the scalar path, then extend into the wide slot */
    if (!wide_scalar(value_type(e->type)))
        return wide_mixed_narrow_supported(e);
    if (e->kind == EX_INT || e->kind == EX_OBJECT)
        return 1;
    if (e->kind == EX_CALL && wide_scalar(e->type))
        return wide_call_supported(e);
    if (e->kind == EX_ASSIGN)
        return wide_assignment_supported(e);
    if (e->kind == EX_PRE || e->kind == EX_POST)
        return wide_update_supported(e);
    if (wide_scalar(e->type) && (e->kind == EX_MEMBER || e->kind == EX_DEREF))
        return wide_lvalue_supported(e);

    if (e->kind == EX_CAST) {
        if (e->type.base == TY_LONGLONG && value_type(e->left->type).pointers)
            return wide_address_safe(e->left) || wide_pointer_supported(e->left) ||
                   wide_narrow_supported(e->left) || wide_address_expression_supported(e->left);
        if (e->type.base == TY_DOUBLE) {
            if (e->left->type.base == TY_FLOAT)
                return wide_mixed_narrow_supported(e->left);

            return wide_value_supported(e->left);
        }
        if (e->type.base == TY_LONGLONG && e->left->type.base == TY_FLOAT)
            return wide_mixed_narrow_supported(e->left);
        if (e->left->type.base == TY_DOUBLE)
            return wide_value_supported(e->left);

        return wide_scalar(e->type) && wide_value_supported(e->left);
    }

    if (e->kind == EX_UNARY && wide_scalar(e->type) &&
        (e->op == '+' || e->op == '-' || e->op == '~'))
        return wide_value_supported(e->left);
    if (e->kind == EX_CHOOSE)
        return wide_condition_supported(e->left) && wide_value_supported(e->right) &&
               wide_value_supported(e->third);
    if (e->kind == EX_COMMA)
        return (wide_address_safe(e->left) || wide_discard_supported(e->left)) &&
               wide_value_supported(e->right);

    if (e->kind == EX_BINARY && wide_scalar(e->type)) {
        if (e->type.base == TY_DOUBLE)
            return (e->op == '+' || e->op == '-' || e->op == '*' || e->op == '/') &&
                   wide_operand_compatible(e->left, e->type) &&
                   wide_operand_compatible(e->right, e->type);

        switch (e->op) {
        case '+':
        case '-':
        case '*':
        case '/':
        case '%':
        case '&':
        case '|':
        case '^':
        case TOK_SHL:
        case TOK_SHR:
            return wide_value_supported(e->left) && wide_value_supported(e->right);
        }
    }

    return 0;
}

static int wide_call_supported(Expr *e)
{
    unsigned i;

    if (!e || e->kind != EX_CALL)
        return 0;

    if (e->left) {
        Type t = value_type(e->left->type);

        if (!function_pointer(t) || !t.signature || !wide_address_safe(e->left))
            return 0;
    } else if (!e->symbol)
        return 0;

    for (i = 0; i < e->arg_count; ++i) {
        Expr *arg = e->args[i];
        Type t = value_type(arg->type);

        if (wide_scalar(t)) {
            if (!wide_value_supported(arg))
                return 0;
        } else if (!wide_address_safe(arg) && !wide_pointer_supported(arg) &&
                   !wide_narrow_supported(arg) && !wide_address_expression_supported(arg) &&
                   !wide_mixed_narrow_supported(arg))
            return 0;
    }

    return 1;
}

static int wide_call_used(Expr *e)
{
    unsigned i;

    if (!wide_call_supported(e))
        return 0;
    if (wide_scalar(value_type(e->type)))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (wide_scalar(value_type(e->args[i]->type)))
            return 1;
    }

    return 0;
}

static int wide_assignment_supported(Expr *e)
{
    if (!e || e->kind != EX_ASSIGN || !wide_scalar(e->type) || !wide_lvalue_supported(e->left))
        return 0;
    if (e->op && e->op != '+' && e->op != '-' && e->op != '*' && e->op != '/' && e->op != '%' &&
        e->op != '&' && e->op != '|' && e->op != '^' && e->op != TOK_SHL && e->op != TOK_SHR)
        return 0;
    if (e->type.base == TY_DOUBLE) {
        if (e->op && e->op != '+' && e->op != '-' && e->op != '*' && e->op != '/')
            return 0;

        return wide_operand_compatible(e->right, e->type);
    }
    if (e->op && e->right->type.base == TY_FLOAT)
        return wide_mixed_narrow_supported(e->right);

    return wide_value_supported(e->right);
}

static int wide_update_supported(Expr *e)
{
    return e && (e->kind == EX_PRE || e->kind == EX_POST) && wide_scalar(e->type) && e->left &&
           wide_lvalue_supported(e->left) && (e->op == TOK_INC || e->op == TOK_DEC);
}

static int wide_narrow_supported(Expr *e)
{
    return e && e->kind == EX_CAST && (e->type.pointers || numeric(e->type)) &&
           !wide_scalar(e->type) && e->left && wide_scalar(value_type(e->left->type)) &&
           (!e->type.pointers || e->left->type.base == TY_LONGLONG) &&
           wide_value_supported(e->left);
}

static int wide_pointer_supported(Expr *e)
{
    if (!e || !e->type.pointers || wide_address_safe(e))
        return 0;
    if (e->kind == EX_CAST && value_type(e->left->type).pointers)
        return wide_pointer_supported(e->left) || wide_narrow_supported(e->left) ||
               wide_address_expression_supported(e->left);
    if (e->kind == EX_CHOOSE)
        return wide_condition_supported(e->left) &&
               (wide_address_safe(e->right) || wide_pointer_supported(e->right) ||
                wide_narrow_supported(e->right) || wide_address_expression_supported(e->right)) &&
               (wide_address_safe(e->third) || wide_pointer_supported(e->third) ||
                wide_narrow_supported(e->third) || wide_address_expression_supported(e->third));
    if (e->kind == EX_COMMA)
        return (wide_address_safe(e->left) || wide_discard_supported(e->left)) &&
               (wide_address_safe(e->right) || wide_pointer_supported(e->right) ||
                wide_narrow_supported(e->right) || wide_address_expression_supported(e->right));
    if (e->kind != EX_BINARY || (e->op != '+' && e->op != '-'))
        return wide_mixed_narrow_supported(e);

    return (wide_address_safe(e->left) || wide_pointer_supported(e->left) ||
            wide_narrow_supported(e->left) || wide_address_expression_supported(e->left) ||
            (e->left->kind == EX_DEREF && e->left->type.array &&
             wide_lvalue_address_supported(e->left))) &&
           (wide_address_safe(e->right) || wide_mixed_narrow_supported(e->right));
}

static int wide_address_expression_supported(Expr *e)
{
    return e && e->kind == EX_ADDRESS && wide_lvalue_address_supported(e->left);
}

static int wide_lvalue_address_supported(Expr *e)
{
    if (!e)
        return 0;
    if (e->kind == EX_OBJECT)
        return 1;
    if (structure_object(e->type) && e->kind == EX_CALL)
        return wide_call_supported(e);
    if (structure_object(e->type) && e->kind == EX_COMMA)
        return (wide_address_safe(e->left) || wide_discard_supported(e->left)) &&
               wide_lvalue_address_supported(e->right);
    if (structure_object(e->type) && e->kind == EX_ASSIGN && !e->op)
        return wide_lvalue_address_supported(e->left) &&
               (wide_address_safe(e->right) || wide_lvalue_address_supported(e->right));
    if (e->kind == EX_DEREF)
        return wide_address_safe(e->left) || wide_pointer_supported(e->left) ||
               wide_narrow_supported(e->left) || wide_address_expression_supported(e->left);
    if (e->kind == EX_MEMBER) {
        if (e->op == TOK_ARROW)
            return wide_address_safe(e->left) || wide_pointer_supported(e->left) ||
                   wide_narrow_supported(e->left) || wide_address_expression_supported(e->left);

        return wide_lvalue_address_supported(e->left);
    }
    if (e->kind == EX_BITFIELD)
        return wide_lvalue_address_supported(e->left);

    return 0;
}

static int narrow_wide_compound_supported(Expr *e)
{
    Type t;

    if (!e || e->kind != EX_ASSIGN || !e->op || e->op == TOK_SHL || e->op == TOK_SHR || !e->left ||
        e->left->kind == EX_OBJECT || e->type.pointers || e->type.array || e->type.is_bool ||
        !numeric(e->type) || e->type.base == TY_FLOAT || e->type.base == TY_DOUBLE ||
        e->type.base == TY_LONGLONG || !wide_scalar(value_type(e->right->type)) ||
        !wide_value_supported(e->right))
        return 0;
    if (!wide_lvalue_address_supported(e->left))
        return 0;

    t = common_type(e->left->type, e->right->type);
    return !t.pointers && (t.base == TY_LONGLONG || t.base == TY_DOUBLE);
}

static int wide_narrow_assignment(Expr *e)
{
    return e && e->kind == EX_ASSIGN && !e->op && e->left && e->left->kind == EX_OBJECT &&
           wide_narrow_supported(e->right);
}

static int wide_compare_supported(Expr *e)
{
    return e && e->kind == EX_BINARY && comparison(e->op) &&
           wide_scalar(common_type(e->left->type, e->right->type)) &&
           wide_operand_compatible(e->left, common_type(e->left->type, e->right->type)) &&
           wide_operand_compatible(e->right, common_type(e->left->type, e->right->type));
}

static int wide_operand_compatible(Expr *e, Type target)
{
    Type source = value_type(e->type);

    if (target.base == TY_DOUBLE && source.base == TY_FLOAT)
        return wide_mixed_narrow_supported(e);
    if (target.base != TY_DOUBLE && source.base == TY_DOUBLE)
        return 0;

    return wide_value_supported(e);
}

static int wide_mixed_narrow_supported(Expr *e)
{
    if (!e || wide_scalar(value_type(e->type)))
        return 0;
    if (wide_address_safe(e) || wide_compare_supported(e) || wide_narrow_supported(e) ||
        narrow_wide_compound_supported(e))
        return 1;

    switch (e->kind) {
    case EX_ADDRESS:
        return wide_lvalue_address_supported(e->left);
    case EX_MEMBER:
    case EX_DEREF:
    case EX_BITFIELD:
        return wide_lvalue_address_supported(e);
    case EX_PRE:
    case EX_POST:
        return wide_lvalue_address_supported(e->left);
    case EX_CALL:
        return wide_call_supported(e);
    case EX_BINARY:
        if (e->op == TOK_LAND || e->op == TOK_LOR)
            return wide_condition_supported(e->left) && wide_condition_supported(e->right);

        return wide_mixed_narrow_supported(e->left) && wide_mixed_narrow_supported(e->right);
    case EX_COMMA:
        return (wide_address_safe(e->left) || wide_discard_supported(e->left)) &&
               wide_mixed_narrow_supported(e->right);
    case EX_UNARY:
        return e->op == '!' ? wide_condition_supported(e->left)
                            : wide_mixed_narrow_supported(e->left);
    case EX_CAST:
        return wide_mixed_narrow_supported(e->left);
    case EX_CHOOSE:
        return wide_condition_supported(e->left) && wide_mixed_narrow_supported(e->right) &&
               wide_mixed_narrow_supported(e->third);
    case EX_ASSIGN:
        return wide_lvalue_address_supported(e->left) && wide_mixed_narrow_supported(e->right);
    default:
        return 0;
    }
}

static int wide_condition_supported(Expr *e)
{
    if (!e)
        return 0;
    if (wide_address_safe(e) || wide_compare_supported(e))
        return 1;
    if (wide_scalar(value_type(e->type)))
        return wide_value_supported(e);
    if (e->kind == EX_BINARY && (e->op == TOK_LAND || e->op == TOK_LOR))
        return wide_condition_supported(e->left) && wide_condition_supported(e->right);
    if ((e->kind == EX_UNARY && e->op == '!') ||
        (e->kind == EX_CAST && e->type.is_bool && !e->type.pointers))
        return wide_condition_supported(e->left);

    return wide_mixed_narrow_supported(e);
}

#include "wide_emit.inc"

#include "loop_emit.inc"
#include "function_emit.inc"
#include "program_emit.inc"
