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
static int body_effect(Expr *e);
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

static int word_integer(Type t)
{
    return t.base == TY_INT && !t.pointers && !t.array;
}

static Expr *word_bits(Expr *e);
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

static int literal_integer_tree(Expr *e);

static String *scalar_string_literal(Expr *e);

// Split a word index expression into index + constant delta
static int strength_affine(Expr *e, Symbol **index, unsigned *delta)
{
    if (e->kind == EX_CAST && value_width(e->type) == 2 && value_width(e->left->type) == 2)
        return strength_affine(e->left, index, delta);
    if (e->kind == EX_OBJECT && e->type.base == TY_INT && !e->type.pointers && !e->type.array) {
        *index = e->symbol;
        *delta = 0;
        return 1;
    }
    if (e->kind == EX_BINARY && (e->op == '+' || e->op == '-') && reg_width(e->type) == 2 &&
        e->right->kind == EX_INT && !e->right->type.pointers && e->right->type.base != TY_FLOAT &&
        strength_affine(e->left, index, delta)) {
        *delta = (*delta + (e->op == '+' ? e->right->value : 0u - e->right->value)) & 0xFFFF;
        return 1;
    }

    return 0;
}
static int lftr_object(Expr *e, Symbol *v)
{
    return e && e->kind == EX_OBJECT && e->symbol == v;
}
static int loop_private(Symbol *s);
static unsigned scalar_writes_expr(Expr *e, Symbol *v);

#include "shared_elements.inc"
// Return the destination of a plain memset call the copy selector may expand
static Expr *memset_destination(Expr *e)
{
    Symbol *fn;

    if (e->kind != EX_CALL || e->left || e->string || cg.parser->no_copy_selection)
        return NULL;

    fn = e->symbol;

    if (strcmp(fn->asm_name, "memset") || fn->defined || fn->internal || fn->old_style ||
        fn->variadic || fn->param_count != 3 || e->arg_count != 3 || fn->type.base != TY_VOID ||
        fn->type.pointers != 1 || far_pointer(fn->type) ||
        !same_type(value_type(fn->type), value_type(fn->params[0])) ||
        !word_integer(fn->params[1]) || !word_integer(fn->params[2]))
        return NULL;

    return e->args[0];
}

static int body_discard_effect(Expr *e);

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
// Pick the case a constant switch control reaches
static Statement *switch_constant_case(Statement *s)
{
    Expr *control = s->expression;
    uint64_t value =
        initializer_cast64(((uint64_t)control->value_high << 32) | control->value, control->type);
    unsigned low = (uint32_t)value,
             high = reg_width(control->type) == 8 ? (uint32_t)(value >> 32) : 0;
    Statement *item, *fallback = NULL;

    for (item = s->cases; item; item = item->case_next) {
        if (item->is_default)
            fallback = item;
        else if (item->case_value == low && item->case_value_high == high)
            return item;
    }

    return fallback;
}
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

static KnownValue known_type(Type t);
static KnownValue known_constant(uint32_t n, Type t);
static KnownValue known_cast(KnownValue v, Type t);
static KnownValue known_binary(int op, KnownValue a, KnownValue b, Type t);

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

static int wide_integer_literal(Expr *e)
{
    return e->kind == EX_INT && numeric(e->type) && e->type.base != TY_FLOAT &&
           e->type.base != TY_DOUBLE;
}

static Symbol *vr_base(Expr *e);

static int body_step_direction(Expr *e, Symbol *v);
static int body_asm_statements(Statement *s);

static int reduction_statements(Statement *s, Statement **out, unsigned *count, unsigned limit);
static int reduction_object(Expr *e, Symbol *s);
static int reduction_zero(Expr *e);
#include "function_emit.inc"
#include "program_emit.inc"
