/* Fixed near objects keep their symbol base in the memory operand. Only the
 * subscript displacement is evaluated into X, or supplied by a validated
 * retained X/Y loop binding. Pointer variables, locals, volatile accesses and wide values keep
 * their established lowering. Valid array accesses stay in the near bank. */
typedef struct {
    Symbol *base;
    Expr *index;
    unsigned scale, offset;
    int reg, save_x;
    unsigned cursor_word;
} IndexedOperand;

/* Byte-offset expressions often cross a pointer cast on their way to the
 * final lvalue. Walk the pointer side with its original element stride. */
static Symbol *indexed_near_base(Expr *e, Expr **index, unsigned *scale, unsigned *offset)
{
    Expr *term;

    unsigned stride;
    uint32_t constant;

    if (e->kind == EX_OBJECT && e->type.array && !e->type.banked && width(e->type) <= 65536)
        return e->symbol;
    if (far_pointer(value_type(e->type)))
        return NULL;
    if (e->kind == EX_CAST && value_type(e->type).pointers && value_type(e->left->type).pointers &&
        !far_pointer(value_type(e->left->type)))
        return indexed_near_base(e->left, index, scale, offset);
    if (e->kind != EX_BINARY || e->op != '+' || !value_type(e->left->type).pointers)
        return NULL;

    term = e->right;
    stride = width(pointed_type(value_type(e->left->type)));

    if (!stride || stride > 65535 || term->type.pointers || term->type.array ||
        term->type.base == TY_FLOAT || reg_width(term->type) != 2)
        return NULL;

    if (integer_constant(term, &constant)) {
        if ((!term->type.is_unsigned && (int16_t)constant < 0) ||
            constant > (65535 - *offset) / stride)
            return NULL;

        *offset += constant * stride;
    } else {
        if (*index || (!term->type.is_unsigned && (!term->known.valid || term->known.min < 0)))
            return NULL;

        *index = term;
        *scale = stride;
    }

    return indexed_near_base(e->left, index, scale, offset);
}

static int indexed_operand(Expr *e, IndexedOperand *out)
{
    Expr *root = e, *address, *base;
    Symbol *symbol;

    unsigned offset = 0, base_offset = 0, scale;
    uint32_t constant;
    int pointer;

    if (cg.parser->no_indexed_operands || volatile_expression(e) || e->type.array ||
        e->type.banked || structure_object(e->type) || e->type.base == TY_FLOAT ||
        reg_width(e->type) != 2)
        return 0;

    if (e->kind == EX_MEMBER)
        root = member_root(e, &offset, &pointer);
    else
        pointer = 0;

    if (!pointer && root->kind != EX_DEREF)
        return 0;

    address = pointer ? root : root->left;

    /* Wide functions retain this cursor without the later line passes */
    if (cg.function->uses_wide && bound_state.cursor &&
        strength_pointer_plan(address, &scale) == bound_state.cursor)
        return 0;

    if (address->kind != EX_BINARY || address->op != '+' || !address->left->type.array ||
        address->left->type.banked) {
        Expr *index = NULL;

        if (offset > 65535 || !(symbol = indexed_near_base(address, &index, &scale, &offset)) ||
            !index || symbol->owner || symbol->dpage ||
            (width(symbol->type) && offset + width(e->type) > width(symbol->type)) ||
            offset + width(e->type) > 65536)
            return 0;

        *out = (IndexedOperand){symbol, index, scale, offset, 0, 0};
        return 1;
    }

    base = address->left;

    if (integer_constant(address->right, &constant))
        return 0;
    if (!base->type.array || base->type.banked || address->right->type.pointers ||
        address->right->type.array || address->right->type.base == TY_FLOAT ||
        reg_width(address->right->type) != 2)
        return 0;

    symbol = base->kind == EX_OBJECT ? base->symbol : fixed_memory_object(base, &base_offset);

    if (!symbol || symbol->owner || symbol->dpage || symbol->type.banked)
        return 0;

    scale = width(pointed_type(value_type(base->type)));

    if (!scale || scale > 65535 || width(base->type) > 65536 || offset + width(e->type) > scale)
        return 0;

    out->base = symbol;
    out->index = address->right;
    out->scale = scale;
    out->offset = base_offset + offset;
    out->reg = out->save_x = 0;
    out->cursor_word = 0;
    return 1;
}

/* Retained displacements are affine in one private loop counter. Narrowing
 * casts, other variables and side effects retain the ordinary evaluated path. */
static int word_left_shift_factor(Expr *e, uint32_t *factor)
{
    uint32_t count;

    if (e->kind != EX_BINARY || e->op != TOK_SHL || e->type.base != TY_INT || e->type.pointers ||
        reg_width(e->type) != 2 || reg_width(e->right->type) > 4 ||
        !integer_constant(e->right, &count) || count >= 16)
        return 0;

    *factor = 1u << count;
    return 1;
}

static int retained_affine_for(Expr *e, Symbol *index, unsigned *a, unsigned *b)
{
    unsigned x, y, z, w;
    uint32_t n;

    if (integer_constant(e, &n)) {
        *a = 0;
        *b = n & 65535;
        return 1;
    }
    if (e->kind == EX_OBJECT && e->symbol == index) {
        *a = 1;
        *b = 0;
        return 1;
    }
    if (e->kind == EX_CAST && width(e->type) == 2 && reg_width(e->left->type) == 2)
        return retained_affine_for(e->left, index, a, b);
    if (word_left_shift_factor(e, &n) && retained_affine_for(e->left, index, &x, &y)) {
        *a = (x * n) & 65535;
        *b = (y * n) & 65535;
        return 1;
    }
    if (e->kind != EX_BINARY || !retained_affine_for(e->left, index, &x, &y) ||
        !retained_affine_for(e->right, index, &z, &w))
        return 0;
    if (e->op == '+' || e->op == '-') {
        *a = (x + (e->op == '+' ? z : 0u - z)) & 65535;
        *b = (y + (e->op == '+' ? w : 0u - w)) & 65535;
        return 1;
    }
    if (e->op == '*' && (!x || !z)) {
        *a = (x * w + z * y) & 65535;
        *b = (y * w) & 65535;
        return 1;
    }

    return 0;
}

/* Pure nonvolatile arithmetic may commute a memory add/bitwise operation.
 * The destination subscript is still selected before evaluating its RHS. */
static int indexed_pure(Expr *e)
{
    if (!e || volatile_expression(e) || e->kind == EX_CALL || e->kind == EX_ASSIGN ||
        e->kind == EX_PRE || e->kind == EX_POST || e->kind == EX_ADDRESS ||
        (!e->type.pointers && !e->type.array &&
         (e->type.base == TY_FLOAT || reg_width(e->type) > 2)))
        return 0;

    return (!e->left || indexed_pure(e->left)) && (!e->right || indexed_pure(e->right)) &&
           (!e->third || indexed_pure(e->third));
}

static Expr *indexed_repeated_word_update(Expr *e)
{
    if (cg.parser->no_body_optimizations || !e || e->kind != EX_ASSIGN || e->op ||
        width(e->type) != 2)
        return NULL;

    Expr *rhs = word_bits(e->right);

    if (rhs->kind != EX_BINARY || rhs->type.base != TY_INT || rhs->type.pointers ||
        !basic_integer_op(rhs->op) || !indexed_pure(e->left) || !indexed_pure(rhs->right) ||
        !body_equal(e->left, rhs->left))
        return NULL;

    return rhs;
}
