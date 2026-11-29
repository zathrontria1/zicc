/* Two discarded low/high-byte stores to adjacent near RAM can share one A16
 * store. Only private word sources and pure, stable indices participate. */
static int store_integer(Type t)
{
    return !t.pointers && !t.array && !t.is_bool && (t.base == TY_INT || t.base == TY_CHAR);
}

static Expr *store_casts(Expr *e)
{
    while (e && e->kind == EX_CAST && store_integer(e->type) && store_integer(e->left->type)) {
        e = e->left;
    }

    return e;
}

static Expr *store_word_casts(Expr *e)
{
    while (e && e->kind == EX_CAST && store_integer(e->type) && width(e->type) == 2 &&
           store_integer(e->left->type) && width(e->left->type) == 2) {
        e = e->left;
    }

    return e;
}

static Symbol *store_bytes_source(Expr *low, Expr *high)
{
    uint32_t n;
    Expr *source;

    low = store_casts(low);
    high = store_casts(high);

    if (low && low->kind == EX_BINARY && low->op == '&' && integer_constant(low->right, &n) &&
        n == 255)
        low = store_casts(low->left);
    if (!high || high->kind != EX_BINARY || high->op != TOK_SHR ||
        !integer_constant(high->right, &n) || n != 8)
        return NULL;

    source = store_word_casts(high->left);

    if (!source || source->kind != EX_OBJECT || source->type.array || source->type.pointers ||
        source->type.base != TY_INT || object_volatile(source->type) ||
        !loop_private(source->symbol))
        return NULL;

    /* Low-byte casts may truncate; the shift input must retain the full word */
    low = store_word_casts(low);
    return low && low->kind == EX_OBJECT && low->symbol == source->symbol ? source->symbol : NULL;
}

static int store_index_pure(Expr *e)
{
    if (!e || !store_integer(e->type))
        return 0;
    if (e->kind == EX_INT)
        return 1;
    if (e->kind == EX_OBJECT)
        return !object_volatile(e->type) && loop_private(e->symbol);
    if (e->kind == EX_CAST)
        return store_index_pure(e->left);

    return e->kind == EX_BINARY &&
           (e->op == '+' || e->op == '-' || e->op == '*' || e->op == '&' || e->op == '|' ||
            e->op == '^' || e->op == TOK_SHL || e->op == TOK_SHR) &&
           store_index_pure(e->left) && store_index_pure(e->right);
}

static int store_same_index(Expr *a, Expr *b)
{
    if (!a || !b)
        return a == b;
    if (a->kind != b->kind || a->op != b->op ||
        !same_type(unqualified_value(a->type), unqualified_value(b->type)))
        return 0;
    if (a->kind == EX_OBJECT)
        return a->symbol == b->symbol;
    if (a->kind == EX_INT)
        return a->value == b->value;

    return store_same_index(a->left, b->left) && store_same_index(a->right, b->right);
}

static Expr *store_index_base(Expr *e, int32_t *offset)
{
    uint32_t n;

    /* Only peel non-narrowing casts and a literal final displacement. The
     * original first index is still evaluated; this does not fold its wrap. */
    e = store_word_casts(e);

    *offset = 0;
    if (e->kind == EX_BINARY && (e->op == '+' || e->op == '-') && integer_constant(e->right, &n) &&
        reg_width(e->right->type) == 2) {
        *offset = e->right->type.is_unsigned ? (int32_t)(n & 65535) : (int32_t)(int16_t)n;
        if (e->op == '-') {
            *offset = -*offset;
        }

        return e->left;
    }

    return e;
}

static int store_ram(Symbol *s)
{
    return s && !s->dpage && !s->type.banked && !object_volatile(s->type) &&
           !object_constant(s->type) && width(s->type) <= 65536;
}

static int store_pair_candidate(Statement *s)
{
    Expr *a, *b, *first, *second;
    IndexedOperand low, high;
    int32_t x, y;
    uint32_t val_a = 0, val_b = 0;
    int const_bytes;

    if (cg.parser->no_store_fusion || cg.parser->no_strength_reduction ||
        cg.parser->no_body_optimizations || s->kind != ST_EXPR || !s->next ||
        s->next->kind != ST_EXPR)
        return 0;

    a = s->expression;
    b = s->next->expression;

    if (!a || !b || a->kind != EX_ASSIGN || b->kind != EX_ASSIGN || a->op || b->op ||
        !store_integer(a->type) || !store_integer(b->type) || width(a->type) != 1 ||
        width(b->type) != 1 || volatile_expression(a) || volatile_expression(b))
        return 0;

    const_bytes = integer_constant(a->right, &val_a) && integer_constant(b->right, &val_b);

    if (!const_bytes && !store_bytes_source(a->right, b->right))
        return 0;

    {
        unsigned off_a = 0, off_b = 0;
        Symbol *base_a = fixed_memory_object(a->left, &off_a);
        Symbol *base_b = fixed_memory_object(b->left, &off_b);

        if (base_a && base_a == base_b && store_ram(base_a) && off_b == off_a + 1 &&
            off_a + 2 <= width(base_a->type))
            return 1;
    }

    if (!store_bytes_source(a->right, b->right))
        return 0;
    if (!indexed_operand(a->left, &low) || !indexed_operand(b->left, &high) ||
        low.base != high.base || low.scale != 1 || high.scale != 1 || low.base->owner ||
        !store_ram(low.base) || !store_index_pure(low.index) || !store_index_pure(high.index))
        return 0;

    first = store_index_base(low.index, &x);
    second = store_index_base(high.index, &y);
    return store_same_index(first, second) &&
           (int64_t)y + high.offset == (int64_t)x + low.offset + 1;
}

typedef struct {
    Statement *first, *last;
    Symbol *home;
    unsigned offset, mask;
} BitfieldStores;
