// 64-bit integer and binary64 wide value lowering

static int wide_integer_literal(Expr *e)
{
    return e->kind == EX_INT && numeric(e->type) && e->type.base != TY_FLOAT &&
           e->type.base != TY_DOUBLE;
}

static unsigned wide_unsigned_size(Expr *e)
{
    Type t;

    while (e->kind == EX_CAST && !e->type.pointers && e->type.base == TY_LONGLONG) {
        e = e->left;
    }

    t = value_type(e->type);

    if (!numeric(t) || t.pointers || t.base == TY_FLOAT || t.base == TY_DOUBLE)
        return 0;
    if (e->kind == EX_INT) {
        uint64_t bits = initializer_cast64(((uint64_t)e->value_high << 32) | e->value, t);

        return bits <= 65535 ? 2 : bits <= UINT32_MAX ? 4 : 0;
    }

    return (t.is_unsigned || t.is_bool) && width(t) <= 4 ? reg_width(t) : 0;
}

static Symbol *vr_base(Expr *e);

enum { WIDEN_FULL, WIDEN_HIGH, WIDEN_LOW };

static int body_step_direction(Expr *e, Symbol *v);
static int body_asm_statements(Statement *s);
static int body_direct_integer_stores(Statement *s, Symbol *index, int literals);

static Symbol *bounded_wide_induction(Statement *s, uint32_t *begin, uint32_t *end)
{
    Statement *initial = body_single(s->initial);
    Expr *test = s->expression, *init;
    Symbol *index;

    if (cg.parser->no_strength_reduction || cg.function->jump_label_count || cg.switch_depth ||
        s->kind != ST_FOR || !test || test->kind != EX_BINARY ||
        (test->op != '<' && test->op != TOK_LE) || test->left->kind != EX_OBJECT ||
        test->left->type.pointers || test->left->type.base != TY_LONGLONG || !initial ||
        initial->next || initial->kind != ST_EXPR || !(init = initial->expression) ||
        init->kind != EX_ASSIGN || init->op || !body_equal(init->left, test->left))
        return NULL;

    index = test->left->symbol;

    if (object_volatile(index->type) ||
        (!loop_private(index) &&
         (index->owner || !body_direct_integer_stores(s->body, index, 0))) ||
        body_step_direction(s->step, index) != 1 || dp_counter_modified(s->body, index) ||
        body_asm_statements(s->body) || wide_unsigned_size(init->right) != 2 ||
        !integer_constant(init->right, begin) || *begin > 65535 ||
        wide_unsigned_size(test->right) != 2 || !integer_constant(test->right, end) || *end > 65535)
        return NULL;

    *end += test->op == TOK_LE;
    return *end <= 65535 ? index : NULL;
}
