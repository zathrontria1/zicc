/* Loop strength reduction. Keep C indices unchanged and give each invariant
 * base/index pair a private near cursor in the invocation's stack frame. */
/* X-writing instructions of a bound cursor are recorded so the region scan
 * can tell them from any other write to X. */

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

static InductionCursor *strength_find(Symbol *base, Symbol *index)
{
    unsigned i;

    for (i = 0; i < cg.cursor_count; ++i) {
        if (cg.cursors[i].base == base && cg.cursors[i].index == index)
            return &cg.cursors[i];
    }

    return NULL;
}

static InductionCursor *strength_pointer_plan(Expr *e, unsigned *delta)
{
    Symbol *index;
    InductionCursor *c;

    if (e->kind != EX_BINARY || e->op != '+' || e->left->kind != EX_OBJECT ||
        !strength_affine(e->right, &index, delta))
        return NULL;

    c = strength_find(e->left->symbol, index);

    if (!c)
        return NULL;

    *delta = (*delta * c->scale) & 0xFFFF;
    return c;
}
