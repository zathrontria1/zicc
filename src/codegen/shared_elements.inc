/* Expression-local sharing needs no persistent cache or alias invalidation.
 * Only scalar/array names, integer literals and pure arithmetic form addresses.
 * In particular calls, dereferences, assignments and increments are barriers. */
static int element_address_pure(Expr *e)
{
    if (!e || e->type.base == TY_FLOAT)
        return 0;
    if (e->kind == EX_OBJECT)
        return !e->symbol->function;
    if (e->kind == EX_INT)
        return 1;
    if (e->kind == EX_CAST)
        return element_address_pure(e->left);
    if (e->kind == EX_UNARY && (e->op == '+' || e->op == '-' || e->op == '~' || e->op == '!'))
        return element_address_pure(e->left);

    return e->kind == EX_BINARY && element_address_pure(e->left) && element_address_pure(e->right);
}

static int same_element_address(Expr *a, Expr *b)
{
    if (a->kind != b->kind || !same_type(a->type, b->type))
        return 0;
    if (a->kind == EX_OBJECT)
        return a->symbol == b->symbol;
    if (a->kind == EX_INT)
        return a->value == b->value;
    if (a->kind == EX_CAST)
        return same_element_address(a->left, b->left);
    if (a->kind == EX_UNARY)
        return a->op == b->op && same_element_address(a->left, b->left);

    return a->kind == EX_BINARY && a->op == b->op && same_element_address(a->left, b->left) &&
           same_element_address(a->right, b->right);
}

static Expr *element_member(Expr *e, Expr **address, unsigned *offset)
{
    int pointer;
    Expr *root;

    while (e->kind == EX_CAST) {
        if (!numeric(e->type) || e->type.base == TY_FLOAT)
            return NULL;

        e = e->left;
    }

    if (e->kind != EX_MEMBER || !numeric(e->type) || e->type.base == TY_FLOAT)
        return NULL;

    root = member_root(e, offset, &pointer);

    if (!pointer) {
        if (root->kind != EX_DEREF)
            return NULL;

        root = root->left;
    }

    if (root->type.base != TY_STRUCT || value_type(root->type).pointers != 1 ||
        !element_address_pure(root))
        return NULL;

    *address = root;
    return e;
}
