/* $0000-$0001 are compiler-owned and never contain a C object's home. Every
 * borrowing region saves the incoming word, including regions in handlers.
 * This permits nested regions, recursive callees and asynchronous interrupts
 * without adding $00 to the handler-wide arithmetic-scratch mask. */
static int dp_counter_modified_expr(Expr *e, Symbol *symbol)
{
    unsigned i;

    if (!e)
        return 0;
    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
        e->left->kind == EX_OBJECT && e->left->symbol == symbol)
        return 1;
    if (dp_counter_modified_expr(e->left, symbol) || dp_counter_modified_expr(e->right, symbol) ||
        dp_counter_modified_expr(e->third, symbol))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (dp_counter_modified_expr(e->args[i], symbol))
            return 1;
    }

    return 0;
}

static int dp_counter_modified(Statement *s, Symbol *symbol)
{
    for (; s; s = s->next) {
        /* Return would bypass the region's local restore. Ordinary calls are
         * safe: callees which borrow the word obey this same save contract. */
        if (s->kind == ST_RETURN || dp_counter_modified_expr(s->expression, symbol) ||
            dp_counter_modified_expr(s->step, symbol) || dp_counter_modified(s->initial, symbol) ||
            dp_counter_modified(s->body, symbol) || dp_counter_modified(s->alternate, symbol))
            return 1;
    }

    return 0;
}
