/* Select native word operations before falling back to the helper ABI */
static int basic_integer_op(int op)
{
    return op == '+' || op == '-' || op == '&' || op == '|' || op == '^';
}

static int integer_constant(Expr *e, uint32_t *value)
{
    uint32_t v;
    Type t = e->type;

    if (t.pointers || t.array || t.base == TY_FLOAT)
        return 0;

    if (e->kind == EX_INT)
        v = e->value;
    else if (e->kind == EX_CAST) {
        if (!integer_constant(e->left, &v))
            return 0;
    } else
        return 0;

    if (t.base == TY_CHAR) {
        v &= 255;

        if (!t.is_unsigned && (v & 128))
            v |= 0xFFFFFF00u;
    } else if (reg_width(t) == 2) {
        v &= 65535;

        if (!t.is_unsigned && (v & 32768))
            v |= 0xFFFF0000u;
    }

    *value = v;
    return 1;
}

static int identity_binary_operand(Expr *e, Expr **keep)
{
    Type t;
    uint32_t lv = 0, rv = 0, mask;

    if (!e || e->kind != EX_BINARY)
        return 0;

    t = binary_operands(e->left, e->right, e->op);

    if (t.base == TY_FLOAT)
        return 0;

    if (t.pointers) {
        if (!value_type(e->right->type).pointers && integer_constant(e->right, &rv) && !rv &&
            (e->op == '+' || e->op == '-')) {
            *keep = e->left;
            return 1;
        }
        if (!value_type(e->left->type).pointers && integer_constant(e->left, &lv) && !lv &&
            e->op == '+') {
            *keep = e->right;
            return 1;
        }

        return 0;
    }

    mask = reg_width(t) == 2 ? 65535u : UINT32_MAX;

    if (integer_constant(e->right, &rv)) {
        uint32_t m = rv & mask;

        if ((!m && (e->op == '+' || e->op == '-' || e->op == '|' || e->op == '^' ||
                    e->op == TOK_SHL || e->op == TOK_SHR)) ||
            (m == mask && e->op == '&') || (m == 1 && (e->op == '*' || e->op == '/'))) {
            *keep = e->left;
            return 1;
        }
    }

    if (integer_constant(e->left, &lv)) {
        uint32_t m = lv & mask;

        if ((!m && (e->op == '+' || e->op == '|' || e->op == '^')) || (m == mask && e->op == '&') ||
            (m == 1 && e->op == '*')) {
            *keep = e->right;
            return 1;
        }
    }

    return 0;
}

static Symbol *leaf_parameter(Function *f, unsigned index)
{
    unsigned j;

    for (j = 0; j < cg.parser->symbol_count; ++j) {
        Symbol *v = &cg.parser->symbols[j];

        if (v->owner == f->id && v->scope == 0 && !strcmp(v->name, f->symbol->param_names[index]))
            return v;
    }

    return NULL;
}
