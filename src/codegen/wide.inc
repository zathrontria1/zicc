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

/* Check or emit a word of an immediate, scalar home or fixed array element.
 * Widened signed word objects need runtime sign extension and use fallback. */
static int direct_operand(Expr *e, Type target, unsigned high, int emit)
{
    if (volatile_expression(e))
        return 0;

    uint32_t v;
    Symbol *s;

    unsigned offset = 0;

    if (e->type.pointers || e->type.array || e->type.base == TY_FLOAT) {
        if (value_type(e->type).pointers && !far_pointer(value_type(e->type)) &&
            reg_width(target) == 2 && !high) {
            s = near_object_address(e, &offset);

            if (s && !s->owner && !s->type.banked) {
                if (emit) {
                    s->used = 1;
                    code("#.loword(_%s+$%04X)", s->asm_name, offset);
                }

                return 1;
            }
        }

        return 0;
    }

    if (integer_constant(e, &v)) {
        if (emit) {
            code("#$%04X", (v >> (high ? 16 : 0)) & 65535);
        }

        return 1;
    }

    if (reg_width(target) == 2 && !high) {
        Expr *sh = e;

        if (sh->kind == EX_CAST && !sh->type.pointers && !sh->type.is_bool &&
            width(sh->type) == 2 && sh->type.base == TY_INT)
            sh = sh->left;
        if (sh->kind == EX_BINARY && sh->op == TOK_SHR && sh->right->kind == EX_INT &&
            sh->right->value == 16 && !sh->left->type.pointers && width(sh->left->type) == 4 &&
            sh->left->type.base == TY_LONG && direct_operand(sh->left, sh->left->type, 1, 0))
            return direct_operand(sh->left, sh->left->type, 1, emit);
    }

    if (e->kind == EX_CAST) {
        if (reg_width(e->type) != reg_width(e->left->type) || e->type.base == TY_CHAR)
            return 0;

        /* A word cast can change the extension required by a wider use */
        if (reg_width(target) == 4 && reg_width(e->type) == 2 &&
            e->type.is_unsigned != e->left->type.is_unsigned)
            return 0;

        return direct_operand(e->left, target, high, emit);
    }

    if (width(e->type) == 1)
        return 0;

    if (reg_width(target) == 4 && reg_width(e->type) == 2) {
        int negative = 0;

        if (!e->type.is_unsigned) {
            if (e->kind != EX_OBJECT || !e->known.valid || (e->known.min < 0 && e->known.max >= 0))
                return 0;

            negative = e->known.max < 0;
        }

        if (high) {
            if (emit)
                code(negative ? "#$FFFF" : "#$0000");

            return 1;
        }
    }

    s = e->kind == EX_OBJECT ? e->symbol : fixed_memory_object(e, &offset);

    if (!s)
        return 0;
    if (s == cg.scalar_first || s == cg.numeric_index || s == cg.numeric_recurrence ||
        (s == cg.retained_index && (cg.retained_y == 1 || cg.retained_y == 2)))
        return 0;

    if (emit)
        array_operand(s, offset + high * 2);

    return 1;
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
