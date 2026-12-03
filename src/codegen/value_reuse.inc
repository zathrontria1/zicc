/* Typed dominated value reuse. Bind at the original evaluation, never hoist a
 * mutable load across a loop or speculate a read onto a new path. */
typedef struct {
    unsigned char symbols[BODY_SLOTS], bases[BODY_SLOTS];
    int unknown;
} VrEffects;

static int vr_integer(Type t)
{
    return !t.pointers && !t.array && !object_volatile(t) &&
           (t.base == TY_INT || t.base == TY_CHAR);
}

static int vr_scalar_object(Symbol *s)
{
    return s && vr_integer(s->type) &&
           (body_private(s) || (!s->type.banked && !object_volatile(s->type)));
}

static int vr_index(Expr *e)
{
    if (!e || !vr_integer(e->type))
        return 0;
    if (e->kind == EX_INT)
        return 1;
    if (e->kind == EX_OBJECT)
        return body_private(e->symbol);
    if (e->kind == EX_CAST)
        return vr_index(e->left);

    return e->kind == EX_BINARY &&
           (basic_integer_op(e->op) || e->op == '*' || e->op == TOK_SHL || e->op == TOK_SHR) &&
           vr_index(e->left) && vr_index(e->right);
}

static Symbol *vr_base(Expr *e)
{
    unsigned offset = 0;

    if (!e)
        return NULL;
    if (e->kind == EX_OBJECT && e->type.array && !e->symbol->owner)
        return e->symbol;
    if (e->kind == EX_MEMBER && e->type.array) {
        Symbol *s = fixed_memory_object(e, &offset);

        return s && !s->owner ? s : NULL;
    }
    if (e->kind == EX_BINARY && (e->op == '+' || e->op == '-') &&
        value_type(e->left->type).pointers && vr_index(e->right))
        return vr_base(e->left);

    return NULL;
}

static Symbol *vr_load(Expr *e)
{
    Symbol *s;

    if (!e || e->kind != EX_DEREF || !vr_integer(e->type) || volatile_expression(e))
        return NULL;

    s = vr_base(e->left);
    return s && !object_volatile(s->type) ? s : NULL;
}

static int vr_immutable(Symbol *s)
{
    return s && ((s->type.banked && !s->wram) || object_constant(s->type));
}

static int vr_pure(Expr *e)
{
    if (!e || !vr_integer(e->type))
        return 0;
    if (e->kind == EX_INT)
        return 1;
    if (e->kind == EX_OBJECT)
        return vr_scalar_object(e->symbol);
    if (vr_load(e))
        return 1;
    if (e->kind == EX_CAST)
        return vr_pure(e->left);
    if (e->kind == EX_UNARY && (e->op == '+' || e->op == '-' || e->op == '~'))
        return vr_pure(e->left);

    return e->kind == EX_BINARY &&
           (basic_integer_op(e->op) || e->op == '*' || e->op == TOK_SHL || e->op == TOK_SHR) &&
           vr_pure(e->left) && vr_pure(e->right);
}

static int vr_private_far(Symbol *v)
{
    return loop_private(v) && !object_volatile(v->type) && !structure_object(v->type) &&
           !v->type.array && far_pointer(value_type(v->type));
}

static int vr_private_binary32(Symbol *v)
{
    return v->type.base == TY_FLOAT && !v->type.pointers && !object_volatile(v->type) &&
           loop_private(v);
}

static void vr_effect_expr(VrEffects *effects, Expr *e)
{
    unsigned i;

    if (!e)
        return;
    if (e->kind == EX_CALL || volatile_expression(e))
        effects->unknown = 1;

    if (e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) {
        Expr *target = e->left;
        Symbol *s = NULL;

        unsigned offset = 0;

        if (target->kind == EX_OBJECT)
            effects->symbols[body_symbol(target->symbol)] = 1;
        else if (target->kind == EX_DEREF)
            s = vr_base(target->left);
        else if (target->kind == EX_MEMBER)
            s = fixed_memory_object(target, &offset);

        if (s)
            effects->bases[body_symbol(s)] = 1;
        else if (target->kind != EX_OBJECT)
            effects->unknown = 1;
    }

    vr_effect_expr(effects, e->left);
    vr_effect_expr(effects, e->right);
    vr_effect_expr(effects, e->third);

    for (i = 0; i < e->arg_count; ++i) {
        vr_effect_expr(effects, e->args[i]);
    }
}

static void vr_effect_statements(VrEffects *effects, Statement *s)
{
    for (; s; s = s->next) {
        vr_effect_expr(effects, s->expression);
        vr_effect_expr(effects, s->step);
        vr_effect_statements(effects, s->initial);
        vr_effect_statements(effects, s->body);
        vr_effect_statements(effects, s->alternate);
    }
}

static int vr_invalid(Expr *e, VrEffects *effects)
{
    Symbol *s;

    if (!e)
        return 0;

    if (e->kind == EX_OBJECT) {
        if (effects->symbols[body_symbol(e->symbol)])
            return 1;
        if (!body_private(e->symbol) && !vr_private_far(e->symbol) &&
            !vr_private_binary32(e->symbol) && !vr_immutable(e->symbol) &&
            (effects->unknown || effects->bases[body_symbol(e->symbol)]))
            return 1;
    }

    s = vr_load(e);

    if (s && !vr_immutable(s) && (effects->unknown || effects->bases[body_symbol(s)]))
        return 1;

    return vr_invalid(e->left, effects) || vr_invalid(e->right, effects) ||
           vr_invalid(e->third, effects);
}
