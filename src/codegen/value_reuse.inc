/* Typed dominated value reuse. Bind at the original evaluation, never hoist a
 * mutable load across a loop or speculate a read onto a new path. */
typedef struct {
    unsigned char symbols[1024], bases[1024];
    int unknown;
} VrEffects;

typedef struct {
    Expr *pattern, *first, *sites[32];
    signed char site_negate[32];
    unsigned site_count;
    Symbol *temp;
    unsigned stamp, uses;
    int negate, comparison, scale_mode;
} VrGroup;

typedef struct {
    VrGroup *group[64];
    signed char known[64];
    unsigned count;
} VrEnv;

typedef struct {
    VrGroup groups[256];
    unsigned count, temps, stamp, folds, licm, subscripts_bound, retain_stride;
    int comparisons, subscripts;
    Symbol *index, *retain_index;
} VrContext;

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

static int body_entry_loop(Statement *s, BodyFacts *facts)
{
    VrEffects effects = {0};
    Statement loop = *s;

    loop.next = NULL;
    vr_effect_statements(&effects, &loop);

    if (!effects.unknown)
        body_flow_until(s, s->next, facts, NULL);

    return !effects.unknown;
}

static int body_loop_preserves_global(Statement *s, Symbol *v)
{
    VrEffects effects = {0};

    unsigned i = body_symbol(v);
    vr_effect_statements(&effects, s);
    return !effects.unknown && !effects.symbols[i] && !effects.bases[i];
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

static int body_invariant_stores(Statement *s, Symbol *index, VrEffects *effects)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK || s->kind == ST_IF) {
            if (s->kind == ST_IF &&
                (!literal_integer_tree(s->expression) || vr_invalid(s->expression, effects)))
                return 0;
            if (!body_invariant_stores(s->body, index, effects) ||
                !body_invariant_stores(s->alternate, index, effects))
                return 0;
        } else {
            Statement item = *s;

            item.next = NULL;

            if (!body_direct_integer_stores(&item, index, 0) ||
                (item.kind == ST_EXPR && vr_invalid(item.expression->right, effects)))
                return 0;
        }
    }

    return 1;
}

/* A bounded loop can retain one set of invariant stores or just its final index */
static Statement *body_fold_counted_stores(Statement *s, BodyFacts *facts)
{
    Expr *step = s->step, *test = s->expression, *bound = NULL;
    Statement *actions = s->body;

    if (cg.parser->no_loop_unroll || cg.function->jump_label_count || body_effect(test))
        return NULL;

    if (s->kind == ST_WHILE) {
        actions = body_single(actions);

        if (!actions || actions->kind != ST_EXPR)
            return NULL;

        step = actions->expression;
        actions = actions->next;
    } else if (s->kind != ST_FOR)
        return NULL;

    if (!step || !step->left || step->left->kind != EX_OBJECT)
        return NULL;

    Symbol *index = step->left->symbol;
    Type t = index->type;

    if (!word_integer(t) || t.is_bool || !body_private(index) || !body_unit_step(step, index))
        return NULL;

    Expr *value = facts->value[body_symbol(index)];
    uint32_t bits;

    if (!value || !integer_constant(value, &bits))
        return NULL;

    int32_t start = body_index_constant(bits, t), first = start,
            maximum = t.is_unsigned ? 65535 : 32767, limit = maximum + 1;

    if (s->kind == ST_FOR && !start && test && test->kind == EX_BINARY && test->op == '<' &&
        test->left->kind == EX_OBJECT && test->left->symbol == index &&
        test->right->kind == EX_OBJECT &&
        same_type(unqualified_value(test->right->type), unqualified_value(t)))
        bound = test->right;
    else if (!body_index_interval(test, index, &first, &limit) || first != start ||
             limit <= first || limit > maximum)
        return NULL;

    if (s->kind == ST_WHILE) {
        if (!body_effect_free_counted(actions, s, index, 1))
            return NULL;

        actions = NULL;
    } else {
        VrEffects effects = {0};

        vr_effect_statements(&effects, actions);
        effects.symbols[body_symbol(index)] = 1;

        if (effects.unknown || vr_invalid(bound, &effects) ||
            !body_invariant_stores(actions, index, &effects))
            return NULL;

        s->body = NULL;
    }

    Expr *store = new_expr(EX_ASSIGN, s->location, t);

    store->left = body_object(index, s->location);
    store->right = bound ? body_clone(bound) : body_literal(t, (uint32_t)limit, s->location);
    Statement *last = body_statement(ST_EXPR, s->location), **tail = &actions;

    last->expression = store;

    while (*tail) {
        tail = &(*tail)->next;
    }

    *tail = last;
    if (bound) {
        Statement *guard = body_statement(ST_IF, s->location);

        guard->expression = body_clone(test);
        free_expression(guard->expression->left);
        guard->expression->left = body_literal(t, 0, test->location);
        guard->body = actions;
        actions = guard;
    }

    return body_install_loop_actions(s, actions);
}
