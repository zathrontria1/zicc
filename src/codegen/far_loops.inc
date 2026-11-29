/* Reuse the byte-loop IR with private long-indirect cursors. No assumptions
 * about runtime banks or bank containment: carry and borrow are explicit.
 * The accepted leaf region contains no calls or observable pointer homes. */

#include "indexed_far_loops.inc"

typedef struct {
    RegisterLoop loop;
    Statement *stores[128];
    unsigned ns, coefficient, constant, remaining_value;
    int predicate, return_pointer;
    LoopPredicate result;
} FarLeafPlan;

static int far_leaf_plan(Function *f, FarLeafPlan *plan)
{
    Statement *statements[128], *initial[128], *stores[128], *region;
    Symbol *symbols[128];

    unsigned values[128], count = 0, n = 0, ni = 0, position = 128, ns = 0, i, j;
    unsigned coefficient = 0, constant = 0;
    uint32_t value;
    RegisterLoop loop;
    LoopPredicate result;
    Expr *tail = NULL;
    int predicate = 0, return_pointer = -1;

    memset(plan, 0, sizeof *plan);
    memset(&result, 0, sizeof result);

    if (cg.parser->no_register_loops || !strcmp(f->symbol->name, "main") ||
        f->symbol->param_count < 0 || reg_width(f->symbol->type) != 2 ||
        f->symbol->type.base == TY_FLOAT || cg.cursor_count || divmod_state.count)
        return 0;
    if (!loop_flatten(f->body, statements, &count))
        return 0;

    for (i = 0; i < count; ++i) {
        if (statements[i]->kind == ST_WHILE || statements[i]->kind == ST_FOR) {
            position = i;
            break;
        }
    }

    if (position == 128 || !loop_initializers(statements, position, symbols, values, &n))
        return 0;

    region = statements[position];

    if (!loop_flatten(region->initial, initial, &ni) ||
        !loop_initializers(initial, ni, symbols, values, &n) || !loop_plan(&loop, region) ||
        loop.indexed || !loop_has_far(&loop))
        return 0;

    for (i = position + 1; i < count; ++i) {
        Statement *s = statements[i];
        Expr *e = s->expression;

        if (s->kind == ST_RETURN) {
            if (i + 1 != count)
                return 0;

            tail = e;
            break;
        }
        if (s->kind != ST_EXPR || e->kind != EX_ASSIGN || e->op || e->left->kind != EX_DEREF ||
            width(e->left->type) != 1 || e->left->left->kind != EX_OBJECT ||
            !integer_constant(e->right, &value))
            return 0;

        for (j = 0; j < loop.pointer_count; ++j) {
            if (loop.pointers[j] == e->left->left->symbol)
                break;
        }

        if (j == loop.pointer_count) {
            return 0;
        }

        stores[ns++] = s;
    }

    if (!tail && f->symbol->type.base != TY_VOID)
        return 0;

    if (tail && tail->kind == EX_OBJECT)
        for (i = 0; i < loop.pointer_count; ++i) {
            if (tail->symbol == loop.pointers[i])
                return_pointer = (int)i;
        }

    if (tail && return_pointer < 0) {
        if (loop_predicate(&loop, tail, 0, &result))
            predicate = 1;
        else if (!loop_affine_result(&loop, tail, symbols, values, n, &coefficient, &constant))
            return 0;
    }
    if (predicate && ns)
        return 0;

    for (i = 0; i < loop.pointer_count; ++i) {
        if (loop_parameter(f, loop.pointers[i]) < 0)
            return 0;
    }

    if (loop.remaining && loop_parameter(f, loop.remaining) < 0) {
        for (i = 0; i < n; ++i) {
            if (symbols[i] == loop.remaining)
                break;
        }

        if (i == n)
            return 0;
    }

    plan->loop = loop;
    plan->ns = ns;
    plan->coefficient = coefficient;
    plan->constant = constant;
    plan->predicate = predicate;
    plan->return_pointer = return_pointer;
    plan->result = result;

    for (i = 0; i < ns; ++i) {
        plan->stores[i] = stores[i];
    }

    if (loop.remaining && loop_parameter(f, loop.remaining) < 0) {
        for (i = 0; i < n; ++i) {
            if (symbols[i] == loop.remaining)
                break;
        }

        plan->remaining_value = values[i];
    }

    return 1;
}
