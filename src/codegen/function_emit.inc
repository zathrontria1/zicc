// Per-function optimization driver, frame layout, leaf dispatch, and interrupt scratch

#include "counted_reductions.inc"
#include "bank_calls.inc"

/* Backward may-liveness of a scalar value. A full plain write kills it;
 * reads and address formation generate it. Expression sequencing beyond such
 * writes remains conservative. Escapes after a definite write need a home,
 * but do not require the old incoming contents in that home. */
static int scalar_live_expr(Expr *e, Symbol *v, int after)
{
    if (!e)
        return after;
    if (e->kind == EX_ASSIGN && !e->op && e->left->kind == EX_OBJECT && e->left->symbol == v)
        return loop_mentions(e->right, v);

    return after || loop_mentions(e, v);
}

static unsigned scalar_live_budget;
static Statement *scalar_live_target;
static int scalar_live_captured, scalar_live_after;
static int body_private(Symbol *v);
static int body_address_pure(Expr *e);
static int body_has_deref(Expr *e);
static void body_drop_expr(Expr **at, Symbol *v);

static int scalar_live_statements(Statement *s, Symbol *v, int after, int breaking, int continuing,
                                  int rewrite)
{
    int next, head, body, step, again;

    if (!s)
        return after;
    if (!scalar_live_budget)
        return 1;

    --scalar_live_budget;
    next = scalar_live_statements(s->next, v, after, breaking, continuing, rewrite);

    if (s == scalar_live_target) {
        scalar_live_captured = 1;
        scalar_live_after |= next;
    }

    switch (s->kind) {
    case ST_SWITCH:
    case ST_CASE:
        return 1; /* Multiple entry labels: keep the input */
    case ST_EMPTY:
        return next;
    case ST_EXPR:
        if (rewrite && !next) {
            body_drop_expr(&s->expression, v);

            if (!s->expression)
                s->kind = ST_EMPTY;
        }

        return scalar_live_expr(s->expression, v, next);
    case ST_RETURN:
        return scalar_live_expr(s->expression, v, 0);
    case ST_BREAK:
        return breaking;
    case ST_CONTINUE:
        return continuing;
    case ST_BLOCK:
        return scalar_live_statements(s->body, v, next, breaking, continuing, rewrite);
    case ST_IF:
        body = scalar_live_statements(s->body, v, next, breaking, continuing, rewrite);
        step = scalar_live_statements(s->alternate, v, next, breaking, continuing, rewrite);
        return scalar_live_expr(s->expression, v, body || step);
    case ST_WHILE:
    case ST_FOR:
    case ST_DO:
        head = 0;

        do {
            again = head;

            if (s->kind == ST_DO) {
                step = scalar_live_expr(s->expression, v, next || head);
                body = scalar_live_statements(s->body, v, step, next, step, 0);
                head = body;
            } else {
                step = scalar_live_expr(s->step, v, head);
                body = scalar_live_statements(s->body, v, step, next, step, 0);
                head = scalar_live_expr(s->expression, v, next || body);
            }
        } while (head != again);

        if (rewrite && scalar_live_budget) {
            if (s->kind == ST_DO)
                step = scalar_live_expr(s->expression, v, next || head);
            else {
                if (!head)
                    body_drop_expr(&s->step, v);

                step = scalar_live_expr(s->step, v, head);
            }

            scalar_live_statements(s->body, v, step, next, step, 1);
        }

        return scalar_live_statements(s->initial, v, head, breaking, continuing, rewrite);
    }

    return 1;
}

/* Capture a private scalar's loop continuation during backward may-liveness,
 * including enclosing loop backedges and break/continue paths. */
static int dot_reserved_symbol(const Symbol *v);

static void region_home_liveness(Function *f, Statement *s, unsigned offset, int *in, int *out)
{
    unsigned i;
    Symbol *v = NULL;
    Statement single = *s;

    *in = *out = 1;
    if (cg.parser->no_private_regions || cg.parser->no_body_optimizations)
        return;

    for (i = 0; i < cg.parser->symbol_count; ++i) {
        Symbol *candidate = &cg.parser->symbols[i];

        if (candidate->owner == f->id && loop_private(candidate) &&
            !object_volatile(candidate->type) && !structure_object(candidate->type) &&
            !candidate->type.array && width(candidate->type) <= 4 &&
            (candidate->offset == offset ||
             (reg_width(candidate->type) == 4 && candidate->offset + 2 == offset))) {
            v = candidate;
            break;
        }
    }

    if (!v || dot_reserved_symbol(v))
        return;

    scalar_live_target = s;
    scalar_live_after = scalar_live_captured = 0;
    scalar_live_budget = 100000;
    scalar_live_statements(f->body, v, 0, 1, 1, 0);
    scalar_live_target = NULL;

    if (!scalar_live_captured || !scalar_live_budget)
        return;

    *out = scalar_live_after;
    single.next = NULL;
    scalar_live_budget = 100000;
    *in = scalar_live_statements(&single, v, *out, 1, 1, 0);
}

#include "scalar_values.inc"
#include "body_opt.inc"
#include "value_reuse.inc"
#include "known_values.inc"
static int function_uses_wide(Function *f);
#include "inline.inc"
#include "dot_products.inc"

/* A near call whose next instruction, past label-only lines, is RTS. With
 * nothing between them the callee takes no stack arguments and sees the same
 * registers, flags and workspace; its return then reaches our caller. */
