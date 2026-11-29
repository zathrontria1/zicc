// Loop lowering dispatcher, scaled-ring loops, shift scans, and fixed update folds

/* Emit one loop statement. Returns 0 when control cannot fall through */
/* A promoted region spans everything the loop statement emits: its
 * initializers and entry test as well, so every path to the end label,
 * including a zero-trip entry test, has copied the homes in. */
static int body_private(Symbol *v);
static int body_address_pure(Expr *e);
static int body_has_deref(Expr *e);

#include "index_retention.inc"

typedef struct {
    Symbol *index, *array;
    unsigned mask, updates, accesses;
} ScaledRing;

typedef struct {
    ScaledRing rings[4];
    unsigned count, edits, casts;
    Expr cast[16];

    struct {
        Expr *node, original, replacement;
    } edit[48];
} RingLoop;

static int reduction_statements(Statement *s, Statement **out, unsigned *count, unsigned limit);
static int reduction_object(Expr *e, Symbol *s);
static int reduction_zero(Expr *e);

typedef struct {
    Expr *word, *count;
    Symbol *home;
    unsigned mask, shift, offset;
    int op, direction, while_zero, byte;
} WordShiftScan;

static int empty_loop_body(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_EMPTY)
            continue;
        if (s->kind == ST_CONTINUE && !s->next)
            return 1;

        if (s->kind == ST_IF) {
            Expr *test = s->expression;

            if (test->kind != EX_BINARY || !comparison(test->op) || test->left->kind != EX_OBJECT ||
                !known_integer(test->left->type) || test->right->kind != EX_INT ||
                !known_integer(test->right->type) || volatile_expression(test) ||
                !empty_loop_body(s->body) || !empty_loop_body(s->alternate))
                return 0;

            continue;
        }

        if (s->kind != ST_BLOCK || !empty_loop_body(s->body))
            return 0;
    }

    return 1;
}


#include "bound_cursors.inc"
#include "region_homes.inc"
