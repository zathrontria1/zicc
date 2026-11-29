/* Index elimination after strength reduction (Phase C, linear-function test
 * replacement). A C index j whose every cursor already tracks base+s*j needs
 * no home of its own when its value is never observed except by "j > 0" or
 * "j != 0" tests. Those become cursor tests: with 0 <= j <= 32767 and s <= 2,
 * s*j mod 65536 is zero only for j == 0, so "cursor != base" is exact without
 * any pointer-validity assumption.
 *
 * j >= 0 is established syntactically. Every write to j must be one of:
 *   - "j = k" for a constant k >= 0, or "j = i" inside a for loop over i that
 *     starts at a constant >= 0, only increments by one, is bounded by
 *     "i < x" or "i <= x" and is written nowhere else (so 0 <= i <= 32767);
 *   - "--j" / "j--" / "j -= 1" as a statement directly in a while/for loop
 *     whose condition's leading conjunct is "j > 0" or "j != 0", at most once
 *     in that loop and outside any nested loop.
 * Any other observation of j is detected while emitting (its home is
 * touched) and the function is emitted again with j kept. */
static int lftr_object(Expr *e, Symbol *v)
{
    return e && e->kind == EX_OBJECT && e->symbol == v;
}

typedef struct {
    Statement *loops[64];
    unsigned depth;
    Statement *decrement_loop[64];
    unsigned decrements;
    unsigned allowed;
    int bad;
} LftrWalk;
