// Per-function optimization driver, frame layout, leaf dispatch, and interrupt scratch

#include "counted_reductions.inc"
#include "bank_calls.inc"

static void body_drop_expr(Expr **at, Symbol *v);

#include "scalar_values.inc"
#include "body_opt.inc"
#include "value_reuse.inc"
#include "known_values.inc"
static int function_uses_wide(Function *f);
#include "inline.inc"

/* A near call whose next instruction, past label-only lines, is RTS. With
 * nothing between them the callee takes no stack arguments and sees the same
 * registers, flags and workspace; its return then reaches our caller. */
