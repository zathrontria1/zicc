/* Register-resident strength cursors (Phase B). An innermost loop may keep one
 * strength cursor in X for its whole body: element accesses at the region's
 * single displacement need no cursor load, and cursor updates become INX/DEX.
 * X holds cursor+delta. The home is loaded once at region entry and written
 * back at the loop's end label, which every exit through the loop reaches;
 * a return leaves the compiler-private cursor dead.
 *
 * Emission is speculative. The loop is emitted with the binding, then the
 * region's text is scanned: any write to X other than the binding's own
 * recorded instructions, any call, an index-width change, or any remaining
 * access to the cursor's home rejects it, and the loop is emitted again
 * exactly as before. */

static int bound_contains_loop(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_WHILE || s->kind == ST_FOR || s->kind == ST_DO)
            return 1;
        if (bound_contains_loop(s->body) || bound_contains_loop(s->alternate) ||
            bound_contains_loop(s->initial))
            return 1;
    }

    return 0;
}

/* Collect the distinct displacements of the region's cursor accesses, most
 * frequent first; each is a candidate for the value X holds. */
typedef struct {
    unsigned delta[4];
    int uses[4];
    unsigned count;
} BoundDeltas;
