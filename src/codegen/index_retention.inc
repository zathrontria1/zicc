/* Loop-local retained displacements. Selection is typed and speculative: the
 * emitted body must respect the reserved registers, including scratch saves.
 * Y can hold the C counter only when no frame-base access remains in the body.
 * Otherwise a second trial retains just the dominant byte displacement in X. */
typedef struct {
    unsigned stride[16], uses[16], count;
    Symbol *other[16];
    unsigned other_scale[16], other_uses[16], others;
} RetainedPlan;

typedef struct {
    Symbol *base[16];
    unsigned offset[16], scale[16], uses[16], unconditional[16], count;
} RetainedCursorPlan;

static int body_asm_statements(Statement *s);
