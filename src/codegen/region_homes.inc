/* Region direct-page homes (Phase A v2). A function that keeps its Y frame
 * because it makes unresolved calls may still move hot frame words into free
 * 32-byte words for the duration of one outermost loop whose body makes no
 * unresolved call (helpers and summarized same-unit callees are allowed).
 * Each promoted word is copied in before the loop and written back at the
 * loop's end label, which every exit through the loop reaches; a return
 * leaves the frame dead.
 *
 * A trial emission measures each frame word's use inside the loop and the
 * workspace words, helpers and callees the loop needs. Words used at least
 * twice per iteration of the outermost loop are mapped to the remaining
 * workspace words; the loop is emitted again and kept only if it re-validates
 * (no address of a frame object, no other use of a mapped word). */
static void region_home_liveness(Function *f, Statement *s, unsigned offset, int *in, int *out);
/* The region is the text between region_enter and region_exit of
 * region_loop: mapping (or, in the measuring trial, counting) is active only
 * there, after the copies in and before the copies out. */
static Statement *region_loop;
static Statement *region_initializers;
static unsigned region_words[16], region_slots[16], region_count;
static int region_in[16], region_out[16];
static size_t region_begin, region_end;
static int region_entered;

/* A bounded post-test loop can dispatch once on a private invariant
 * divisor. Keep the same quotient/remainder cache and loop lowering in
 * both versions, including the original countdown and cursor rules. */
typedef struct {
    DivmodCache *pair;
    Symbol *divisor;
    unsigned operations, remaining;
} LoopDivmod;
