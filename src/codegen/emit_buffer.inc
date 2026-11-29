// Core codegen state, subsystem-owned state structs, speculative checkpoints,
// and assembly buffer/frame operand helpers

#define DP_SCRATCH_BASE 0x02

// Each call keeps its C locals in a stack frame; calls can overwrite arithmetic scratch space
typedef struct {
    Symbol *base;
    Symbol *index;
    unsigned scale;
    unsigned offset;
    int wram;
} InductionCursor;

typedef struct {
    Expr *address;
    unsigned offset;
    unsigned stride;
} AffineAccess;

typedef struct {
    Symbol *index;
    Expr *bound;
    int update_index;
    int recover_index;
    int wide;
    int countdown;
    int descending;
    int inclusive;
    int wrap_at_limit;
    int starts_zero;
    int bound_loaded;
    int entry_test;
} DpCounter;

typedef struct {
    unsigned factor;
    unsigned span;
    unsigned width;
    unsigned stride;
    unsigned bytes;
    unsigned cost;
    unsigned rolled;
    int known;
    int full;
    int hoist;
    DpCounter counter;
} UnrollPlan;

typedef struct {
    Statement *statement;
    Symbol *index;
    int delta;
    AffineAccess accesses[8];
    unsigned count;
    Symbol *dependencies[32];
    unsigned dependency_count;
    UnrollPlan unroll;
    int unroll_selected;
    int dead_index;
} AffineLoop;

typedef struct {
    Expr *expression;
    unsigned operations;
    unsigned offset;
    int reused;
    int survives_indirect;
} DivmodCache;

typedef struct {
    Symbol *source;
    Symbol *destination;
    Symbol *font;
    Symbol *buffer;
    unsigned source_uses;
    unsigned destination_uses;
    unsigned max_offset;
    int failed;
} FixedWordRows;

enum { MAX_DOT_TERMS = 8, MAX_DOT_PRODUCTS = 16, MAX_DOT_PACKS = 24 };

typedef struct {
    Expr *value_expr;
    Symbol *coeff_sym;
    Symbol *pack_sym;
    int negate;
} DotTerm;

typedef struct {
    Statement *loop;
    Expr *expr;
    Symbol *bias_sym;
    DotTerm terms[MAX_DOT_TERMS];
    unsigned term_count;
    int uses_x;
} DotProduct;

typedef struct {
    Statement *loop;
    Symbol *coeff_sym;
    Symbol *pack_sym;
    int negate;
    int swapped;
} DotPack;

enum { MAX_RETAINED_CURSORS = 4 };

typedef struct {
    Symbol *base;
    unsigned offset;
    unsigned scale;
    unsigned dp_word;
} RetainedCursor;

// State owned by divmod.inc (quotient/remainder reuse cache)
typedef struct {
    DivmodCache entries[16]; // active divmod pairs in the current function
    unsigned count; // number of entries in entries[]
    unsigned available; // bitmask of pairs valid at the current point
    Symbol *version; // cached symbol for 16-bit hardware divider
    int wide_version; // cached flag for 32-bit divider
} DivmodState;

// State owned by dot_products.inc (signed-byte dot-product strength reduction)
typedef struct {
    DotProduct dots[MAX_DOT_PRODUCTS]; // recognized dot products in the function
    unsigned count; // number of active dot products
    DotPack packs[MAX_DOT_PACKS]; // pre-packed coefficient tables
    unsigned pack_count; // number of active coefficient packs
} DotProductState;

// State owned by lftr.inc (speculative C index elimination)
typedef struct {
    Symbol *indices[8]; // candidate index variables to eliminate
    unsigned count; // number of candidates in indices[]
    int active; // 1 during a speculative LFTR emission trial
    int failed; // set to 1 if any eliminated home is touched
} LftrState;

// State owned by bound_cursors.inc (X-held register cursor trial)
typedef struct {
    InductionCursor *cursor; // active cursor bound to X, or NULL
    InductionCursor *pending; // cursor waiting to enter at the loop head
    unsigned delta; // constant displacement held in X (cursor + delta)
    unsigned mark_count; // number of own X-writing offsets recorded
    int failed; // 1 if the trial violated cursor invariants
    int own; // 1 while bound_cursors itself is emitting X ops
    int entered; // 1 once the trial loop entered the binding
    size_t start; // assembly byte offset where binding began
    size_t end; // assembly byte offset where binding ended
    size_t marks[128]; // assembly offsets of our own allowed X writes
} BoundCursorState;

// State owned by dp_homes.inc and region_homes.inc (direct-page home promotion)
typedef struct {
    int homes; // 1 while promoted DP homes are active
    int frameless; // 1 if the whole frame moved to DP
    int trial; // 1 during a weight-counting trial emission
    int failed; // 1 if an unsupported access rejected promotion
    int byte_operand; // 1 when a byte-offset operand may use DP
    unsigned words; // number of frame words tracked in map[]
    unsigned incoming_base; // incoming stack-arg base when zero_stack is set
    int zero_stack; // 1 when incoming args sit directly past saved Y
    unsigned char map[384]; // 1 + workspace word index for each frame word
    unsigned weight[384]; // weighted access count per frame word during trial
} DpHomeState;

// Core codegen state shared across expression, loop, and function emitters
typedef struct {
    Parser *parser;
    Function *function;
    unsigned label;
    unsigned inline_label;
    int arithmetic;
    int require_float_format;
    int require_int64_format;
    Symbol *retained_index;
    Symbol *retained_second;
    Symbol *retained_ptr;
    unsigned retained_scale;
    unsigned retained_limit;
    unsigned retained_second_scale;
    unsigned retained_bias;
    unsigned retained_unroll;
    int retained_y;
    int retained_scratch;
    int retained_failed;
    Symbol *scaled_ring_head;
    Symbol *scaled_ring_tail;
    unsigned scaled_ring_x_guards;
    unsigned scaled_ring_x_tests;
    RetainedCursor retained_cursors[MAX_RETAINED_CURSORS];
    unsigned retained_cursor_count;
    unsigned retained_cursor_mask;
    Symbol *numeric_index;
    Symbol *numeric_recurrence;
    unsigned numeric_limit;
    unsigned numeric_scale;
    unsigned numeric_offset;
    const char *helpers[64];
    unsigned helper_count;
    unsigned loop_start[64];
    unsigned loop_end[64];
    unsigned loop_count;
    unsigned switch_depth;
    unsigned jump_base;
    InductionCursor cursors[32];
    unsigned cursor_count;
    AffineLoop affine[32];
    AffineLoop *affine_active;
    unsigned affine_count;
    Symbol *dead_indices[32];
    unsigned dead_index_count;
    Symbol *omitted_parameters[2];
    unsigned omitted_parameter_count;
    unsigned register_homes;
    unsigned register_spills;
    int stack_leaf;
    unsigned stack_bias;
    int loop_y_borrowed;
    Symbol *scaled_ring_indices[4];
    FixedWordRows *fixed_rows;
    Symbol *scalar_first;
    int scalar_leaf;
    int scalar_spill;
    Symbol *scan_cursor;
    int scan_failed;
    unsigned short frame_map[384];
    unsigned frame_saved;
    char *assembly;
    size_t length;
    size_t capacity;
} Codegen;

static Codegen cg;
static DivmodState divmod_state;
static DotProductState dot_state;
static LftrState lftr_state;
static BoundCursorState bound_state;
static DpHomeState dp_state;

// Snapshot of mutable codegen and subsystem states for speculative trial emission
typedef struct {
    Codegen cg; // core emitter state
    DivmodState divmod; // active divmod cache state
    LftrState lftr; // active index-elimination state
    BoundCursorState bound; // active register-cursor trial state
    DpHomeState dp; // active direct-page home state
} CodegenCheckpoint;

// Reset all unit-wide emitter and subsystem states before emitting a translation unit
static void cg_reset_program(Parser *p)
{
    memset(&cg, 0, sizeof cg);
    memset(&divmod_state, 0, sizeof divmod_state);
    memset(&dot_state, 0, sizeof dot_state);
    memset(&lftr_state, 0, sizeof lftr_state);
    memset(&bound_state, 0, sizeof bound_state);
    memset(&dp_state, 0, sizeof dp_state);
    cg.parser = p;
}

static int integer_constant(Expr *e, uint32_t *value);

/* The caller's automatic objects stay live while a callee runs. Once
 * their addresses can be observed, even a zero-argument call may read them
 * through a previously published pointer. Use a function-wide guard until
 * stack-pointer provenance is available at each individual call. */
static int automatic_designator(Expr *e)
{
    while (e && e->kind == EX_MEMBER && e->op != TOK_ARROW) {
        e = e->left;
    }

    return e && e->kind == EX_OBJECT && e->symbol->owner;
}

static int frame_address_expression(Expr *e)
{
    unsigned i;

    if (!e)
        return 0;

    /* A direct scalar field access does not publish the enclosing address */
    if (e->kind == EX_MEMBER && !e->type.array && !structure_object(e->type) &&
        automatic_designator(e))
        return 0;
    if (e->kind == EX_VA_START || e->kind == EX_RESULT_ADDR ||
        (e->kind == EX_ADDRESS && automatic_designator(e->left)) ||
        (e->kind == EX_OBJECT && e->symbol->owner &&
         (e->symbol->type.array || structure_object(e->symbol->type))))
        return 1;
    if (frame_address_expression(e->left) || frame_address_expression(e->right) ||
        frame_address_expression(e->third))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (frame_address_expression(e->args[i]))
            return 1;
    }

    return 0;
}

static int frame_address_visible(Statement *s)
{
    for (; s; s = s->next) {
        if (frame_address_expression(s->expression) || frame_address_expression(s->step) ||
            frame_address_visible(s->initial) || frame_address_visible(s->body) ||
            frame_address_visible(s->alternate))
            return 1;
    }

    return 0;
}

static int loop_escapes(Statement *s, Symbol *symbol);
static int known_integer(Type t);
static int vr_immutable(Symbol *s);
static int body_private(Symbol *v);
static int body_equal(Expr *a, Expr *b);
static int body_address_pure(Expr *e);
static int body_has_deref(Expr *e);
static void known_prepare(Function *f);
static unsigned scalar_writes(Statement *s, Symbol *v);
static int dot_reserved_symbol(const Symbol *v);
static void region_home_liveness(Function *f, Statement *s, unsigned offset, int *in, int *out);

static void require_frame_home(Symbol *s)
{
    unsigned i;

    if (s == cg.scan_cursor)
        cg.scan_failed = 1;
    if (s == cg.retained_index && (cg.retained_y == 1 || cg.retained_y == 2 || cg.retained_y == 4 ||
                                   (cg.retained_y == 5 && cg.retained_ptr)))
        cg.retained_failed = 1;

    for (i = 0; i < cg.dead_index_count; ++i) {
        if (cg.dead_indices[i] == s)
            error_at(here(cg.parser), "internal read/write of eliminated induction home '%s'",
                     s->name);
    }

    for (i = 0; i < cg.omitted_parameter_count; ++i) {
        if (cg.omitted_parameters[i] == s)
            error_at(here(cg.parser), "internal read/write of eliminated parameter home '%s'",
                     s->name);
    }
}

static void code(const char *format, ...)
{
    va_list args, copy;
    int n;
    char *buffer;

    va_start(args, format);
    va_copy(copy, args);
    n = vsnprintf(NULL, 0, format, args);
    va_end(args);

    if (n < 0) {
        va_end(copy);
        fputs("assembly formatting failed\n", stderr);
        exit(EXIT_FAILURE);
    }

    if (cg.length + (size_t)n + 1 > cg.capacity) {
        size_t capacity = cg.capacity ? cg.capacity : 4096;

        while (capacity < cg.length + (size_t)n + 1) {
            capacity *= 2;
        }

        buffer = realloc(cg.assembly, capacity);

        if (!buffer) {
            va_end(copy);
            fputs("out of memory emitting assembly\n", stderr);
            exit(EXIT_FAILURE);
        }

        cg.assembly = buffer;
        cg.capacity = capacity;
    }

    vsnprintf(cg.assembly + cg.length, cg.capacity - cg.length, format, copy);
    va_end(copy);
    cg.length += (size_t)n;
}

/* Operand text for the general path's frame byte at offset. Every Y-relative
 * frame access is formatted here so individual slots can later be relocated
 * without touching emitters. Rotating buffers allow several per call. */
static unsigned frame_offset(unsigned offset)
{
    unsigned word = (offset - 1) / 2;

    if (offset > cg.function->slots)
        return offset - cg.frame_saved;
    if (offset && word < 384 && cg.frame_map[word])
        return cg.frame_map[word] + ((offset - 1) & 1);

    return offset;
}

static const char *frame_operand(unsigned offset)
{
    static char buffers[8][24];

    static unsigned next;
    char *text = buffers[next++ & 7];

    unsigned word;

    if (cg.retained_index &&
        (cg.retained_y == 1 || cg.retained_y == 2 || cg.retained_y == 4 ||
         (cg.retained_y == 5 && cg.retained_ptr)) &&
        offset >= cg.retained_index->offset && offset < cg.retained_index->offset + 2)
        cg.retained_failed = 1;

    if (dp_state.homes && dp_state.zero_stack && offset >= dp_state.incoming_base) {
        if (cg.loop_y_borrowed)
            dp_state.failed = 1;

        snprintf(text, sizeof buffers[0], "a:$%04X,y",
                 offset - dp_state.incoming_base + 5 + cg.parser->long_return);
        return text;
    }

    if (bound_state.cursor && !bound_state.own && offset == bound_state.cursor->offset)
        bound_state.failed = 1;

    if (lftr_state.active) {
        unsigned k;

        for (k = 0; k < lftr_state.count; ++k) {
            if (offset >= lftr_state.indices[k]->offset &&
                offset <= lftr_state.indices[k]->offset + 1)
                lftr_state.failed = 1;
        }
    }

    word = offset ? (offset - 1) / 2 : 0;

    if ((dp_state.trial) && offset && word < 384) {
        unsigned depth = cg.loop_count < 4 ? cg.loop_count : 4;
        dp_state.weight[word] += 1u << (3 * depth);
    }

    if (dp_state.homes) {
        /* A promoted word is spelled as a placeholder until the function is
         * validated, so the workspace scan can tell homes from other uses. */
        if (offset && word < dp_state.words && dp_state.map[word] &&
            (!((offset - 1) & 1) || dp_state.byte_operand)) {
            snprintf(text, sizeof buffers[0], "z:__dp_home_%02u%s", dp_state.map[word] - 1u,
                     (offset - 1) & 1 ? "+1" : "");
            return text;
        }
        if (dp_state.frameless || (offset && word < dp_state.words && dp_state.map[word]))
            dp_state.failed = 1;
    }

    if (cg.loop_y_borrowed)
        dp_state.failed = 1;

    offset = frame_offset(offset);
    snprintf(text, sizeof buffers[0], "a:$%04X,y", offset);
    return text;
}
