// Core codegen state and assembly buffer helpers

// Core codegen state shared across expression, loop, and function emitters
typedef struct {
    Parser *parser;
    Function *function;
    unsigned label; // last local label number handed out
    unsigned inline_label; // last inline-asm label number handed out
    int arithmetic; // the unit uses the arithmetic scratch words
    int require_float_format;
    int require_int64_format;
    const char *helpers[64]; // runtime helpers the unit imports
    unsigned helper_count;
    char *assembly;
    size_t length;
    size_t capacity;
} Codegen;

static Codegen cg;

// Reset all unit-wide emitter state before emitting a translation unit
static void cg_reset_program(Parser *p)
{
    memset(&cg, 0, sizeof cg);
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
static void known_prepare(Function *f);
static unsigned scalar_writes(Statement *s, Symbol *v);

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
