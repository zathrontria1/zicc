// Read C source, check its types, and write 65816 assembly
// POSIX 2008 with X/Open, so glibc declares realpath under -std=c17
#if !defined(_WIN32) && !defined(_XOPEN_SOURCE)
#define _XOPEN_SOURCE 700
#endif
#include <ctype.h>
#include <errno.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#ifdef _WIN32
#include <direct.h>
#define ZICC_CHDIR _chdir

// Declared here instead of including windows.h, whose near and far macros clash with this code
__declspec(dllimport) void *__stdcall VirtualAlloc(void *address, size_t size, unsigned long type,
                                                  unsigned long protect);
__declspec(dllimport) int __stdcall VirtualFree(void *address, size_t size, unsigned long type);
#else
#include <sys/mman.h>
#include <unistd.h>
#define ZICC_CHDIR chdir
#endif
#include "headers/preprocess.h"

static int binary64_enabled;
static int large_rom_objects;
static unsigned sram_first_bank, sram_window_size, sram_capacity;
#include "headers/relax.h"
#include "headers/ast.h"
#include "headers/symbol_names.h"

static Type type(BaseType base, unsigned pointers)
{
    Type t = {0};

    t.base = base;
    t.pointers = pointers;
    t.is_unsigned = base == TY_CHAR;
    return t;
}

static void *allocate(size_t size);
static void *reallocate(void *memory, size_t size);
static void enter_nested_parse(Parser *p);

/* Derived types keep their immediate element when arrays occur inside the
 * declarator. Plain scalar pointers retain the compact depth representation. */
static Type *type_copy(Type t)
{
    Type *copy = allocate(sizeof *copy);

    *copy = t;
    return copy;
}

static Type array_element(Type t)
{
    if (t.element)
        t = *t.element;
    else
        t.array = 0;

    return t;
}

static unsigned pointer_bit(unsigned depth)
{
    return depth < 32 ? 1u << depth : 0;
}

static int far_pointer(Type t)
{
    return t.pointers && (t.far_pointers & pointer_bit(t.pointers)) != 0;
}

static Type far_type(Type t)
{
    t.far_pointers |= pointer_bit(t.pointers);
    return t;
}

static int function_type(Type t)
{
    return t.base == TY_FUNCTION && !t.pointers && !t.array;
}

static int function_pointer(Type t)
{
    return t.base == TY_FUNCTION && t.pointers == 1 && !t.element && !t.array;
}

static Type function_signature(Type result, int count, int variadic, const Type *parameters)
{
    Type t = type(TY_FUNCTION, 0);

    unsigned n = count < 0 ? 0 : (unsigned)count;
    t.signature = allocate(sizeof *t.signature + n * sizeof *parameters);
    t.signature->result = result;
    t.signature->count = count;
    t.signature->variadic = variadic;

    if (n)
        memcpy(t.signature->parameters, parameters, n * sizeof *parameters);

    return t;
}

static Type pointer_to(Type t)
{
    int banked = t.banked || function_type(t);

    if (t.array || t.element) {
        Type result = t;

        result.element = type_copy(t);
        result.array = 0;
        result.pointers = 1;
        result.pointer_constants = 0;
        result.pointer_volatiles = 0;
        result.far_pointers = banked ? 2 : 0;
        result.banked = 0;
        return result;
    }

    ++t.pointers;
    t.banked = 0;

    if (banked)
        t = far_type(t);

    return t;
}

static Type value_type(Type t)
{
    if (t.array) {
        Type element = array_element(t);

        element.banked = t.banked;
        t = pointer_to(element);
    } else if (function_type(t))
        t = pointer_to(t);

    return t;
}

/* Bit n qualifies the pointer at depth n; bit zero is represented by constant.
 * Member qualification can therefore make a pointer field read-only without
 * accidentally qualifying the object to which that field points. */
static int object_constant(Type t)
{
    return t.pointers ? (t.pointer_constants & pointer_bit(t.pointers)) != 0 : t.constant;
}

static Type const_object(Type t)
{
    if (t.array) {
        Type element = const_object(array_element(t));

        t.element = type_copy(element);
        t.constant |= element.constant;
    } else if (t.pointers)
        t.pointer_constants |= pointer_bit(t.pointers);
    else
        t.constant = 1;

    return t;
}

static int object_volatile(Type t)
{
    return t.pointers ? (t.pointer_volatiles & pointer_bit(t.pointers)) != 0 : t.is_volatile;
}

static Type volatile_object(Type t)
{
    if (t.array) {
        Type element = volatile_object(array_element(t));

        t.element = type_copy(element);
        t.is_volatile |= element.is_volatile;
    } else if (t.pointers)
        t.pointer_volatiles |= pointer_bit(t.pointers);
    else
        t.is_volatile = 1;

    return t;
}

static Type unqualified_value(Type t)
{
    t = value_type(t);

    if (t.pointers) {
        t.pointer_constants &= ~pointer_bit(t.pointers);
        t.pointer_volatiles &= ~pointer_bit(t.pointers);
    } else {
        t.constant = 0;
        t.is_volatile = 0;
    }

    return t;
}

static Type pointed_type(Type t)
{
    int banked = far_pointer(t);

    if (t.element) {
        t = *t.element;
        t.banked = banked;
        return t;
    }

    t.pointer_constants &= ~pointer_bit(t.pointers);
    t.pointer_volatiles &= ~pointer_bit(t.pointers);
    t.far_pointers &= ~pointer_bit(t.pointers);
    --t.pointers;
    t.banked = banked;
    return t;
}

static unsigned object_extent_limit(void)
{
    if (large_rom_objects)
        return MAX_ROM_OBJECT;

    return sram_capacity > MAX_WRAM_OBJECT ? sram_capacity : MAX_WRAM_OBJECT;
}

static unsigned width(Type t)
{
    unsigned count = t.array ? t.array : 1, bytes;
    unsigned limit = object_extent_limit();

    if (t.array == ~0u)
        return 0;

    if (t.array && t.element)
        bytes = width(*t.element);
    else {
        t.array = 0;

        if (t.pointers)
            bytes = far_pointer(t) ? 4 : 2;
        else if (t.base == TY_STRUCT)
            bytes = t.structure && t.structure->complete ? t.structure->size : 0;
        else
            bytes = t.base == TY_CHAR                                ? 1
                    : t.base == TY_INT                               ? 2
                    : (t.base == TY_LONG || t.base == TY_FLOAT)      ? 4
                    : (t.base == TY_LONGLONG || t.base == TY_DOUBLE) ? 8
                                                                     : 0;
    }

    return bytes && count > limit / bytes ? limit + 1u : count * bytes;
}

static unsigned object_size_limit(const Symbol *s)
{
    if (s->wram == WRAM_XBANK)
        return MAX_WRAM_OBJECT;
    if (large_rom_objects && s->type.banked && !s->wram && !s->runtime_ram)
        return MAX_ROM_OBJECT;

    return s->type.banked && !s->runtime_ram ? 65536u : 65534u;
}

static unsigned value_width(Type t)
{
    return width(value_type(t));
}

static int structure_object(Type t)
{
    return t.base == TY_STRUCT && !t.pointers;
}

static unsigned alignment(Type t)
{
    return ast_type_alignment(t);
}

static Type declaration_base(Parser *p);
static Type enum_specifier(Parser *p);
static void structure_definition(Parser *p, Structure *record);
static void free_expression(Expr *e);
static void free_statements(Statement *s);

enum { MAX_ERRORS = 50 };
typedef struct Recovery Recovery;

struct Recovery {
    jmp_buf env;
    Recovery *previous;
};

static Recovery *active_recovery;
static unsigned diagnostic_errors;
static int diagnostic_limit_hit;
static jmp_buf batch_abort_env;
static int batch_abort_active;
static FILE *batch_open_deps;
static FILE *batch_open_out;

static void batch_abort_now(void)
{
    if (batch_abort_active)
        longjmp(batch_abort_env, 1);

    exit(EXIT_FAILURE);
}

static void stop_if_error_limit(void)
{
    if (diagnostic_errors >= MAX_ERRORS) {
        if (!diagnostic_limit_hit) {
            diagnostic_limit_hit = 1;
            fputs("zicc: too many errors, stopping\n", stderr);
        }

        batch_abort_now();
    }
}

static void report_error(Location at, const char *format, ...)
{
    va_list args;

    stop_if_error_limit();
    fprintf(stderr, "%s:%d:%d: error: ", at.path, at.line, at.column);
    va_start(args, format);
    vfprintf(stderr, format, args);
    va_end(args);
    fputc('\n', stderr);
    ++diagnostic_errors;
    stop_if_error_limit();
}

static void error_at(Location at, const char *format, ...)
{
    va_list args;

    if (diagnostic_errors < MAX_ERRORS) {
        fprintf(stderr, "%s:%d:%d: error: ", at.path, at.line, at.column);
        va_start(args, format);
        vfprintf(stderr, format, args);
        va_end(args);
        fputc('\n', stderr);
        ++diagnostic_errors;
    }

    stop_if_error_limit();

    if (active_recovery)
        longjmp(active_recovery->env, 1);

    batch_abort_now();
}

static void warning_at(Location at, const char *format, ...)
{
    va_list args;

    fprintf(stderr, "%s:%d:%d: warning: ", at.path, at.line, at.column);
    va_start(args, format);
    vfprintf(stderr, format, args);
    va_end(args);
    fputc('\n', stderr);
}

static Location here(Parser *p)
{
    Location at = {p->path, p->line, p->column};

    return at;
}

static void *allocate(size_t size)
{
    void *memory = calloc(1, size);

    if (!memory) {
        fputs("zicc: out of memory\n", stderr);
        exit(EXIT_FAILURE);
    }

    return memory;
}

static void *reallocate(void *memory, size_t size)
{
    void *grown = realloc(memory, size);

    if (!grown) {
        fputs("zicc: out of memory\n", stderr);
        exit(EXIT_FAILURE);
    }

    return grown;
}

// Upper bounds for the parser tables, far beyond any real program
enum {
    MAX_SYMBOLS = 1 << 20,
    MAX_ALIASES = 1 << 16,
    MAX_TAGS = 1 << 16
};

static void stable_out_of_memory(void)
{
    fputs("zicc: out of memory\n", stderr);
    exit(EXIT_FAILURE);
}

// Reserve address space only, so an unused table costs no memory
static void *stable_reserve(size_t bytes)
{
#ifdef _WIN32
    void *base = VirtualAlloc(NULL, bytes, 0x2000 /* MEM_RESERVE */, 0x04 /* PAGE_READWRITE */);
#else
    void *base = mmap(NULL, bytes, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

    if (base == MAP_FAILED)
        base = NULL;
#endif

    if (!base)
        stable_out_of_memory();

    return base;
}

// Make the first bytes of a reserved table usable, new memory reads as zero
static void stable_commit(void *base, size_t bytes)
{
#ifdef _WIN32
    if (!VirtualAlloc(base, bytes, 0x1000 /* MEM_COMMIT */, 0x04 /* PAGE_READWRITE */))
        stable_out_of_memory();
#else
    if (mprotect(base, bytes, PROT_READ | PROT_WRITE))
        stable_out_of_memory();
#endif
}

static void stable_release(void *base, size_t bytes)
{
    if (!base)
        return;

#ifdef _WIN32
    (void)bytes;
    VirtualFree(base, 0, 0x8000 /* MEM_RELEASE */);
#else
    munmap(base, bytes);
#endif
}

/* Make room for needed entries in a table whose entries never move. Address space for
 * max_entries is reserved on first use and memory is committed in doubling steps, so
 * pointers into the table stay valid as it grows. Returns 0 past max_entries */
static int stable_grow(void **base, size_t entry_size, unsigned max_entries, unsigned *capacity,
                       unsigned needed)
{
    unsigned grown = *capacity ? *capacity : 64;

    if (needed <= *capacity)
        return 1;

    if (needed > max_entries)
        return 0;

    if (!*base)
        *base = stable_reserve(entry_size * max_entries);

    while (grown < needed) {
        grown *= 2;
    }

    if (grown > max_entries)
        grown = max_entries;

    stable_commit(*base, entry_size * grown);
    *capacity = grown;
    return 1;
}

static Symbol *parser_new_symbol_slot(Parser *p, Location at)
{
    void *base = p->symbols;

    if (!stable_grow(&base, sizeof *p->symbols, MAX_SYMBOLS, &p->symbol_capacity,
                     p->symbol_count + 1))
        error_at(at, "too many symbols (limit %u)", (unsigned)MAX_SYMBOLS);

    p->symbols = base;
    return &p->symbols[p->symbol_count++];
}

static Alias *parser_new_alias(Parser *p, Location at)
{
    void *base = p->aliases;

    if (!stable_grow(&base, sizeof *p->aliases, MAX_ALIASES, &p->alias_capacity,
                     p->alias_count + 1))
        error_at(at, "too many typedefs (limit %u)", (unsigned)MAX_ALIASES);

    p->aliases = base;
    return &p->aliases[p->alias_count++];
}

static Structure *parser_new_tag(Parser *p, Location at)
{
    void *base = p->tags;

    if (!stable_grow(&base, sizeof *p->tags, MAX_TAGS, &p->tag_capacity, p->tag_count + 1))
        error_at(at, "too many aggregate tags (limit %u)", (unsigned)MAX_TAGS);

    p->tags = base;
    return &p->tags[p->tag_count++];
}

// A copied parser starts with empty tables of its own instead of sharing the original's
static void parser_detach_tables(Parser *p)
{
    p->symbols = NULL;
    p->symbol_count = p->symbol_capacity = 0;
    p->aliases = NULL;
    p->alias_count = p->alias_capacity = 0;
    p->tags = NULL;
    p->tag_count = p->tag_capacity = 0;
    p->paths = NULL;
    p->path_count = p->path_capacity = 0;
    p->token_text = NULL;
    p->token_text_capacity = 0;
    p->symbol_buckets = NULL;
    p->symbol_bucket_mask = p->symbols_indexed = 0;
    p->owner_heads = NULL;
    p->owner_head_count = p->owners_indexed = 0;
}

static void parser_release_tables(Parser *p)
{
    stable_release(p->symbols, (size_t)MAX_SYMBOLS * sizeof *p->symbols);
    stable_release(p->aliases, (size_t)MAX_ALIASES * sizeof *p->aliases);
    stable_release(p->tags, (size_t)MAX_TAGS * sizeof *p->tags);
    free(p->paths);
    free(p->token_text);
    free(p->symbol_buckets);
    free(p->owner_heads);
    parser_detach_tables(p);
}

// Make room for at least count parameters, keeping the ones already stored
static void symbol_reserve_params(Symbol *s, unsigned count)
{
    unsigned capacity = s->param_capacity ? s->param_capacity : 4;
    Type *params;
    char (*names)[64];

    if (count <= s->param_capacity)
        return;

    while (capacity < count) {
        capacity *= 2;
    }

    params = allocate(capacity * sizeof *params);
    names = allocate(capacity * sizeof *names);

    if (s->param_capacity) {
        memcpy(params, s->params, s->param_capacity * sizeof *params);
        memcpy(names, s->param_names, s->param_capacity * sizeof *names);
    }

    free(s->params);
    free(s->param_names);
    s->params = params;
    s->param_names = names;
    s->param_capacity = capacity;
}

static void symbol_free_params(Symbol *s)
{
    free(s->params);
    free(s->param_names);
    s->params = NULL;
    s->param_names = NULL;
    s->param_capacity = 0;
}

// Copy a symbol so the copy owns its own parameter arrays and later edits stay separate
static void symbol_copy(Symbol *dst, const Symbol *src)
{
    Type *old_params = dst->params;
    char (*old_names)[64] = dst->param_names;
    unsigned name_next = dst->name_next; // dst keeps its own place in the name index
    unsigned owner_next = dst->owner_next; // dst keeps its own place in the owner index

    *dst = *src;
    dst->name_next = name_next;
    dst->owner_next = owner_next;
    dst->params = NULL;
    dst->param_names = NULL;
    dst->param_capacity = 0;

    if (src->param_capacity) {
        symbol_reserve_params(dst, src->param_capacity);
        memcpy(dst->params, src->params, src->param_capacity * sizeof *src->params);
        memcpy(dst->param_names, src->param_names, src->param_capacity * sizeof *src->param_names);
    }

    free(old_params);
    free(old_names);
}

static void expr_push_argument(Expr *e, Expr *argument)
{
    if (e->arg_count == e->arg_capacity) {
        unsigned capacity = e->arg_capacity ? e->arg_capacity * 2 : 4;
        Expr **args = allocate(capacity * sizeof *args);

        if (e->arg_count)
            memcpy(args, e->args, e->arg_count * sizeof *args);

        free(e->args);
        e->args = args;
        e->arg_capacity = capacity;
    }

    e->args[e->arg_count++] = argument;
}

// Give a cloned call node its own argument array holding the same entries
static void expr_own_arguments(Expr *e)
{
    Expr **args = NULL;

    if (e->arg_count) {
        args = allocate(e->arg_count * sizeof *args);
        memcpy(args, e->args, e->arg_count * sizeof *args);
    }

    e->args = args;
    e->arg_capacity = e->arg_count;
}

static const char *intern_path(Parser *p, const char *path)
{
    unsigned i;

    for (i = 0; i < p->path_count; ++i) {
        if (!strcmp(p->paths[i], path))
            return p->paths[i];
    }

    if (p->path_count == p->path_capacity) {
        unsigned capacity = p->path_capacity ? p->path_capacity * 2 : 16;
        char **paths = allocate(capacity * sizeof *paths);

        if (p->path_count)
            memcpy(paths, p->paths, p->path_count * sizeof *paths);

        free(p->paths);
        p->paths = paths;
        p->path_capacity = capacity;
    }

    p->paths[p->path_count] = allocate(strlen(path) + 1);
    strcpy(p->paths[p->path_count], path);
    return p->paths[p->path_count++];
}

static int peek(Parser *p)
{
    return (unsigned char)p->source[p->position];
}

static void advance(Parser *p)
{
    int c = peek(p);

    if (!c)
        return;

    ++p->position;

    if (c == '\n') {
        ++p->line;
        p->column = 1;
    } else
        ++p->column;
}

static unsigned escaped_byte(Parser *p)
{
    unsigned value;
    int c = peek(p);

    if (!c || c == '\n' || c == '\r')
        error_at(here(p), "unterminated string/character literal");

    advance(p);

    if (c != '\\')
        return (unsigned)c;

    c = peek(p);
    advance(p);

    switch (c) {
    case 'a':
        return 7;
    case 'b':
        return 8;
    case 't':
        return 9;
    case 'n':
        return 10;
    case 'v':
        return 11;
    case 'f':
        return 12;
    case 'r':
        return 13;
    case '\\':
    case '\'':
    case '"':
    case '?':
        return (unsigned)c;
    default:
        if (c >= '0' && c <= '7') {
            int i;

            value = (unsigned)(c - '0');

            for (i = 0; i < 2 && peek(p) >= '0' && peek(p) <= '7'; ++i) {
                value = value * 8 + (unsigned)(peek(p) - '0');
                advance(p);
            }
        } else if (c == 'x') {
            value = 0;

            if (!isxdigit(peek(p)))
                error_at(here(p), "hex escape needs digits");

            while (isxdigit(peek(p))) {
                int d = peek(p);

                value = value * 16 + (unsigned)(isdigit(d) ? d - '0' : tolower(d) - 'a' + 10);

                if (value > 255)
                    error_at(here(p), "escape exceeds one byte");

                advance(p);
            }
        } else
            error_at(here(p), "unsupported escape sequence");

        if (value > 255)
            error_at(here(p), "escape exceeds one byte");

        return value;
    }
}

// Reads the start of a preprocessor marker '#line N "' and returns how many bytes it used,
// or 0 if it is not one. Done by hand because sscanf measures the whole rest of the source
// first, which made every marker cost the length of the remaining file
static int line_marker(const char *s, int *line)
{
    const char *start = s;
    long value = 0;
    int negative = 0, digits = 0;

    if (strncmp(s, "#line", 5))
        return 0;

    s += 5;

    while (isspace((unsigned char)*s)) {
        ++s;
    }

    if (*s == '+' || *s == '-')
        negative = *s++ == '-';

    while (isdigit((unsigned char)*s)) {
        if (value < INT_MAX)
            value = value * 10 + (*s - '0');

        ++s;
        ++digits;
    }

    if (!digits)
        return 0;

    while (isspace((unsigned char)*s)) {
        ++s;
    }

    if (*s != '"')
        return 0;

    if (value > INT_MAX)
        value = INT_MAX;

    *line = (int)(negative ? -value : value);
    return (int)(s + 1 - start);
}

static void lex(Parser *p)
{
    Token *t = &p->token;

    for (;;) {
        while (isspace(peek(p))) {
            advance(p);
        }

        if (peek(p) == '#') {
            char path[2048];
            int line, consumed = 0;
            size_t length = 0;

            consumed = line_marker(p->source + p->position, &line);

            if (!consumed)
                error_at(here(p), "invalid source location marker");

            p->position += (size_t)consumed;

            while (peek(p) != '"') {
                unsigned byte = escaped_byte(p);

                if (!byte || length + 1 >= sizeof path)
                    error_at(here(p), "invalid source path");

                path[length++] = (char)byte;
            }

            path[length] = 0;

            while (peek(p) && peek(p) != '\n') {
                advance(p);
            }

            advance(p);
            p->path = intern_path(p, path);
            p->line = line;
            p->column = 1;
            continue;
        }

        if (peek(p) != '/')
            break;

        if (p->source[p->position + 1] == '/') {
            while (peek(p) && peek(p) != '\n') {
                advance(p);
            }
        } else if (p->source[p->position + 1] == '*') {
            Location at = here(p);

            advance(p);
            advance(p);

            while (peek(p) && !(peek(p) == '*' && p->source[p->position + 1] == '/')) {
                advance(p);
            }

            if (!peek(p))
                error_at(at, "unterminated comment");

            advance(p);
            advance(p);
        } else
            break;
    }

    memset(t, 0, sizeof *t);
    t->location = here(p);

    if (!peek(p)) {
        t->kind = TOK_EOF;
        return;
    }

    if (isalpha(peek(p)) || peek(p) == '_') {
        static const struct {
            const char *name;
            int kind;
        } keywords[] = {{"int", TOK_INT},
                        {"void", TOK_VOID},
                        {"char", TOK_CHAR},
                        {"_Bool", TOK_BOOL},
                        {"const", TOK_CONST},
                        {"volatile", TOK_VOLATILE},
                        {"__const", TOK_CONST},
                        {"__const__", TOK_CONST},
                        {"__volatile", TOK_VOLATILE},
                        {"__volatile__", TOK_VOLATILE},
                        {"union", TOK_UNION},
                        {"struct", TOK_STRUCT},
                        {"typedef", TOK_TYPEDEF},
                        {"extern", TOK_EXTERN},
                        {"while", TOK_WHILE},
                        {"return", TOK_RETURN},
                        {"float", TOK_FLOAT},
                        {"double", TOK_DOUBLE},
                        {"long", TOK_LONG},
                        {"unsigned", TOK_UNSIGNED},
                        {"signed", TOK_SIGNED},
                        {"short", TOK_SHORT},
                        {"__signed", TOK_SIGNED},
                        {"__signed__", TOK_SIGNED},
                        {"static", TOK_STATIC},
                        {"__dpage", TOK_DPAGE},
                        {"__loram", TOK_LORAM},
                        {"__hiram", TOK_HIRAM},
                        {"__farram", TOK_HIRAM},
                        {"__xbankram", TOK_XBANKRAM},
                        {"__sram", TOK_SRAM},
                        {"__packed", TOK_PACKED},
                        {"if", TOK_IF},
                        {"else", TOK_ELSE},
                        {"inline", TOK_INLINE},
                        {"__inline", TOK_INLINE},
                        {"__inline__", TOK_INLINE},
                        {"__forceinline", TOK_FORCEINLINE},
                        {"__noinline", TOK_NOINLINE},
                        {"__attribute", TOK_ATTRIBUTE},
                        {"__attribute__", TOK_ATTRIBUTE},
                        {"sizeof", TOK_SIZEOF},
                        {"break", TOK_BREAK},
                        {"continue", TOK_CONTINUE},
                        {"for", TOK_FOR},
                        {"do", TOK_DO},
                        {"__far", TOK_FAR},
                        {"case", TOK_CASE},
                        {"default", TOK_DEFAULT},
                        {"switch", TOK_SWITCH},
                        {"register", TOK_REGISTER},
                        {"auto", TOK_AUTO},
                        {"goto", TOK_GOTO},
                        {"__interrupt", TOK_INTERRUPT},
                        {"enum", TOK_ENUM}};

        size_t n = 0, i;

        while (isalnum(peek(p)) || peek(p) == '_') {
            if (n + 1 >= sizeof t->name)
                error_at(t->location, "identifier too long");

            t->name[n++] = (char)peek(p);
            advance(p);
        }

        t->kind = TOK_NAME;

        for (i = 0; i < sizeof keywords / sizeof keywords[0]; ++i) {
            if (!strcmp(t->name, keywords[i].name) &&
                !(p->c89_keywords && keywords[i].kind == TOK_INLINE && t->name[0] != '_'))
                t->kind = keywords[i].kind;
        }

        return;
    }

    if (peek(p) == '"') {
        advance(p);
        t->kind = TOK_STRING;

        while (peek(p) != '"') {
            if (t->length == MAX_STRING_BYTES)
                error_at(t->location, "string literal exceeds %u bytes", MAX_STRING_BYTES);

            if (t->length == p->token_text_capacity) {
                p->token_text_capacity = p->token_text_capacity ? p->token_text_capacity * 2 : 256;
                p->token_text = reallocate(p->token_text, p->token_text_capacity);
            }

            p->token_text[t->length++] = (unsigned char)escaped_byte(p);
        }

        t->bytes = p->token_text;
        advance(p);
        return;
    }

    if (peek(p) == '\'') {
        advance(p);
        t->kind = TOK_NUMBER;
        t->number = escaped_byte(p);
        t->number_type = type(TY_INT, 0);

        if (peek(p) != '\'')
            error_at(t->location, "expected one character");

        advance(p);
        return;
    }

    if (isdigit(peek(p)) ||
        (peek(p) == '.' && isdigit((unsigned char)p->source[p->position + 1]))) {
        char literal[128], *end;
        size_t n = 0;
        unsigned long long value;
        int floating = 0, is_unsigned = 0, is_long = 0, decimal;

        while (isalnum(peek(p)) || peek(p) == '.' || peek(p) == '_' ||
               ((peek(p) == '+' || peek(p) == '-') && n &&
                (literal[n - 1] == 'e' || literal[n - 1] == 'E' || literal[n - 1] == 'p' ||
                 literal[n - 1] == 'P'))) {
            if (n + 1 >= sizeof literal)
                error_at(t->location, "integer literal too long");

            literal[n++] = (char)peek(p);
            advance(p);
        }

        literal[n] = 0;

        if (strchr(literal, '.') ||
            ((literal[1] != 'x' && literal[1] != 'X') &&
             (strchr(literal, 'e') || strchr(literal, 'E'))) ||
            strchr(literal, 'p') || strchr(literal, 'P'))
            floating = 1;

        t->kind = TOK_NUMBER;

        if (floating) {
            float f;
            double d;
            uint64_t bits;
            size_t len = strlen(literal);

            if (binary64_enabled &&
                !(len && (literal[len - 1] == 'f' || literal[len - 1] == 'F'))) {
                errno = 0;
                d = strtod(literal, &end);

                if ((*end == 'l' || *end == 'L') && !end[1])
                    ++end;
                if (*end)
                    error_at(t->location, "invalid floating literal");

                memcpy(&bits, &d, sizeof bits);
                t->number = (uint32_t)bits;
                t->number_high = (uint32_t)(bits >> 32);
                t->number_type = type(TY_DOUBLE, 0);
                return;
            }

            errno = 0;
            f = strtof(literal, &end);

            if ((*end == 'f' || *end == 'F' || *end == 'l' || *end == 'L') && !end[1])
                ++end;
            if (*end)
                error_at(t->location, "invalid floating literal");

            memcpy(&t->number, &f, 4);
            t->number_type = type(TY_FLOAT, 0);
            return;
        }

        errno = 0;
        value = strtoull(literal, &end, 0);
        decimal = literal[0] != '0';

        if (*end == 'u' || *end == 'U') {
            is_unsigned = 1;
            ++end;
        }

        if (*end == 'l' || *end == 'L') {
            char first = *end++;

            is_long = 1;

            if (*end == first) {
                is_long = 2;
                ++end;
            }
        }

        if (*end == 'u' || *end == 'U') {
            if (is_unsigned)
                error_at(t->location, "invalid integer suffix");

            is_unsigned = 1;
            ++end;
        }

        if (errno || *end)
            error_at(t->location, "invalid/out-of-range integer literal");

        if (is_long == 2) {
            if (!is_unsigned && value > INT64_MAX) {
                if (decimal)
                    error_at(t->location, "invalid/out-of-range integer literal");

                is_unsigned = 1;
            }
        } else if (is_unsigned) {
            if (value > UINT32_MAX)
                is_long = 2;
            else if (is_long || value > 65535u)
                is_long = 1;
        } else if (decimal) {
            if (value > INT64_MAX)
                error_at(t->location, "invalid/out-of-range integer literal");

            if (value > INT32_MAX)
                is_long = 2;
            else if (is_long || value > 32767u)
                is_long = 1;
        } else if (!is_long && value <= 32767u) {
            /* signed int */
        } else if (!is_long && value <= 65535u) {
            is_unsigned = 1;
        } else if (value <= INT32_MAX) {
            is_long = 1;
        } else if (value <= UINT32_MAX) {
            is_long = 1;
            is_unsigned = 1;
        } else {
            is_long = 2;

            if (value > INT64_MAX)
                is_unsigned = 1;
        }

        t->number = (uint32_t)value;
        t->number_high = (uint32_t)(value >> 32);
        t->number_type = type(is_long == 2 ? TY_LONGLONG : is_long ? TY_LONG : TY_INT, 0);
        t->number_type.is_unsigned = is_unsigned;
        return;
    }

    if (peek(p) == '.' && !strncmp(p->source + p->position, "...", 3)) {
        advance(p);
        advance(p);
        advance(p);
        t->kind = TOK_ELLIPSIS;
        return;
    }

    {
        static const struct {
            const char *text;
            int kind;
        } operators[] = {{"<<=", TOK_SHLEQ}, {">>=", TOK_SHREQ}, {"++", TOK_INC},
                         {"--", TOK_DEC},    {"->", TOK_ARROW},  {"==", TOK_EQ},
                         {"!=", TOK_NE},     {"<=", TOK_LE},     {">=", TOK_GE},
                         {"&&", TOK_LAND},   {"||", TOK_LOR},    {"<<", TOK_SHL},
                         {">>", TOK_SHR},    {"+=", TOK_ADDEQ},  {"-=", TOK_SUBEQ},
                         {"*=", TOK_MULEQ},  {"/=", TOK_DIVEQ},  {"%=", TOK_MODEQ},
                         {"&=", TOK_ANDEQ},  {"|=", TOK_OREQ},   {"^=", TOK_XOREQ}};

        size_t i;

        for (i = 0; i < sizeof operators / sizeof operators[0]; ++i) {
            if (!strncmp(p->source + p->position, operators[i].text, strlen(operators[i].text))) {
                size_t j;

                t->kind = operators[i].kind;

                for (j = 0; j < strlen(operators[i].text); ++j) {
                    advance(p);
                }

                return;
            }
        }
    }
    t->kind = peek(p);
    advance(p);
}

static int accept(Parser *p, int kind)
{
    if (p->token.kind != kind)
        return 0;

    lex(p);
    return 1;
}

static void expect(Parser *p, int kind, const char *description)
{
    if (!accept(p, kind))
        error_at(p->token.location, "expected %s", description);
}

static unsigned symbol_name_hash(const char *name)
{
    unsigned hash = 2166136261u;

    while (*name) {
        hash = (hash ^ (unsigned char)*name++) * 16777619u;
    }

    return hash;
}

// Adds symbols created since the last lookup to the name index. Names are filled in right
// after a slot is made and never change, so indexing at lookup time sees the final name
static void symbol_index_update(Parser *p)
{
    if ((size_t)p->symbol_count * 2 > (size_t)p->symbol_bucket_mask + 1 || !p->symbol_buckets) {
        unsigned buckets = 1024;

        while (buckets < p->symbol_count * 4) {
            buckets *= 2;
        }

        free(p->symbol_buckets);
        p->symbol_buckets = allocate(buckets * sizeof *p->symbol_buckets);
        p->symbol_bucket_mask = buckets - 1;
        p->symbols_indexed = 0;
    }

    for (; p->symbols_indexed < p->symbol_count; ++p->symbols_indexed) {
        Symbol *s = &p->symbols[p->symbols_indexed];
        unsigned *bucket = &p->symbol_buckets[symbol_name_hash(s->name) & p->symbol_bucket_mask];

        s->name_next = *bucket;
        *bucket = p->symbols_indexed + 1;
    }
}

// The first symbol (index + 1) whose name hashes like this one, newest first
static unsigned symbol_chain(Parser *p, const char *name)
{
    symbol_index_update(p);
    return p->symbol_buckets[symbol_name_hash(name) & p->symbol_bucket_mask];
}

static Symbol *find_symbol(Parser *p, const char *name)
{
    unsigned i;

    for (i = symbol_chain(p, name); i; i = p->symbols[i - 1].name_next) {
        Symbol *s = &p->symbols[i - 1];

        if (!strcmp(s->name, name) && !s->block_linkage &&
            (!s->owner || (p->current && s->owner == p->current->id && s->active)))
            return s;
    }

    return NULL;
}

static Alias *find_alias(Parser *p, const char *name)
{
    unsigned i;
    Symbol *s = find_symbol(p, name);

    for (i = p->alias_count; i; --i) {
        Alias *a = &p->aliases[i - 1];

        if (strcmp(a->name, name) || !a->active ||
            (a->owner && (!p->current || a->owner != p->current->id)))
            continue;
        if (s && ((s->owner && !a->owner) || (s->owner == a->owner && s->scope >= a->scope)))
            return NULL;

        return a;
    }

    return NULL;
}

static Type promoted(Type t);
static Type default_argument_promoted(Type t);

static int same_type(Type a, Type b)
{
    if (a.signature != b.signature) {
        int i;

        if (!a.signature || !b.signature || a.signature->variadic != b.signature->variadic ||
            !same_type(a.signature->result, b.signature->result))
            return 0;

        if (a.signature->count < 0 || b.signature->count < 0) {
            FunctionType *prototype = a.signature->count < 0 ? b.signature : a.signature;

            for (i = 0; i < prototype->count; ++i) {
                Type parameter = unqualified_value(prototype->parameters[i]);

                if (!same_type(parameter, default_argument_promoted(parameter)))
                    return 0;
            }
        } else {
            if (a.signature->count != b.signature->count)
                return 0;

            for (i = 0; i < a.signature->count; ++i) {
                if (!same_type(unqualified_value(a.signature->parameters[i]),
                               unqualified_value(b.signature->parameters[i])))
                    return 0;
            }
        }
    }

    return a.base == b.base && a.is_bool == b.is_bool && a.is_short == b.is_short &&
           a.is_plain_char == b.is_plain_char && a.pointers == b.pointers && a.tag == b.tag &&
           a.constant == b.constant && a.is_volatile == b.is_volatile &&
           a.pointer_volatiles == b.pointer_volatiles && a.is_unsigned == b.is_unsigned &&
           a.array == b.array && a.pointer_constants == b.pointer_constants &&
           a.far_pointers == b.far_pointers &&
           ((!a.element && !b.element) ||
            (a.element && b.element && same_type(*a.element, *b.element)));
}

/* Widen only the pointer value being converted, never pointers stored in its referent */
static int compatible_array_referent(Type parameter, Type value)
{
    if (value.constant && !parameter.constant)
        return 0;
    if (value.is_volatile && !parameter.is_volatile)
        return 0;
    if (value.pointer_volatiles & ~parameter.pointer_volatiles)
        return 0;
    if (value.pointer_constants & ~parameter.pointer_constants)
        return 0;

    parameter.constant = value.constant = 0;
    parameter.pointer_constants = value.pointer_constants = 0;
    parameter.is_volatile = value.is_volatile = 0;
    parameter.pointer_volatiles = value.pointer_volatiles = 0;

    if (parameter.array && value.array && (parameter.array == ~0u || value.array == ~0u))
        parameter.array = value.array = ~0u;
    if (parameter.element && value.element) {
        Type a = *parameter.element, b = *value.element;

        parameter.element = value.element = NULL;
        return same_type(parameter, value) && compatible_array_referent(a, b);
    }

    return same_type(parameter, value);
}

static int void_pointer(Type t)
{
    return t.base == TY_VOID && t.pointers == 1 && !t.element;
}

static int compatible_argument(Type parameter, const Expr *arg)
{
    Type value = unqualified_value(arg->type);

    parameter = unqualified_value(parameter);

    if (function_pointer(parameter) || function_pointer(value)) {
        if (function_pointer(parameter) && arg->kind == EX_INT && !arg->value && !arg->value_high &&
            ((!value.pointers &&
              (value.base == TY_INT || value.base == TY_CHAR || value.base == TY_LONG)) ||
             (value.pointers == 1 && value.base == TY_VOID)))
            return 1;

        return same_type(parameter, value);
    }

    if (!parameter.pointers && !value.pointers && parameter.base != TY_STRUCT &&
        value.base != TY_STRUCT && parameter.base != TY_VOID && value.base != TY_VOID)
        return 1;
    if (!parameter.pointers && parameter.base == TY_INT && !value.pointers && value.base == TY_CHAR)
        return 1;
    if (parameter.pointers && arg->kind == EX_INT && !arg->value && !arg->value_high)
        return 1;

    if (parameter.pointers && value.pointers) {
        if (far_pointer(value) && !far_pointer(parameter))
            return 0;
        if (far_pointer(parameter))
            value = far_type(value);

        if (void_pointer(parameter) || void_pointer(value)) {
            Type to = pointed_type(parameter), from = pointed_type(value);

            return (!object_constant(from) || object_constant(to)) &&
                   (!object_volatile(from) || object_volatile(to));
        }
    }

    if (parameter.element || value.element)
        return compatible_array_referent(parameter, value);
    if (parameter.pointers == 1 && parameter.constant && !value.constant)
        value.constant = 1;
    if (parameter.pointers == 1 && parameter.is_volatile && !value.is_volatile)
        value.is_volatile = 1;

    if (parameter.pointers > 1 && parameter.pointers == value.pointers) {
        unsigned pointee = pointer_bit(parameter.pointers - 1);
        value.pointer_constants |= parameter.pointer_constants & pointee;
        value.pointer_volatiles |= parameter.pointer_volatiles & pointee;
    }

    return same_type(parameter, value);
}

static Type strip_far(Type t)
{
    t.far_pointers = 0;

    if (t.element)
        t.element = type_copy(strip_far(*t.element));

    return t;
}

static int pointer_far_mismatch(Type a, Type b)
{
    if (function_pointer(a) || function_pointer(b))
        return 0;

    return !same_type(a, b) && same_type(strip_far(a), strip_far(b));
}

static int far_to_near_mismatch(Type target, const Expr *arg)
{
    Type value = unqualified_value(arg->type);

    target = unqualified_value(target);
    return target.pointers && value.pointers && !function_pointer(target) &&
           !function_pointer(value) && far_pointer(value) && !far_pointer(target);
}

static int nested_far_mismatch(Type target, const Expr *arg)
{
    Expr copy = *arg;
    Type value = unqualified_value(arg->type);

    target = unqualified_value(target);

    if (!target.pointers || !value.pointers || function_pointer(target) || function_pointer(value))
        return 0;

    copy.type = strip_far(value);
    return compatible_argument(strip_far(target), &copy);
}

static void declaration_qualifiers(Parser *p, int *constant, int *vol)
{
    while (p->token.kind == TOK_CONST || p->token.kind == TOK_VOLATILE) {
        if (accept(p, TOK_CONST))
            *constant = 1;
        else {
            lex(p);
            *vol = 1;
        }
    }
}

static int storage_specifier(Parser *p, int *storage, int local)
{
    int kind = p->token.kind;

    if (!storage)
        return 0;
    if (kind != TOK_TYPEDEF && kind != TOK_STATIC && kind != TOK_EXTERN &&
        (!local || (kind != TOK_AUTO && kind != TOK_REGISTER)))
        return 0;
    if (*storage)
        error_at(p->token.location, "conflicting storage classes");

    *storage = kind;
    lex(p);
    return 1;
}

static Expr *assignment_expression(Parser *p);
static void integer_constant_operands(Expr *e, const char *context);
static uint64_t initializer_wide_constant(Expr *e, int active);

static int wram_specifier(Parser *p, int *wram)
{
    Location at = p->token.location;
    int kind = p->token.kind == TOK_HIRAM      ? WRAM_HIRAM
               : p->token.kind == TOK_XBANKRAM ? WRAM_XBANK
               : p->token.kind == TOK_LORAM    ? WRAM_LORAM
               : p->token.kind == TOK_SRAM     ? WRAM_SRAM_FIRST
                                               : WRAM_NONE;

    if (!kind)
        return 0;
    if (!wram)
        error_at(at, "%s placement requires a static-storage object",
                 kind == WRAM_SRAM_FIRST ? "SRAM" : "WRAM");

    lex(p);

    if (kind == WRAM_SRAM_FIRST) {
        Expr *expr;
        uint64_t bank;

        if (!sram_capacity)
            error_at(at, "__sram requires a build with --sram-size");

        expect(p, '(', "'(' after __sram");
        expr = assignment_expression(p);
        integer_constant_operands(expr, "__sram window");
        bank = initializer_wide_constant(expr, 1);
        free_expression(expr);
        expect(p, ')', "')' after __sram window");

        if (bank > (sram_capacity - 1) / sram_window_size)
            error_at(at, "__sram window index is outside installed cartridge SRAM");

        kind += (int)bank;
    }

    if (*wram && *wram != kind)
        error_at(at, "conflicting %s placement attributes",
                 kind >= WRAM_SRAM_FIRST || *wram >= WRAM_SRAM_FIRST ? "SRAM" : "WRAM");

    *wram = kind;
    return 1;
}

static Type declaration_base_with_storage(Parser *p, int *storage, int local, int *wram)
{
    Type result = type(TY_INT, 0);

    unsigned i;
    int found = 0, sign = -1, used_alias = 0;
    int constant = 0, vol = 0;
    int rank = 0, has_int = 0, long_count = 0, has_double = 0;

    for (;;) {
        int token;

        declaration_qualifiers(p, &constant, &vol);

        if (storage_specifier(p, storage, local) || wram_specifier(p, wram))
            continue;

        token = p->token.kind;

        if (token == TOK_SIGNED || token == TOK_UNSIGNED) {
            if (sign >= 0)
                error_at(p->token.location, "conflicting signed/unsigned specifiers");

            sign = token == TOK_UNSIGNED;
        } else if (token == TOK_SHORT || token == TOK_LONG || token == TOK_CHAR) {
            if (rank && !(rank == TOK_LONG && token == TOK_LONG && long_count == 1))
                error_at(p->token.location, "conflicting integer type specifiers");
            if (token == TOK_LONG)
                ++long_count;

            rank = token;
        } else if (token == TOK_DOUBLE) {
            if (has_double)
                error_at(p->token.location, "duplicate double specifier");

            has_double = 1;
        } else if (token == TOK_INT) {
            if (has_int)
                error_at(p->token.location, "duplicate int specifier");

            has_int = 1;
        } else
            break;

        lex(p);
    }

    if (has_double) {
        if (sign >= 0 || has_int || (rank && rank != TOK_LONG) || long_count > 1)
            error_at(p->token.location, "invalid double type specifiers");

        found = 1;
        result.base = binary64_enabled ? TY_DOUBLE : TY_FLOAT;
    } else if (rank || has_int) {
        found = 1;

        if (rank == TOK_CHAR) {
            if (has_int)
                error_at(p->token.location, "char cannot be combined with int");

            result.base = TY_CHAR;
            result.is_plain_char = sign < 0;
        } else if (rank == TOK_LONG)
            result.base = long_count == 2 ? TY_LONGLONG : TY_LONG;
        else if (rank == TOK_SHORT)
            result.is_short = 1;
    } else if (accept(p, TOK_BOOL)) {
        found = 1;
        result.base = TY_CHAR;
        result.is_bool = 1;

        if (sign >= 0)
            error_at(p->token.location, "_Bool cannot have a sign modifier");
    } else if (accept(p, TOK_VOID)) {
        found = 1;
        result.base = TY_VOID;
    } else if (accept(p, TOK_FLOAT)) {
        found = 1;
        result.base = TY_FLOAT;
    } else if (accept(p, TOK_ENUM)) {
        if (sign >= 0)
            error_at(p->token.location, "enum cannot have a signed/unsigned modifier");

        result = enum_specifier(p);
        found = 1;
    } else if (p->token.kind == TOK_STRUCT || p->token.kind == TOK_UNION) {
        int is_union = p->token.kind == TOK_UNION;
        int packed;

        lex(p);
        packed = accept(p, TOK_PACKED);
        result.base = TY_STRUCT;
        found = 1;
        {
            char name[64] = "";

            unsigned owner = p->current ? p->current->id : 0;
            Structure *record = NULL;

            if (p->token.kind == TOK_NAME) {
                strcpy(name, p->token.name);
                lex(p);
            } else if (p->token.kind != '{')
                error_at(p->token.location, "expected %s tag or definition",
                         is_union ? "union" : "struct");

            if (*name)
                for (i = p->tag_count; i; --i) {
                    if (p->tags[i - 1].active && !strcmp(p->tags[i - 1].name, name)) {
                        record = &p->tags[i - 1];
                        break;
                    }
                }

            /* A definition or standalone forward declaration introduces a tag
             * in this scope; an ordinary reference can use an enclosing tag. */
            if (record && (p->token.kind == '{' || p->token.kind == ';') &&
                (record->owner != owner || record->scope != p->scope))
                record = NULL;
            if (record && record->is_enum)
                error_at(p->token.location, "tag '%s' was declared as enum", name);
            if (record && record->is_union != (unsigned)is_union)
                error_at(p->token.location, "tag '%s' was declared as %s", name,
                         record->is_union ? "union" : "struct");

            if (!record) {
                record = parser_new_tag(p, p->token.location);
                strcpy(record->name, name);
                record->owner = owner;
                record->scope = p->scope;
                record->active = 1;
                record->is_union = is_union;
            }

            result.tag = (unsigned)(record - p->tags) + 1;
            result.structure = record;

            // __packed belongs to the definition, so a plain reference cannot change the layout
            if (packed && (is_union || p->token.kind != '{'))
                error_at(p->token.location, "__packed requires a struct definition");

            if (p->token.kind == '{') {
                // Nested definitions recurse, so they share the parser's nesting limit
                enter_nested_parse(p);
                record->packed = (unsigned)packed;
                structure_definition(p, record);
                --p->parse_depth;
            }
        }
    } else if (p->token.kind == TOK_NAME) {
        Alias *a = find_alias(p, p->token.name);

        if (a && sign < 0) {
            result = a->type;
            found = 1;
            used_alias = 1;
            lex(p);
        }
    }

    if (!found && sign < 0) {
        if (p->token.kind != TOK_NAME && p->token.kind != '*' && p->token.kind != '(')
            error_at(p->token.location, "expected a supported type declaration");

        warning_at(p->token.location, "implicit int type specifier");
    }

    if (result.enum_tag && sign >= 0)
        error_at(p->token.location, "enum cannot have a signed/unsigned modifier");
    if (sign >= 0 &&
        (result.base == TY_VOID || result.base == TY_FLOAT || result.base == TY_STRUCT))
        error_at(p->token.location, "signed/unsigned requires an integer type specifier");
    if (result.base == TY_CHAR && !used_alias)
        result.is_unsigned = 1;
    if (sign >= 0)
        result.is_unsigned = sign;

    do {
        declaration_qualifiers(p, &constant, &vol);
    } while (storage_specifier(p, storage, local) || wram_specifier(p, wram));

    if (vol)
        result = volatile_object(result);
    if (constant)
        result = const_object(result);

    return result;
}

static Type declaration_base(Parser *p)
{
    return declaration_base_with_storage(p, NULL, 0, NULL);
}

static unsigned reg_width(Type t)
{
    t = value_type(t);
    return !t.pointers && (t.base == TY_LONGLONG || t.base == TY_DOUBLE) ? 8 : width(t) > 2 ? 4 : 2;
}

static unsigned argument_width(Type t)
{
    t = value_type(t);
    return structure_object(t) ? width(t) : reg_width(t);
}

static int register_parameter(unsigned index, Type t)
{
    return index < 2 && !structure_object(value_type(t)) && reg_width(t) == 2;
}

#include "parser.inc"

/* Volatile accesses are observable even when their result is discarded.
 * Address formation alone does not read the object being addressed. */
static int volatile_type(Type t)
{
    return ast_volatile_type(t);
}

static int volatile_expression(Expr *e);

static int volatile_address(Expr *e)
{
    if (e->kind == EX_OBJECT)
        return 0;
    if (e->kind == EX_DEREF)
        return volatile_expression(e->left);
    if (e->kind == EX_MEMBER)
        return e->op == TOK_ARROW ? volatile_expression(e->left) : volatile_address(e->left);

    return volatile_expression(e);
}

static int volatile_expression(Expr *e)
{
    unsigned i;

    if (!e)
        return 0;
    if (e->kind == EX_ADDRESS)
        return volatile_address(e->left);
    if (lvalue(e) && !e->type.array && volatile_type(e->type))
        return 1;
    if (volatile_expression(e->left) || volatile_expression(e->right) ||
        volatile_expression(e->third))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (volatile_expression(e->args[i]))
            return 1;
    }

    return 0;
}

static int volatile_statements(Statement *s);

static int volatile_statement(Statement *s)
{
    return s && (volatile_expression(s->expression) || volatile_expression(s->step) ||
                 volatile_statements(s->initial) || volatile_statements(s->body) ||
                 volatile_statements(s->alternate));
}

static int volatile_statements(Statement *s)
{
    for (; s; s = s->next) {
        if (volatile_statement(s))
            return 1;
    }

    return 0;
}

#include "codegen/codegen.inc"

static void free_expression(Expr *e)
{
    unsigned i;

    if (!e)
        return;

    for (i = 0; i < e->arg_count; ++i) {
        free_expression(e->args[i]);
    }

    free(e->args);
    free_expression(e->left);
    free_expression(e->right);
    free_expression(e->third);
    free(e);
}

static void free_statements(Statement *s)
{
    while (s) {
        Statement *next = s->next;

        free_statements(s->body);
        free_statements(s->alternate);
        free_statements(s->initial);
        free_expression(s->step);
        free_expression(s->expression);
        free(s);
        s = next;
    }
}

#include "source_lto.inc"

/* Packaged headers sit in include/ beside the compiler, else in include/ in
 * the current directory. POSIX has no call that names the running program,
 * so Windows asks its C runtime and other systems resolve argv[0] directly
 * or through PATH. */
static const char *default_include_directory(const char *argv0, char *directory, size_t capacity)
{
    const char *result = "include", *slash;
    char *program = NULL;
#ifdef _WIN32
    char *found = NULL;

    struct _stat attributes;
    (void)argv0;

    if (_get_pgmptr(&found) == 0 && found)
        program = _strdup(found);
#else
    struct stat attributes;

    if (argv0 && strchr(argv0, '/'))
        program = realpath(argv0, NULL);
    else if (argv0 && *argv0) {
        const char *search = getenv("PATH");
        char candidate[4096];

        while (search && !program) {
            const char *end = strchr(search, ':');
            size_t length = end ? (size_t)(end - search) : strlen(search);
            /* An empty PATH entry names the current directory */
            int n = snprintf(candidate, sizeof candidate, "%.*s/%s", length ? (int)length : 1,
                             length ? search : ".", argv0);

            /* Like the shell, take only a regular file: a directory passes X_OK too */
            if (n > 0 && (size_t)n < sizeof candidate && stat(candidate, &attributes) == 0 &&
                S_ISREG(attributes.st_mode) && access(candidate, X_OK) == 0)
                program = realpath(candidate, NULL);

            search = end ? end + 1 : NULL;
        }
    }
#endif

    if (!program)
        return result;

    slash = strrchr(program, '/');
#ifdef _WIN32
    {
        const char *backslash = strrchr(program, '\\');

        if (!slash || (backslash && backslash > slash))
            slash = backslash;
    }
#endif

    if (slash && (size_t)(slash - program) + sizeof "/include" <= capacity) {
        size_t length = (size_t)(slash - program);

        memcpy(directory, program, length);
        memcpy(directory + length, "/include", sizeof "/include");
#ifdef _WIN32

        if (_stat(directory, &attributes) == 0 && (attributes.st_mode & _S_IFDIR))
            result = directory;
#else
        if (stat(directory, &attributes) == 0 && S_ISDIR(attributes.st_mode))
            result = directory;
#endif
    }

    free(program);
    return result;
}

// Clear all file-scope mutable compiler state so repeated jobs stay isolated
static void reset_compiler_state(void)
{
    binary64_enabled = 0;
    large_rom_objects = 0;
    sram_first_bank = 0;
    sram_window_size = 0;
    sram_capacity = 0;
    active_recovery = NULL;
    diagnostic_errors = 0;
    diagnostic_limit_hit = 0;
    batch_open_deps = NULL;
    batch_open_out = NULL;
    memset(&bank_state, 0, sizeof bank_state);
    memset(&cg, 0, sizeof cg);
    memset(&inl, 0, sizeof inl);
    dp_summary_count = 0;
    ir_driver_reset_caches();
}

// Optimization switch table mapping CLI names to Parser disable fields and -O thresholds
typedef struct {
    const char *name; // positive feature name (e.g. "inline" -> --inline / --no-inline)
    size_t no_field_offset; // byte offset of Parser.no_* field
    int min_opt_level; // lowest -O level that enables this feature by default
} OptToggleSpec;

static const OptToggleSpec opt_toggle_specs[] = {
    {"branch-relaxation", offsetof(Parser, no_branch_relaxation), 0},
    {"strength-reduction", offsetof(Parser, no_strength_reduction), 1},
    {"indexed-dpage", offsetof(Parser, no_indexed_dpage), 1},
    {"direct-dpage", offsetof(Parser, no_direct_dpage), 1},
    {"indexed-operands", offsetof(Parser, no_indexed_operands), 1},
    {"known-values", offsetof(Parser, no_known_values), 1},
    {"value-reuse", offsetof(Parser, no_value_reuse), 1},
    {"dp-homes", offsetof(Parser, no_dp_homes), 1},
    {"stack-frames", offsetof(Parser, no_stack_frames), 1},
    {"line-passes", offsetof(Parser, no_line_passes), 1},
    {"copy-selection", offsetof(Parser, no_copy_selection), 1},
    {"loop-index-retention", offsetof(Parser, no_loop_index_retention), 2},
    {"byte-shuffles", offsetof(Parser, no_byte_shuffles), 2},
    {"store-fusion", offsetof(Parser, no_store_fusion), 2},
    {"divmod-reuse", offsetof(Parser, no_divmod_reuse), 2},
    {"register-loops", offsetof(Parser, no_register_loops), 2},
    {"dp-summaries", offsetof(Parser, no_dp_summaries), 2},
    {"index-elimination", offsetof(Parser, no_index_elimination), 2},
    {"body-optimizations", offsetof(Parser, no_body_optimizations), 2},
    {"inline", offsetof(Parser, no_inline), 2},
    {"bank-specialization", offsetof(Parser, no_bank_specialization), 3},
};

static int match_opt_toggle(const char *arg, int *overrides)
{
    size_t count = sizeof opt_toggle_specs / sizeof opt_toggle_specs[0];
    int disable = 0;
    const char *feature = NULL;

    if (!strncmp(arg, "--no-", 5)) {
        disable = 1;
        feature = arg + 5;
    } else if (!strncmp(arg, "--", 2)) {
        disable = 0;
        feature = arg + 2;
    } else {
        return 0;
    }

    for (size_t k = 0; k < count; ++k) {
        if (!strcmp(feature, opt_toggle_specs[k].name)) {
            overrides[k] = disable ? 0 : 1;
            return 1;
        }
    }

    return 0;
}

static void apply_opt_settings(Parser *p, int opt_level, const int *overrides,
                               int loop_unroll_override, int lut_override)
{
    size_t count = sizeof opt_toggle_specs / sizeof opt_toggle_specs[0];

    p->opt_level = opt_level;

    for (size_t k = 0; k < count; ++k) {
        int enabled = overrides[k] >= 0 ? overrides[k] : (opt_level >= opt_toggle_specs[k].min_opt_level);
        int *no_field = (int *)((char *)p + opt_toggle_specs[k].no_field_offset);

        *no_field = enabled ? 0 : 1;
    }

    if (loop_unroll_override >= 0) {
        p->loop_unroll_mode = loop_unroll_override;
    } else if (opt_level <= 1) {
        p->loop_unroll_mode = OPT_LOOP_UNROLL_OFF;
    } else if (opt_level == 2) {
        p->loop_unroll_mode = OPT_LOOP_UNROLL_FULL;
    } else {
        p->loop_unroll_mode = OPT_LOOP_UNROLL_ALL;
    }

    p->no_loop_unroll = (p->loop_unroll_mode == OPT_LOOP_UNROLL_OFF);

    if (lut_override >= 0) {
        p->lut_synthesis_mode = lut_override;
    } else if (opt_level <= 1) {
        p->lut_synthesis_mode = OPT_LUT_OFF;
    } else if (opt_level == 2) {
        p->lut_synthesis_mode = OPT_LUT_SMALL;
    } else {
        p->lut_synthesis_mode = OPT_LUT_ALL;
    }
}

static int compile_units(int argc, char **argv, const char **lto_sources, Parser **lto_units)
{
    Parser *p = allocate(sizeof *p);
    FILE *out;

    unsigned i;
    int failed;

    unsigned lto_count = 1;
    lto_sources[0] = argc > 1 ? argv[1] : NULL;

    unsigned lto_units_count = 0;
    char packaged_include[2048];
    const char *include_directory = NULL, *dependency_path = NULL;
    const char *quote_directories[16]; // -iquote folders, in search order
    unsigned quote_directory_count = 0;
    FILE *dependencies = NULL;
    int opt_level = 3; // default matches full single-file optimizations
    int opt_overrides[sizeof opt_toggle_specs / sizeof opt_toggle_specs[0]];
    int loop_unroll_override = -1;
    int lut_override = -1;

    for (size_t k = 0; k < sizeof opt_overrides / sizeof opt_overrides[0]; ++k) {
        opt_overrides[k] = -1;
    }

    if (argc < 4 || strcmp(argv[2], "-o")) {
        fputs("usage: zicc input.c -o output.s [-I include-directory] [-iquote directory] "
              "[--dependencies file] "
              "[-O0|-O1|-O2|-O3|-O4] [--loop-unroll=off|full|all] [--lut-synthesis=off|small|all] "
              "[--no-lut-synthesis] [--binary64] [--large-rom-objects] [--c89-keywords] "
              "[--no-strength-reduction] [--no-indexed-dpage] [--no-direct-dpage] "
              "[--no-indexed-operands] [--no-loop-index-retention] [--no-known-values] "
              "[--no-byte-shuffles] [--no-store-fusion] [--no-private-regions] [--no-value-reuse] "
              "[--no-branch-relaxation] [--no-divmod-reuse] [--no-register-loops] "
              "[--no-dp-counters] [--no-dp-homes] [--no-stack-frames] [--no-line-passes] "
              "[--no-register-cursors] [--no-dp-summaries] [--no-index-elimination] "
              "[--no-region-homes] [--no-loop-unroll] [--no-body-optimizations] [--no-inline] "
              "[--lto] [--lto-source input.c] [--no-copy-selection] [--no-bank-specialization] "
              "[--long-return] [--long-calls symbols] [--ir] "
              "[--ir-dump[=zir|mir|all]] [--ir-verify] [--ir-stats]\n",
              stderr);
        return EXIT_FAILURE;
    }

    if (getenv("ZICC_IR_VERIFY") && !strcmp(getenv("ZICC_IR_VERIFY"), "1"))
        p->ir_verify = 1;

    for (i = 4; i < (unsigned)argc; ++i) {
        if (!strcmp(argv[i], "-I") && i + 1 < (unsigned)argc)
            include_directory = argv[++i];
        else if (!strcmp(argv[i], "-iquote") && i + 1 < (unsigned)argc) {
            if (quote_directory_count == sizeof quote_directories / sizeof quote_directories[0]) {
                fputs("zicc: too many -iquote directories\n", stderr);
                return EXIT_FAILURE;
            }

            quote_directories[quote_directory_count++] = argv[++i];
        } else if (!strcmp(argv[i], "--dependencies") && i + 1 < (unsigned)argc)
            dependency_path = argv[++i];
        else if (!strcmp(argv[i], "--long-calls") && i + 1 < (unsigned)argc)
            p->long_calls = argv[++i];
        else if (!strcmp(argv[i], "--binary64"))
            binary64_enabled = 1;
        else if (!strcmp(argv[i], "--large-rom-objects"))
            large_rom_objects = 1;
        else if (!strcmp(argv[i], "--sram-layout") && i + 1 < (unsigned)argc) {
            char extra;

            if (sscanf(argv[++i], "%u,%u,%u%c", &sram_first_bank, &sram_window_size, &sram_capacity,
                       &extra) != 3 ||
                sram_first_bank > 255 || (sram_window_size != 8192 && sram_window_size != 32768) ||
                sram_capacity < 2048 || sram_capacity > 524288 ||
                (sram_capacity & (sram_capacity - 1)) ||
                sram_first_bank + (sram_capacity - 1) / sram_window_size > 255) {
                fputs("invalid --sram-layout, expected BANK,WINDOW_BYTES,CAPACITY_BYTES\n", stderr);
                return EXIT_FAILURE;
            }
        } else if (!strcmp(argv[i], "--long-return"))
            p->long_return = 1;
        else if (!strcmp(argv[i], "--rom-default-rounding"))
            p->rom_default_rounding = 1;
        else if (!strcmp(argv[i], "--runtime-objects") && i + 1 < (unsigned)argc)
            p->runtime_objects = argv[++i];
        else if (!strcmp(argv[i], "--near-wram-objects") && i + 1 < (unsigned)argc)
            p->near_wram_objects = argv[++i];
        else if (argv[i][0] == '-' && argv[i][1] == 'O' && argv[i][2] >= '0' && argv[i][2] <= '4' &&
                 argv[i][3] == '\0')
            opt_level = argv[i][2] - '0';
        else if (!strcmp(argv[i], "--no-loop-unroll") || !strcmp(argv[i], "--loop-unroll=off"))
            loop_unroll_override = OPT_LOOP_UNROLL_OFF;
        else if (!strcmp(argv[i], "--loop-unroll=full"))
            loop_unroll_override = OPT_LOOP_UNROLL_FULL;
        else if (!strcmp(argv[i], "--loop-unroll") || !strcmp(argv[i], "--loop-unroll=all"))
            loop_unroll_override = OPT_LOOP_UNROLL_ALL;
        else if (!strcmp(argv[i], "--no-lut-synthesis") || !strcmp(argv[i], "--lut-synthesis=off"))
            lut_override = OPT_LUT_OFF;
        else if (!strcmp(argv[i], "--lut-synthesis=small"))
            lut_override = OPT_LUT_SMALL;
        else if (!strcmp(argv[i], "--lut-synthesis") || !strcmp(argv[i], "--lut-synthesis=all"))
            lut_override = OPT_LUT_ALL;
        else if (match_opt_toggle(argv[i], opt_overrides))
            continue;
        // Switches of retired legacy passes are still accepted so old scripts keep working
        else if (!strcmp(argv[i], "--no-dp-counters") || !strcmp(argv[i], "--no-register-cursors") ||
                 !strcmp(argv[i], "--no-region-homes") || !strcmp(argv[i], "--no-private-regions"))
            continue;
        else if (!strcmp(argv[i], "--c89-keywords"))
            p->c89_keywords = 1;
        else if (!strcmp(argv[i], "--lto"))
            p->source_lto = 1;
        else if (!strcmp(argv[i], "--lto-source") && i + 1 < (unsigned)argc) {
            lto_sources[lto_count++] = argv[++i];
            p->source_lto = 1;
        } else if (!strcmp(argv[i], "--ir")) {
            // Retain the spelling for build scripts written during the migration
        }
        else if (!strcmp(argv[i], "--ir-verify"))
            p->ir_verify = 1;
        else if (!strcmp(argv[i], "--ir-stats"))
            p->ir_stats = 1;
        else if (!strcmp(argv[i], "--ir-dump") || !strcmp(argv[i], "--ir-dump=all"))
            p->ir_dump = IR_DUMP_ALL;
        else if (!strcmp(argv[i], "--ir-dump=zir"))
            p->ir_dump = IR_DUMP_ZIR;
        else if (!strcmp(argv[i], "--ir-dump=mir"))
            p->ir_dump = IR_DUMP_MIR;
        else {
            fprintf(stderr, "unknown or incomplete option: %s\n", argv[i]);
            return EXIT_FAILURE;
        }
    }

    apply_opt_settings(p, opt_level, opt_overrides, loop_unroll_override, lut_override);

    if (opt_level >= 4 && lto_count > 1) {
        p->source_lto = 1;
    }

    p->binary64 = binary64_enabled;
    p->large_rom_objects = large_rom_objects;
    p->sram_first_bank = sram_first_bank;
    p->sram_window_size = sram_window_size;
    p->sram_capacity = sram_capacity;

    if (!include_directory)
        include_directory =
            default_include_directory(argv[0], packaged_include, sizeof packaged_include);

    // Set on every run, since batch jobs share this process
    preprocess_set_quote_directories(quote_directories, quote_directory_count);

    if (dependency_path) {
        dependencies = fopen(dependency_path, "wb");

        if (!dependencies) {
            perror(dependency_path);
            free(p);
            return EXIT_FAILURE;
        }

        batch_open_deps = dependencies;
    }

    if (p->source_lto) {
        Parser *options = p;

        for (i = 0; i < lto_count; ++i) {
            Parser *unit = allocate(sizeof *unit);

            *unit = *options;
            parser_detach_tables(unit);
            lto_parse(unit, lto_sources[i], include_directory, dependencies);
            lto_units[lto_units_count++] = unit;
        }

        if (diagnostic_errors) {
            if (dependencies) {
                fclose(dependencies);
                batch_open_deps = NULL;
            }

            free(options);

            for (i = 0; i < lto_units_count; ++i) {
                lto_free(lto_units[i]);
            }

            return EXIT_FAILURE;
        }

        p = lto_merge(options, lto_units, lto_units_count);
        free(options);

        if (diagnostic_errors) {
            if (dependencies) {
                fclose(dependencies);
                batch_open_deps = NULL;
            }

            lto_free(p);

            for (i = 0; i < lto_units_count; ++i) {
                lto_free(lto_units[i]);
            }

            return EXIT_FAILURE;
        }
    } else {
        lto_parse(p, argv[1], include_directory, dependencies);

        if (diagnostic_errors) {
            if (dependencies) {
                fclose(dependencies);
                batch_open_deps = NULL;
            }

            lto_free(p);
            return EXIT_FAILURE;
        }
    }

    if (dependencies) {
        failed = ferror(dependencies);

        if (fclose(dependencies))
            failed = 1;

        batch_open_deps = NULL;

        if (failed) {
            fprintf(stderr, "%s: dependency write failed\n", dependency_path);
            lto_free(p);

            for (i = 0; i < lto_units_count; ++i) {
                lto_free(lto_units[i]);
            }

            return EXIT_FAILURE;
        }
    }

    out = fopen(argv[3], "wb");

    if (!out) {
        perror(argv[3]);
        lto_free(p);

        for (i = 0; i < lto_units_count; ++i) {
            lto_free(lto_units[i]);
        }

        return EXIT_FAILURE;
    }

    batch_open_out = out;

    fprintf(out, "; Generated by zicc\n; Source: %s\n", argv[1]);

    if (p->source_lto)
        for (i = 0; i < lto_units_count; ++i) {
            unsigned j;
            fprintf(out, "; Source LTO unit: %s\n", lto_sources[i]);

            for (j = 0; j < lto_units[i]->path_count; ++j) {
                fprintf(out, "; Source LTO dependency: %s\n", lto_units[i]->paths[j]);
            }
        }

    {
        EmbeddedRange *range;

        for (range = p->embeds; range; range = range->next) {
            fprintf(out, "; Embedded resource: %s\n", range->resource);
        }
    }

    /* The ROM builder proves the initial mode and runtime closure. A unit
     * with an interrupt entry or inline assembly cannot use that assumption. */
    if (p->rom_default_rounding) {
        Function *f;

        if (find_symbol(p, "$basic_asm"))
            p->rom_default_rounding = 0;

        for (f = p->functions; f && p->rom_default_rounding; f = f->next) {
            if (f->symbol->interrupt || body_asm_statements(f->body))
                p->rom_default_rounding = 0;
        }
    }

    emit_program(out, p);
    failed = ferror(out);

    if (fclose(out))
        failed = 1;

    batch_open_out = NULL;
    lto_free(p);

    for (i = 0; i < lto_units_count; ++i) {
        lto_free(lto_units[i]);
    }

    if (failed) {
        fprintf(stderr, "%s: output write failed\n", argv[3]);
        return EXIT_FAILURE;
    }

    return EXIT_SUCCESS;
}

static int compile_one(int argc, char **argv)
{
    // Every --lto-source takes one argument, so argc bounds the number of units
    const char **lto_sources = allocate(((size_t)argc + 1) * sizeof *lto_sources);
    Parser **lto_units = allocate(((size_t)argc + 1) * sizeof *lto_units);
    int result = compile_units(argc, argv, lto_sources, lto_units);

    free(lto_sources);
    free(lto_units);
    return result;
}

static char *read_line_alloc(FILE *in)
{
    size_t cap = 256;
    size_t len = 0;
    char *buf = malloc(cap);
    int ch;

    if (!buf)
        return NULL;

    while ((ch = fgetc(in)) != EOF) {
        if (ch == '\r')
            continue;

        if (ch == '\n')
            break;

        if (len + 1 >= cap) {
            char *grown;

            cap *= 2;
            grown = realloc(buf, cap);

            if (!grown) {
                free(buf);
                return NULL;
            }

            buf = grown;
        }

        buf[len++] = (char)ch;
    }

    if (ch == EOF && len == 0) {
        free(buf);
        return NULL;
    }

    buf[len] = '\0';
    return buf;
}

static int run_batch_job(int argc, char **argv)
{
    int rc;

    reset_compiler_state();
    batch_abort_active = 1;
    preprocess_set_error_handler(batch_abort_now);

    if (setjmp(batch_abort_env) == 0) {
        rc = compile_one(argc, argv);
    } else {
        if (batch_open_deps) {
            fclose(batch_open_deps);
            batch_open_deps = NULL;
        }

        if (batch_open_out) {
            fclose(batch_open_out);
            batch_open_out = NULL;
        }

        rc = EXIT_FAILURE;
    }

    batch_abort_active = 0;
    preprocess_set_error_handler(NULL);
    return rc;
}

static int run_worker_stream(FILE *in, char *exe_path, int emit_protocol)
{
    char *line;

    while ((line = read_line_alloc(in)) != NULL) {
        if (line[0] == '\0') {
            free(line);
            continue;
        }

        if (!strcmp(line, "QUIT")) {
            free(line);
            return EXIT_SUCCESS;
        }

        if (!strncmp(line, "CWD ", 4)) {
            int chdir_rc = ZICC_CHDIR(line + 4);

            free(line);

            if (chdir_rc != 0) {
                fputs("zicc: failed to change working directory\n", stderr);

                if (emit_protocol) {
                    fflush(stderr);
                    fputs("<<ZICC_JOB_DONE>>\n", stderr);
                    fflush(stderr);
                    fputs("ERR 1\n", stdout);
                    fflush(stdout);
                }

                // Exit so any queued JOB in the pipe is not executed in the wrong directory
                return EXIT_FAILURE;
            }

            continue;
        }

        if (!strncmp(line, "JOB ", 4)) {
            unsigned long count = strtoul(line + 4, NULL, 10);
            char **job_argv;
            unsigned long idx;
            int rc;

            free(line);

            // A sanity bound against a corrupt request, far above any real command line
            if (count == 0 || count > (1ul << 20)) {
                fputs("zicc: invalid batch job argument count\n", stderr);
                return EXIT_FAILURE;
            }

            job_argv = allocate((size_t)(count + 2) * sizeof *job_argv);
            job_argv[0] = exe_path;

            for (idx = 0; idx < count; ++idx) {
                job_argv[idx + 1] = read_line_alloc(in);

                if (!job_argv[idx + 1]) {
                    unsigned long k;

                    for (k = 0; k < idx; ++k) {
                        free(job_argv[k + 1]);
                    }

                    free(job_argv);
                    return EXIT_FAILURE;
                }
            }

            job_argv[count + 1] = NULL;
            rc = run_batch_job((int)(count + 1), job_argv);

            for (idx = 0; idx < count; ++idx) {
                free(job_argv[idx + 1]);
            }

            free(job_argv);

            if (emit_protocol) {
                fflush(stderr);
                fputs("<<ZICC_JOB_DONE>>\n", stderr);
                fflush(stderr);
                fprintf(stdout, "%s %d\n", rc == EXIT_SUCCESS ? "OK" : "ERR", rc);
                fflush(stdout);
            } else if (rc != EXIT_SUCCESS) {
                return EXIT_FAILURE;
            }

            continue;
        }

        fprintf(stderr, "zicc: unknown worker command: %s\n", line);
        free(line);
        return EXIT_FAILURE;
    }

    return EXIT_SUCCESS;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--worker"))
        return run_worker_stream(stdin, argv[0], 1);

    if (argc == 3 && !strcmp(argv[1], "--batch")) {
        FILE *manifest = fopen(argv[2], "rb");
        int rc;

        if (!manifest) {
            perror(argv[2]);
            return EXIT_FAILURE;
        }

        rc = run_worker_stream(manifest, argv[0], 0);
        fclose(manifest);
        return rc;
    }

    reset_compiler_state();
    return compile_one(argc, argv);
}
