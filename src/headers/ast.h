#ifndef ZICC_AST_H
#define ZICC_AST_H

#include <stddef.h>
#include <stdint.h>
#include "preprocess.h"

enum {
    TOK_EOF = 256,
    TOK_NAME,
    TOK_NUMBER,
    TOK_STRING,
    TOK_INT,
    TOK_VOID,
    TOK_CHAR,
    TOK_BOOL,
    TOK_CONST,
    TOK_STRUCT,
    TOK_TYPEDEF,
    TOK_EXTERN,
    TOK_WHILE,
    TOK_RETURN,
    TOK_ELLIPSIS,
    TOK_FLOAT,
    TOK_DOUBLE,
    TOK_LONG,
    TOK_UNSIGNED,
    TOK_SIGNED,
    TOK_SHORT,
    TOK_STATIC,
    TOK_DPAGE,
    TOK_IF,
    TOK_ELSE,
    TOK_SIZEOF,
    TOK_INC,
    TOK_DEC,
    TOK_EQ,
    TOK_NE,
    TOK_LE,
    TOK_GE,
    TOK_LAND,
    TOK_LOR,
    TOK_SHL,
    TOK_SHR,
    TOK_ADDEQ,
    TOK_SUBEQ,
    TOK_MULEQ,
    TOK_DIVEQ,
    TOK_MODEQ,
    TOK_ANDEQ,
    TOK_OREQ,
    TOK_XOREQ,
    TOK_SHLEQ,
    TOK_SHREQ,
    TOK_BREAK,
    TOK_CONTINUE,
    TOK_FOR,
    TOK_DO,
    TOK_ARROW,
    TOK_INTERRUPT,
    TOK_ENUM,
    TOK_UNION,
    TOK_REGISTER,
    TOK_AUTO,
    TOK_GOTO,
    TOK_SWITCH,
    TOK_CASE,
    TOK_DEFAULT,
    TOK_FAR,
    TOK_VOLATILE,
    TOK_LORAM,
    TOK_INLINE,
    TOK_FORCEINLINE,
    TOK_NOINLINE,
    TOK_ATTRIBUTE,
    TOK_HIRAM,
    TOK_XBANKRAM,
    TOK_SRAM,
    TOK_PACKED
};

enum { INT_NONE, INT_NMI, INT_IRQ, INT_BRK, INT_COP };

enum { WRAM_NONE, WRAM_HIRAM, WRAM_XBANK, WRAM_LORAM, WRAM_SRAM_FIRST };

enum { MAX_WRAM_OBJECT = 0x1fe00, MAX_ROM_OBJECT = 0x400000 };

// The compiler uses TY_STRUCT for both structs and unions
typedef enum {
    TY_INT,
    TY_VOID,
    TY_CHAR,
    TY_STRUCT,
    TY_LONG,
    TY_FLOAT,
    TY_FUNCTION,
    TY_LONGLONG,
    TY_DOUBLE
} BaseType;

typedef struct Structure Structure;
typedef struct Type Type;
typedef struct FunctionType FunctionType;

// far_pointers tracks which pointer levels can reach other banks
struct Type {
    BaseType base;
    unsigned pointers, tag, array;
    int constant, is_unsigned, is_volatile;
    unsigned pointer_constants, pointer_volatiles, far_pointers;
    int banked;
    Structure *structure;
    unsigned enum_tag;
    Type *element;
    int is_bool, is_short, is_plain_char;
    unsigned bit_field_width;
    FunctionType *signature;
};

struct FunctionType {
    Type result;
    int count, variadic;
    char (*names)[64];
    Type parameters[];
};

typedef struct Member Member;

struct Member {
    char name[64];
    Type type;
    unsigned offset, bit_width, bit_shift;
    Member *next;
};

struct Structure {
    char name[64];
    unsigned size, complete, defining, owner, scope, active, is_enum, is_union;
    unsigned packed; // __packed: no padding, odd sizes allowed, byte alignment
    Member *members;
};

typedef struct {
    const char *path;
    int line, column;
} Location;

typedef struct {
    int kind;
    Location location;
    uint32_t number, number_high;
    Type number_type;
    char name[64];
    unsigned char *bytes; // string literal bytes, kept in the parser's token buffer
    size_t length;
} Token;

typedef struct Symbol Symbol;
typedef struct Relocation Relocation;

struct Relocation {
    unsigned offset, size;
    int32_t addend;
    Symbol *symbol;
    struct String *string;
    int far_value;     // a 24-bit far address rather than a 16-bit near one
    int integer_value; // an integer made from the address, not a pointer
    unsigned shift;    // integer_value: bits shifted off the address
    unsigned keep;     // integer_value: low bytes kept after the shift, the rest read as zero
    Relocation *next;
};

enum {
    MAX_PARAMETERS = 127,
    MAX_ARGUMENTS = 256,
    MAX_STRING_BYTES = 65535, // one string literal, even after joining, must fit in one ROM bank
    STACK_BYTES = 1024,
    MAX_RETURN_ADDRESS_BYTES = 3
};

struct Symbol {
    char name[64], asm_name[128];
    Type type;
    int function, param_count, variadic, defined, used, external, dpage, internal, loram;
    int old_style, copy_temporary, placement_used, runtime_ram, block_linkage, implicit_library;
    int interrupt, called, zero_arguments_inert, address_taken, adapter_used;
    int inline_hint, always_inline, noinline, noclone, inline_external;
    int inline_instances, inline_omit;
    int enumerator;
    uint32_t enum_value;
    unsigned owner, scope, offset;
    int active;
    unsigned char *initializer;
    Relocation *relocations;
    Symbol *storage;
    int embedded, near_nowrap, wram, wram_near;

    // Parameter types and names live on the heap, sized to what was stored
    // Copy symbols with symbol_copy so each copy owns its own arrays
    Type *params;
    char (*param_names)[64];
    unsigned param_capacity;

    // Number of this symbol inside the function the AST passes are working on
    // Only valid while body_serial matches the passes' current numbering
    unsigned body_slot, body_serial;
    unsigned name_next; // previous symbol (index + 1) in the same name-hash bucket, 0 at the end
    unsigned owner_next; // previous symbol (index + 1) owned by the same function, 0 at the end
};

typedef struct {
    char name[64];
    Type type;
    unsigned owner, scope, active;
} Alias;

typedef struct String String;

struct String {
    unsigned id;
    size_t size;
    unsigned char *bytes;
    int used;
    String *next;
};

typedef enum {
    EX_INT,
    EX_STRING,
    EX_OBJECT,
    EX_ADDRESS,
    EX_CALL,
    EX_DEREF,
    EX_CAST,
    EX_UNARY,
    EX_BINARY,
    EX_ASSIGN,
    EX_POST,
    EX_PRE,
    EX_CHOOSE,
    EX_MEMBER,
    EX_COMMA,
    EX_VA_START,
    EX_RESULT_ADDR,
    EX_BITFIELD
} ExprKind;

typedef struct Expr Expr;

typedef struct {
    unsigned zero, one;
    int32_t min, max;
    int valid;
} KnownValue;

struct Expr {
    ExprKind kind;
    Type type;
    Location location;
    uint32_t value, value_high;
    int op;
    Symbol *symbol;
    String *string;
    Expr **args; // heap array, only call nodes have one
    unsigned arg_count, arg_capacity;
    Expr *left, *right, *third;
    KnownValue known, range;
    int known_no_conversion, known_nonnull, error_reported;
    uint16_t inline_weight;
    uint8_t inline_in_zir;
};

typedef enum {
    ST_BLOCK,
    ST_EMPTY,
    ST_WHILE,
    ST_RETURN,
    ST_EXPR,
    ST_IF,
    ST_BREAK,
    ST_CONTINUE,
    ST_FOR,
    ST_DO,
    ST_SWITCH,
    ST_CASE,
    ST_GOTO,
    ST_LABEL
} StatementKind;

typedef struct Statement Statement;

struct Statement {
    StatementKind kind;
    Location location;
    unsigned id;
    Expr *expression, *step;
    Statement *body, *next, *alternate, *initial;
    Statement *cases, *case_next; // non-owning switch label index
    uint32_t case_value, case_value_high;
    unsigned case_label;
    int is_default;
    unsigned jump_label;
};

typedef struct JumpLabel JumpLabel;

struct JumpLabel {
    char name[64];
    Location location;
    unsigned id;
    int defined;
    JumpLabel *next;
};

typedef struct Function Function;
typedef struct IrPrivateArgument IrPrivateArgument;

enum { INLINE_MAX_DEPTH = 8, INLINE_MAX_GROWTH = 4096 };
enum { INLINE_ZIR_AUTOMATIC = 1, INLINE_ZIR_FORCED };

typedef struct {
    uint8_t active;
    uint8_t count;
    uint8_t source_index[MAX_PARAMETERS];
} IrPrivateAbi;

struct Function {
    Symbol *symbol;
    Statement *body;
    unsigned id, slots, frame, jump_label_count;
    int uses_varargs, aggregate_abi, uses_bitfields, uses_wide, ipa_internal;
    KnownValue ipa_known[16];
    unsigned char ipa_known_valid[16];
    unsigned char ipa_pure_const;
    uint8_t ipa_discardable;
    uint8_t has_bank_entries;
    uint64_t ipa_const_ret;
    IrPrivateArgument *private_arguments;
    IrPrivateAbi private_abi;
    JumpLabel *jump_labels;
    Function *next;
};

enum {
    IR_DUMP_NONE = 0,
    IR_DUMP_ZIR = 1,
    IR_DUMP_MIR = 2,
    IR_DUMP_ALL = 3
};

enum {
    OPT_LOOP_UNROLL_OFF = 0,
    OPT_LOOP_UNROLL_FULL = 1,
    OPT_LOOP_UNROLL_ALL = 2
};

enum {
    OPT_LUT_OFF = 0,
    OPT_LUT_SMALL = 1,
    OPT_LUT_ALL = 2
};

typedef struct {
    EmbeddedRange *embeds;
    const char *path;
    char *source;
    size_t position;
    int line, column;
    unsigned next_id;
    Token token;
    unsigned *symbol_buckets; // name hash -> newest symbol index + 1, chained through name_next
    unsigned symbol_bucket_mask, symbols_indexed;
    unsigned *owner_heads; // function id -> newest owned symbol index + 1, chained through owner_next
    unsigned owner_head_count, owners_indexed;
    unsigned char *token_text; // grows to hold the longest string literal seen
    size_t token_text_capacity;

    // Growable tables whose entries never move, because code keeps pointers into them
    // Grow them with parser_new_symbol_slot, parser_new_alias and parser_new_tag
    Symbol *symbols;
    unsigned symbol_count, symbol_capacity;
    Alias *aliases;
    unsigned alias_count, alias_capacity;
    Structure *tags;
    unsigned tag_count, tag_capacity;

    char **paths;
    unsigned path_count, path_capacity;
    String *strings, **string_tail;
    unsigned string_count;
    Function *functions, **function_tail, *current;
    unsigned function_count, scope, loop_depth, parse_depth;
    Statement *current_switch;
    char unit[64];
    int opt_level; // 0..4 optimization preset (default 3)
    int loop_unroll_mode; // OPT_LOOP_UNROLL_*
    int lut_synthesis_mode; // OPT_LUT_*
    int no_strength_reduction;
    int no_indexed_dpage;
    int no_direct_dpage;
    int no_indexed_operands;
    int no_loop_index_retention;
    int no_known_values;
    int no_byte_shuffles, no_store_fusion;
    int no_value_reuse;
    int no_branch_relaxation;
    int no_divmod_reuse;
    int no_register_loops;
    int no_dp_homes;
    int no_stack_frames;
    int no_line_passes;
    int rom_default_rounding;
    int no_dp_summaries;
    int no_index_elimination;
    int no_loop_unroll;
    int no_body_optimizations;
    int no_inline, c89_keywords;
    int source_lto;
    int no_copy_selection;
    int no_bank_specialization;
    int long_return;
    const char *long_calls;
    const char *runtime_objects;
    const char *near_wram_objects;
    int ir_dump; // bitmask of IR_DUMP_ZIR / IR_DUMP_MIR
    int ir_verify; // run ZIR and MIR verifiers after every pass
    int ir_stats; // print per-function ZIR/MIR statistics to stderr
    int binary64; // mirror of binary64_enabled for standalone IR units
    int large_rom_objects; // mirror of large_rom_objects for standalone IR units
    unsigned sram_first_bank, sram_window_size, sram_capacity;
} Parser;

// Read-only AST type query helpers usable by standalone src/ir/ translation units
static inline unsigned ast_pointer_bit(unsigned depth)
{
    return depth < 32 ? 1u << depth : 0;
}

static inline int ast_far_pointer(Type t)
{
    return t.pointers && (t.far_pointers & ast_pointer_bit(t.pointers)) != 0;
}

static inline Type ast_array_element(Type t)
{
    if (t.element) {
        return *t.element;
    }

    t.array = 0;
    return t;
}

static inline int ast_function_type(Type t)
{
    return t.base == TY_FUNCTION && !t.pointers && !t.array;
}

static inline int ast_function_pointer(Type t)
{
    return t.base == TY_FUNCTION && t.pointers == 1 && !t.element && !t.array;
}

static inline int ast_structure_object(Type t)
{
    return t.base == TY_STRUCT && !t.pointers;
}

static inline int ast_object_constant(Type t)
{
    return t.pointers ? (t.pointer_constants & ast_pointer_bit(t.pointers)) != 0 : t.constant;
}

static inline int ast_object_volatile(Type t)
{
    return t.pointers ? (t.pointer_volatiles & ast_pointer_bit(t.pointers)) != 0 : t.is_volatile;
}

static inline int ast_volatile_type(Type t)
{
    if (ast_object_volatile(t)) {
        return 1;
    }

    if (t.array) {
        return ast_volatile_type(ast_array_element(t));
    }

    if (ast_structure_object(t) && t.structure) {
        for (Member *m = t.structure->members; m; m = m->next) {
            if (ast_volatile_type(m->type)) {
                return 1;
            }
        }
    }

    return 0;
}

static inline Type ast_pointed_type(Type t)
{
    int banked = ast_far_pointer(t);

    if (t.element) {
        t = *t.element;
        t.banked = banked;
        return t;
    }

    t.pointer_constants &= ~ast_pointer_bit(t.pointers);
    t.pointer_volatiles &= ~ast_pointer_bit(t.pointers);
    t.far_pointers &= ~ast_pointer_bit(t.pointers);
    --t.pointers;
    t.banked = banked;
    return t;
}

static inline unsigned ast_extent_limit(const Parser *p)
{
    if (p && p->large_rom_objects) {
        return MAX_ROM_OBJECT;
    }

    if (p && p->sram_capacity > MAX_WRAM_OBJECT) {
        return p->sram_capacity;
    }

    return MAX_WRAM_OBJECT;
}

static inline unsigned ast_type_width(const Parser *p, Type t)
{
    unsigned count = t.array ? t.array : 1;
    unsigned bytes = 0;
    unsigned limit = ast_extent_limit(p);

    if (t.array == ~0u) {
        return 0;
    }

    if (t.array && t.element) {
        bytes = ast_type_width(p, *t.element);
    } else {
        t.array = 0;

        if (t.pointers) {
            bytes = ast_far_pointer(t) ? 4 : 2;
        } else if (t.base == TY_STRUCT) {
            bytes = (t.structure && t.structure->complete) ? t.structure->size : 0;
        } else if (t.base == TY_CHAR) {
            bytes = 1;
        } else if (t.base == TY_INT) {
            bytes = 2;
        } else if (t.base == TY_LONG || t.base == TY_FLOAT) {
            bytes = 4;
        } else if (t.base == TY_LONGLONG || t.base == TY_DOUBLE) {
            bytes = 8;
        } else {
            bytes = 0;
        }
    }

    if (bytes && count > limit / bytes) {
        return limit + 1u;
    }

    return count * bytes;
}

static inline unsigned ast_type_alignment(Type t)
{
    if (t.array && t.element) {
        return ast_type_alignment(*t.element);
    }

    if (!t.pointers && t.base == TY_CHAR) {
        return 1;
    }

    if (!t.pointers && t.base == TY_STRUCT && t.structure && t.structure->packed) {
        return 1;
    }

    return 2;
}

static inline unsigned ast_value_width(const Parser *p, Type t)
{
    if (t.array) {
        return t.banked ? 4 : 2;
    }

    if (ast_function_type(t)) {
        return 4;
    }

    return ast_type_width(p, t);
}

static inline unsigned ast_reg_width(const Parser *p, Type t)
{
    unsigned w = ast_value_width(p, t);

    if (!t.pointers && !t.array && (t.base == TY_LONGLONG || t.base == TY_DOUBLE)) {
        return 8;
    }

    return w > 2 ? 4 : 2;
}

static inline int ast_register_parameter(const Parser *p, unsigned index, Type t)
{
    if (index >= 2) {
        return 0;
    }

    if (!t.array && ast_structure_object(t)) {
        return 0;
    }

    return ast_reg_width(p, t) == 2;
}

#endif
