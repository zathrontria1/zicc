/* Word-expression selection. Plans describe arithmetic, never source names */
#include "../headers/word_scale.h"

typedef struct {
    Expr *base;
    Type type;
    int scratch;
} WordScaleEmission;

enum { WORD_NONE, WORD_IMMEDIATE, WORD_MEMORY, WORD_X, WORD_SECOND, WORD_TEMP, WORD_ACCUMULATOR };

typedef struct {
    int kind;
    unsigned value;
    Expr *expression;
} WordOperand;

typedef struct {
    const char *op;
    WordOperand operand;
    int carry_clear;
} WordInstruction;

typedef struct {
    WordInstruction instructions[128];
    unsigned count, slots, second_left;
    Symbol *first, *second;
    int failed, leaf, a_second, second_slot;
} WordPlan;

static unsigned expression_references(Expr *e, Symbol *v);

static int word_integer(Type t)
{
    return t.base == TY_INT && !t.pointers && !t.array;
}

typedef struct {
    WordPlan *plan;
    WordOperand base;
} WordScalePlan;

static Expr *word_bits(Expr *e);
