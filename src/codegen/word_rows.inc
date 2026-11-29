/* Keep the two bases for a straight-line run of far word loads and near
 * merges. A split row may also assign a second word from the same load. */
typedef struct {
    Expr *statements[3];
    unsigned count, source, destination[2];
} WordRow;

typedef struct {
    WordRow rows[8];
    Statement *last;
    Symbol *source, *destination, *temp;
    unsigned count, max;
} WordRowPlan;

/* Validate or emit an A16 expression with exactly one leaf */
typedef enum { ROW_CHECK, ROW_FAST, ROW_WRAP } RowEmission;

static const char *const row_wrap_cursor[] = {"$00", "__arith_rhs"};

typedef struct {
    Statement *item;
    WordRowPlan plan;
    unsigned group;
} WordRowCase;

static KnownValue known_type(Type t);
static KnownValue known_constant(uint32_t n, Type t);
static KnownValue known_cast(KnownValue v, Type t);
static KnownValue known_binary(int op, KnownValue a, KnownValue b, Type t);
