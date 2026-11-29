#include "ir_backend.h"

#define PERIODIC_EXPR_LIMIT 48u
#define PERIODIC_ROM_BUDGET 128u

typedef struct {
    IrValId value;
    IrOp op;
    IrType type;
    IrCmpPred pred;
    uint16_t literal;
    uint16_t mask;
    uint8_t args[3];
    uint8_t uses;
    uint8_t local;
} PeriodicValue;

typedef struct {
    const IrFunc *func;
    const IrBlock *first;
    IrValId input;
    PeriodicValue values[PERIODIC_EXPR_LIMIT];
    unsigned count;
    unsigned work;
    unsigned input_uses;
} PeriodicExpr;

static int periodic_type(IrType type)
{
    return type == IR_I8 || type == IR_U8 || type == IR_I16 || type == IR_U16;
}

static PeriodicValue *periodic_add_value(PeriodicExpr *expr, IrValId value, IrOp op, int local)
{
    PeriodicValue *entry;

    if (expr->count == PERIODIC_EXPR_LIMIT) {
        return NULL;
    }

    entry = &expr->values[expr->count++];
    entry->value = value;
    entry->op = op;
    entry->type = expr->func->values[value].type;
    entry->mask = (uint16_t)((1u << ir_type_bits(entry->type)) - 1u);
    entry->local = (uint8_t)local;
    return entry;
}

static int periodic_operand(PeriodicExpr *expr, IrValId value)
{
    const IrValue *def = &expr->func->values[value];
    PeriodicValue *entry;

    for (unsigned i = 1u; i < expr->count; ++i) {
        entry = &expr->values[i];

        if (entry->value == value) {
            ++entry->uses;
            return (int)i;
        }
    }

    if (def->def_inst && def->def_inst->op == IR_CONST && periodic_type(def->type) &&
        def->def_block != expr->first->id &&
        ir_block_dominates(expr->func, def->def_block, expr->first->id)) {
        entry = periodic_add_value(expr, value, IR_CONST, 0);

        if (!entry) {
            return -1;
        }

        entry->literal = (uint16_t)def->def_inst->u.imm.u64;
        return (int)expr->count - 1;
    }

    if (!periodic_type(def->type) ||
        (def->def_block == expr->first->id && !def->is_param) ||
        !ir_block_dominates(expr->func, def->def_block, expr->first->id) ||
        (expr->input && expr->input != value)) {
        return -1;
    }

    expr->input = value;
    ++expr->input_uses;
    return 0;
}

static int periodic_collect(PeriodicExpr *expr, const IrInst *inst)
{
    uint8_t args[3] = {0};
    PeriodicValue *entry;

    if (inst->op == IR_INLINE_MARK) {
        return 1;
    }

    if (!periodic_type(inst->type) && inst->type != IR_I1) {
        return 0;
    }

    if (inst->op == IR_SHL || inst->op == IR_LSHR) {
        const IrInst *amount = expr->func->values[inst->ops[1]].def_inst;

        if (!amount || amount->op != IR_CONST || amount->u.imm.u64 >= ir_type_bits(inst->type)) {
            return 0;
        }
    }

    switch (inst->op) {
    case IR_ADD:
    case IR_SUB:
    case IR_AND:
    case IR_OR:
    case IR_XOR:
    case IR_SHL:
    case IR_LSHR:
    case IR_CMP:
    case IR_SELECT:
    case IR_BOOL:
    case IR_TRUNC:
    case IR_ZEXT:
        ++expr->work;
        break;
    case IR_CONST:
        break;
    default:
        return 0;
    }

    for (unsigned i = 0; i < inst->op_count; ++i) {
        int arg = periodic_operand(expr, inst->ops[i]);

        if (arg < 0) {
            return 0;
        }

        args[i] = (uint8_t)arg;
    }

    entry = periodic_add_value(expr, inst->result, inst->op, 1);

    if (!entry) {
        return 0;
    }

    for (unsigned i = 0; i < inst->op_count; ++i) {
        entry->args[i] = args[i];
    }

    if (inst->op == IR_CONST) {
        entry->literal = (uint16_t)inst->u.imm.u64;
    } else if (inst->op == IR_CMP) {
        entry->pred = inst->u.cmp.pred;
        entry->type = expr->func->values[inst->ops[0]].type;
    }

    return 1;
}

// Both arms must be pure and meet at a join that nobody else can enter
static IrBlock *periodic_diamond(PeriodicExpr *expr, const IrBlock *block, const IrInst *branch)
{
    IrBlockId targets[2] = {branch->u.cond_br.true_target, branch->u.cond_br.false_target};
    IrBlock *join = NULL;
    PeriodicValue *select;
    int cond = periodic_operand(expr, branch->ops[0]);
    int args[2];

    if (cond < 0 || targets[0] == targets[1] ||
        branch->u.cond_br.true_args.count || branch->u.cond_br.false_args.count) {
        return NULL;
    }

    for (unsigned side = 0; side < 2u; ++side) {
        IrBlock *arm = expr->func->blocks[targets[side]];
        const IrInst *jump = arm->last;

        if (arm->pred_count != 1u || arm->param_count || !jump || jump->op != IR_BR ||
            jump->u.br.args.count != 1u) {
            return NULL;
        }

        if (!join) {
            join = expr->func->blocks[jump->u.br.target];
        }

        if (jump->u.br.target != join->id || join->pred_count != 2u || join->param_count != 1u ||
            ir_block_dominates(expr->func, join->id, block->id)) {
            return NULL;
        }

        for (const IrInst *inst = arm->first; inst != jump; inst = inst->next) {
            if (!periodic_collect(expr, inst)) {
                return NULL;
            }
        }

        args[side] = periodic_operand(expr, jump->u.br.args.items[0]);

        if (args[side] < 0) {
            return NULL;
        }
    }

    if (!periodic_type(expr->func->values[join->params[0]].type)) {
        return NULL;
    }

    select = periodic_add_value(expr, join->params[0], IR_SELECT, 1);

    if (!select) {
        return NULL;
    }

    select->args[0] = (uint8_t)cond;
    select->args[1] = (uint8_t)args[0];
    select->args[2] = (uint8_t)args[1];
    return join;
}

static uint16_t periodic_eval(const PeriodicExpr *expr, uint16_t input, unsigned output)
{
    uint16_t values[PERIODIC_EXPR_LIMIT] = {input};

    for (unsigned i = 1u; i < expr->count; ++i) {
        const PeriodicValue *entry = &expr->values[i];
        uint32_t a = values[entry->args[0]];
        uint32_t b = values[entry->args[1]];
        uint32_t result;

        switch (entry->op) {
        case IR_CONST:
            result = entry->literal;
            break;
        case IR_ADD:
            result = a + b;
            break;
        case IR_SUB:
            result = a - b;
            break;
        case IR_AND:
            result = a & b;
            break;
        case IR_OR:
            result = a | b;
            break;
        case IR_XOR:
            result = a ^ b;
            break;
        case IR_SHL:
            result = a << b;
            break;
        case IR_LSHR:
            result = a >> b;
            break;
        case IR_ZEXT:
        case IR_TRUNC:
            result = a;
            break;
        case IR_BOOL:
            result = a != 0u;
            break;
        case IR_CMP:
            result = (uint32_t)ir_compare_constants(entry->pred, entry->type, a, b);
            break;
        case IR_SELECT:
            result = a ? b : values[entry->args[2]];
            break;
        default:
            return 0;
        }

        values[i] = (uint16_t)(result & entry->mask);
    }

    return values[output];
}

static unsigned periodic_build_table(const PeriodicExpr *expr, unsigned output, unsigned width, uint8_t *bytes)
{
    uint16_t values[PERIODIC_ROM_BUDGET];
    unsigned capacity = PERIODIC_ROM_BUDGET / width;
    unsigned domain = 1u << ir_type_bits(expr->func->values[expr->input].type);

    for (unsigned i = 0; i < capacity; ++i) {
        values[i] = periodic_eval(expr, (uint16_t)i, output);
    }

    // Include every high-bit combination, even if the current loop only reaches a few
    for (unsigned i = capacity; i < domain; ++i) {
        if (periodic_eval(expr, (uint16_t)i, output) != values[i & (capacity - 1u)]) {
            return 0;
        }
    }

    for (unsigned period = 2u; period <= capacity; period *= 2u) {
        unsigned i;

        for (i = period; i < capacity && values[i] == values[i & (period - 1u)]; ++i) {
        }

        if (i != capacity) {
            continue;
        }

        for (i = 0; i < period; ++i) {
            bytes[i * width] = (uint8_t)values[i];

            if (width == 2u) {
                bytes[i * width + 1u] = (uint8_t)(values[i] >> 8);
            }
        }

        return period;
    }

    return 0;
}

// A pointer advancing to a fixed end gives the number of table entries read
static unsigned periodic_trip_count(const IrFunc *f, const IrBlock *head, const IrInst *store,
                                    const IrInst *entry, const IrInst *back)
{
    const IrValue *cursor = &f->values[store->ops[0]];
    const IrInst *test = f->values[back->ops[0]].def_inst;
    const IrInst *start, *end, *step;
    IrValId advanced;
    int64_t length;

    if (!cursor->is_param || cursor->def_block != head->id || cursor->type != IR_PTR16 ||
        !test || test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE) {
        return 0;
    }

    advanced = back->u.cond_br.true_args.items[cursor->def_param_index];
    step = f->values[advanced].def_inst;
    start = f->values[entry->u.br.args.items[cursor->def_param_index]].def_inst;
    end = f->values[test->ops[test->ops[0] == advanced ? 1u : 0u]].def_inst;

    if ((test->ops[0] != advanced && test->ops[1] != advanced) ||
        !step || step->op != IR_PTR_ADD || step->op_count != 1u ||
        step->ops[0] != cursor->id || step->u.ptr_add.imm_offset <= 0 ||
        !start || !end || start->op != IR_SYM_ADDR || end->op != IR_SYM_ADDR ||
        !start->u.sym.sym || start->u.sym.sym != end->u.sym.sym) {
        return 0;
    }

    length = (int64_t)end->u.sym.offset - start->u.sym.offset;

    if (length <= 0 || length > INT16_MAX || length % step->u.ptr_add.imm_offset) {
        return 0;
    }

    return (unsigned)(length / step->u.ptr_add.imm_offset);
}

// Repeat the table's prefix so a bounded run can walk straight through a period boundary
static unsigned linearize_periodic_index(IrFunc *f, const PeriodicExpr *expr, IrBlock *latch,
                                         const IrInst *store, unsigned entries, unsigned width)
{
    const IrBlock *head = expr->first;
    const IrValue *index = &f->values[expr->input];
    IrInst *back = latch->last;
    IrBlock *pre;
    IrInst *entry, *step, *mask, *stride, *start;
    const IrInst *increment;
    IrType type = index->type;
    uint32_t lane = index->def_param_index;
    unsigned trips;

    if (!index->is_param || index->def_block != head->id || ir_type_bits(type) != 16u ||
        index->use_count != expr->input_uses + 1u || head->pred_count != 2u ||
        !back || back->op != IR_COND_BR || back->u.cond_br.true_target != head->id ||
        back->u.cond_br.false_target == head->id) {
        return 0;
    }

    pre = f->blocks[head->preds[head->preds[0] == latch->id ? 1u : 0u]];
    entry = pre->last;
    step = f->values[back->u.cond_br.true_args.items[lane]].def_inst;
    increment = step && step->op == IR_ADD ? f->values[step->ops[1]].def_inst : NULL;

    if (pre->loop_depth >= head->loop_depth || !entry || entry->op != IR_BR || entry->u.br.target != head->id ||
        !increment || increment->op != IR_CONST || increment->u.imm.u64 != 1u ||
        step->ops[0] != index->id || step->block_id != latch->id || f->values[step->result].use_count != 1u) {
        return 0;
    }

    trips = periodic_trip_count(f, head, store, entry, back);

    if (trips < 8u || (entries + trips - 1u) * width > 256u) {
        return 0;
    }

    ir_block_remove(pre, entry);
    mask = ir_build_const(f, pre, type, entries - 1u);
    start = ir_build_binary(f, pre, IR_AND, type, entry->u.br.args.items[lane], mask->result);

    if (width == 2u) {
        IrInst *one = ir_build_const(f, pre, type, 1u);

        stride = ir_build_const(f, pre, type, 2u);
        start = ir_build_binary(f, pre, IR_SHL, type, start->result, one->result);
        step->ops[1] = stride->result;
    }

    entry->u.br.args.items[lane] = start->result;
    ir_block_append(pre, entry);
    f->values[expr->input].known = (IrKnown){0};
    f->values[step->result].known = (IrKnown){0};
    return trips - 1u;
}

static int fold_periodic_store(IrFunc *f, IrBlock *first)
{
    PeriodicExpr expr = {0};
    IrBlock *block = first;
    IrInst *store, *lookup, *dummy;
    IrType type;
    int output;
    unsigned width, period, tail, size, diamonds = 0;
    uint8_t bytes[PERIODIC_ROM_BUDGET];
    uint8_t *table;

    expr.func = f;
    expr.first = first;
    expr.count = 1u; // Slot zero is the only nonconstant input

    for (;;) {
        for (store = block->first; store && store->op != IR_STORE && store->op != IR_COND_BR; store = store->next) {
            if (!periodic_collect(&expr, store)) {
                return 0;
            }
        }

        if (!store) {
            return 0;
        }

        if (store->op == IR_STORE) {
            break;
        }

        block = periodic_diamond(&expr, block, store);
        ++diamonds;

        if (!block) {
            return 0;
        }
    }

    if (!expr.input || diamonds < 2u || expr.work + diamonds < 18u ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    output = periodic_operand(&expr, store->ops[1]);
    type = f->values[store->ops[1]].type;

    if (output <= 0 || !periodic_type(type)) {
        return 0;
    }

    for (unsigned i = 1u; i < expr.count; ++i) {
        const PeriodicValue *entry = &expr.values[i];

        if (entry->local && f->values[entry->value].use_count != entry->uses) {
            return 0;
        }
    }

    width = ir_type_bytes(type);
    period = periodic_build_table(&expr, (unsigned)output, width, bytes);

    if (!period) {
        return 0;
    }

    tail = linearize_periodic_index(f, &expr, block, store, period, width);
    size = width * (period + tail);
    table = ir_pool_alloc(&f->pool, size, 1u);

    for (unsigned i = 0; i < size; ++i) {
        table[i] = bytes[i % (width * period)];
    }

    // The store and everything after it stay in place. Only the pure expression is bypassed
    while (block->first != store) {
        ir_block_remove(block, block->first);
    }

    ir_block_remove(first, first->last);
    lookup = ir_build_unary(f, first, IR_TABLE_LOOKUP, type, expr.input);
    lookup->u.lookup.bytes = table;
    lookup->u.lookup.size = (uint16_t)size;
    lookup->u.lookup.mask = tail ? 0u : (uint8_t)(period - 1u);
    store->ops[1] = lookup->result;
    dummy = ir_build_const(f, first, f->values[block->params[0]].type, 0u);
    ir_build_br(f, first, block->id, &dummy->result, 1u);
    ir_cfg_simplify(f);
    ir_dce(f);
    return 1;
}

int ir_fold_periodic_stores(IrFunc *f)
{
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];

        if (block->loop_depth && block->last && block->last->op == IR_COND_BR &&
            fold_periodic_store(f, block)) {
            return 1;
        }
    }

    return 0;
}
