// Jump threading over correlated memory tests
//
// A branch such as "if (a != b)" proves that the two memory words are equal (or not) on each
// of its edges. A later block that only reloads those words and tests them again can be skipped
// on that edge, as long as no store, call, inline asm or volatile access sits on the way.
// The edge is sent straight to the successor the later test would have picked.
#include <stdlib.h>
#include <string.h>

#include "ir_backend.h"

#define THREAD_MAX_FACTS 8u
#define THREAD_MAX_TEST_INSTS 12u
#define THREAD_MAX_ROUNDS 8u

typedef enum {
    TERM_NONE = 0,
    TERM_LOAD,
    TERM_CONST,
    TERM_SYMBOL // the address of a symbol, which is a fixed link-time constant
} TermKind;

// One side of a comparison: a plain memory read or a constant
typedef struct {
    TermKind kind;
    const IrInst *addr_def; // symbol address instruction when the address is a symbol, else NULL
    IrValId addr; // address value when it is not a symbol address
    uint8_t bytes;
    uint64_t imm;
} Term;

// "left and right hold the same value" (same = 1) or "hold different values" (same = 0)
typedef struct {
    Term left;
    Term right;
    uint8_t same;
} Fact;

typedef struct {
    Fact facts[THREAD_MAX_FACTS];
    uint32_t count;
    uint8_t visited;
} State;

// Anything that may write memory, or a volatile read whose order must be kept
static int clobbers_memory(const IrInst *inst)
{
    switch (inst->op) {
    case IR_STORE:
    case IR_SLOT_STORE:
    case IR_MEMCPY:
    case IR_MEMSET:
    case IR_BYTE_SUM:
    case IR_ADJACENT_BYTE_PASS:
    case IR_BITFIELD_SET:
    case IR_CALL:
    case IR_INLINE_ASM:
    case IR_INLINE_MARK:
    case IR_VA_START:
        return 1;
    case IR_LOAD:
        return (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_SLOT_LOAD:
        return (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_BITFIELD_GET:
        return (inst->u.bitfield.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    default:
        return 0;
    }
}

static int same_symbol_address(const IrInst *a, const IrInst *b)
{
    if (a == b) {
        return 1;
    }

    if (a->u.sym.offset != b->u.sym.offset || a->u.sym.is_func_adapter != b->u.sym.is_func_adapter ||
        a->u.sym.is_wide_adapter != b->u.sym.is_wide_adapter || a->u.sym.str != b->u.sym.str ||
        a->u.sym.sym != b->u.sym.sym) {
        return 0;
    }

    if (a->u.sym.name == b->u.sym.name) {
        return 1;
    }

    return a->u.sym.name && b->u.sym.name && strcmp(a->u.sym.name, b->u.sym.name) == 0;
}

static int terms_equal(const Term *a, const Term *b)
{
    if (a->kind != b->kind) {
        return 0;
    }

    if (a->kind == TERM_CONST) {
        return a->imm == b->imm;
    }

    if (a->kind == TERM_SYMBOL) {
        return same_symbol_address(a->addr_def, b->addr_def);
    }

    if (a->bytes != b->bytes) {
        return 0;
    }

    if (a->addr_def || b->addr_def) {
        return a->addr_def && b->addr_def && same_symbol_address(a->addr_def, b->addr_def);
    }

    return a->addr == b->addr;
}

static int fact_equal(const Fact *a, const Fact *b)
{
    if (a->same != b->same) {
        return 0;
    }

    return (terms_equal(&a->left, &b->left) && terms_equal(&a->right, &b->right)) ||
           (terms_equal(&a->left, &b->right) && terms_equal(&a->right, &b->left));
}

static int term_uses_value(const Term *t, IrValId v)
{
    return t->kind == TERM_LOAD && !t->addr_def && t->addr == v;
}

static void state_add(State *s, const Fact *fact)
{
    for (uint32_t i = 0; i < s->count; ++i) {
        if (fact_equal(&s->facts[i], fact)) {
            return;
        }
    }

    if (s->count < THREAD_MAX_FACTS) {
        s->facts[s->count++] = *fact;
    }
}

// Forget facts that read through a value that is being (re)defined
static void state_kill_value(State *s, IrValId v)
{
    uint32_t keep = 0;

    for (uint32_t i = 0; i < s->count; ++i) {
        if (term_uses_value(&s->facts[i].left, v) || term_uses_value(&s->facts[i].right, v)) {
            continue;
        }

        s->facts[keep++] = s->facts[i];
    }

    s->count = keep;
}

// Keep only the facts that both states agree on
static void state_intersect(State *dst, const State *src)
{
    uint32_t keep = 0;

    for (uint32_t i = 0; i < dst->count; ++i) {
        int found = 0;

        for (uint32_t j = 0; j < src->count && !found; ++j) {
            found = fact_equal(&dst->facts[i], &src->facts[j]);
        }

        if (found) {
            dst->facts[keep++] = dst->facts[i];
        }
    }

    dst->count = keep;
}

static int states_equal(const State *a, const State *b)
{
    if (a->visited != b->visited || a->count != b->count) {
        return 0;
    }

    for (uint32_t i = 0; i < a->count; ++i) {
        if (!fact_equal(&a->facts[i], &b->facts[i])) {
            return 0;
        }
    }

    return 1;
}

// Turn a value into a term. A load only counts when it sits in block b and nothing between it
// and the end of the block can change memory
static int resolve_term(const IrFunc *f, const IrBlock *b, IrValId v, Term *out)
{
    const IrValue *val;
    const IrInst *def;

    memset(out, 0, sizeof *out);

    for (uint32_t depth = 0; depth < 4u; ++depth) {
        if (v == IR_VAL_NONE || v >= f->value_count) {
            return 0;
        }

        val = &f->values[v];

        if (val->is_param || !val->def_inst) {
            return 0;
        }

        def = val->def_inst;

        if (def->op == IR_PTR_TO_INT || def->op == IR_INT_TO_PTR) {
            if (ir_type_bytes(def->type) != ir_type_bytes(f->values[def->ops[0]].type)) {
                return 0;
            }

            v = def->ops[0];
            continue;
        }

        break;
    }

    if (def->op == IR_CONST) {
        out->kind = TERM_CONST;
        out->imm = def->u.imm.u64;
        return 1;
    }

    if (def->op == IR_SYM_ADDR) {
        out->kind = TERM_SYMBOL;
        out->addr_def = def;
        return 1;
    }

    if (def->op == IR_LOAD && def->block_id == b->id &&
        (def->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0) {
        const IrValue *addr = &f->values[def->ops[0]];

        for (const IrInst *inst = def->next; inst; inst = inst->next) {
            if (clobbers_memory(inst)) {
                return 0;
            }
        }

        out->kind = TERM_LOAD;
        out->bytes = def->u.mem.access_bytes;

        if (!addr->is_param && addr->def_inst && addr->def_inst->op == IR_SYM_ADDR) {
            out->addr_def = addr->def_inst;
        } else {
            out->addr = def->ops[0];
        }

        return 1;
    }

    return 0;
}

// Read the "x == y" or "x != 0" test at the end of a block
static int branch_test(const IrFunc *f, const IrBlock *b, Term *left, Term *right, int *is_eq)
{
    const IrInst *term = b->last;
    const IrValue *cv;
    const IrInst *cmp;

    if (!term || term->op != IR_COND_BR) {
        return 0;
    }

    cv = &f->values[term->ops[0]];

    if (cv->is_param || !cv->def_inst) {
        return 0;
    }

    cmp = cv->def_inst;

    if (cmp->op == IR_CMP && (cmp->u.cmp.pred == IR_CMP_EQ || cmp->u.cmp.pred == IR_CMP_NE)) {
        *is_eq = cmp->u.cmp.pred == IR_CMP_EQ;

        return resolve_term(f, b, cmp->ops[0], left) && resolve_term(f, b, cmp->ops[1], right);
    }

    if (cmp->op == IR_BOOL) {
        *is_eq = 0;
        right->kind = TERM_CONST;
        right->imm = 0;

        return resolve_term(f, b, cmp->ops[0], left);
    }

    return 0;
}

// Decide a comparison from known facts: 1 = same, 0 = different, -1 = unknown
static int decide(const State *s, const Term *left, const Term *right)
{
    Fact query;

    if (left->kind == TERM_CONST && right->kind == TERM_CONST) {
        return left->imm == right->imm;
    }

    query.left = *left;
    query.right = *right;

    for (uint32_t i = 0; i < s->count; ++i) {
        const Fact *fact = &s->facts[i];

        query.same = fact->same;

        if (fact_equal(fact, &query)) {
            return fact->same;
        }

        // A read known to equal one constant differs from any other constant
        if (fact->same && fact->left.kind == TERM_LOAD && fact->right.kind == TERM_CONST &&
            right->kind == TERM_CONST && terms_equal(&fact->left, left)) {
            return fact->right.imm == right->imm;
        }
    }

    return -1;
}

static void add_branch_fact(const IrFunc *f, const IrBlock *b, int on_true, State *s)
{
    Fact fact;
    int is_eq = 0;

    if (!branch_test(f, b, &fact.left, &fact.right, &is_eq)) {
        return;
    }

    if (fact.left.kind != TERM_LOAD && fact.right.kind != TERM_LOAD) {
        return;
    }

    fact.same = (uint8_t)(on_true ? is_eq : !is_eq);
    state_add(s, &fact);
}

// Facts that hold when control leaves block b toward target
static void edge_state(const IrFunc *f, const State *out, const IrBlock *b, IrBlockId target,
                       State *result)
{
    const IrInst *term = b->last;

    *result = *out;

    if (term && term->op == IR_COND_BR &&
        term->u.cond_br.true_target != term->u.cond_br.false_target) {
        add_branch_fact(f, b, term->u.cond_br.true_target == target, result);
    }
}

static void run_block(const IrBlock *b, const State *in, State *out)
{
    *out = *in;

    for (uint32_t i = 0; i < b->param_count; ++i) {
        state_kill_value(out, b->params[i]);
    }

    for (const IrInst *inst = b->first; inst; inst = inst->next) {
        if (clobbers_memory(inst)) {
            out->count = 0;
        }

        if (inst->result != IR_VAL_NONE) {
            state_kill_value(out, inst->result);
        }
    }

    out->visited = 1;
}

// Block that only reads memory and compares, so skipping it on one edge changes nothing
static int is_test_block(const IrBlock *b)
{
    uint32_t count = 0;

    if (b->id == 0u || b->param_count != 0u || !b->last || b->last->op != IR_COND_BR ||
        b->last->u.cond_br.true_args.count != 0u || b->last->u.cond_br.false_args.count != 0u) {
        return 0;
    }

    for (const IrInst *inst = b->first; inst != b->last; inst = inst->next) {
        switch (inst->op) {
        case IR_NOP:
        case IR_CONST:
        case IR_SYM_ADDR:
        case IR_CMP:
        case IR_BOOL:
        case IR_PTR_TO_INT:
        case IR_INT_TO_PTR:
            break;
        case IR_LOAD:
            if ((inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0) {
                return 0;
            }

            break;
        default:
            return 0;
        }

        if (++count > THREAD_MAX_TEST_INSTS) {
            return 0;
        }
    }

    return 1;
}

// Values made in the skipped block must not be used anywhere else
static int block_values_stay_local(const IrFunc *f, const IrBlock *b)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *x = f->blocks[bi];

        if (x == b) {
            continue;
        }

        for (const IrInst *inst = x->first; inst; inst = inst->next) {
            for (const IrInst *def = b->first; def; def = def->next) {
                if (def->result != IR_VAL_NONE && ir_inst_uses_value(inst, def->result)) {
                    return 0;
                }
            }
        }
    }

    return 1;
}

// Send one edge pred -> b straight to the successor of b that the facts select
static int thread_edge(IrFunc *f, IrBlock *pred, IrBlock *b, IrBlockId dest)
{
    IrInst *term = pred->last;

    if (dest == b->id || dest == pred->id || !block_values_stay_local(f, b)) {
        return 0;
    }

    if (term->op == IR_BR && term->u.br.target == b->id) {
        term->u.br.target = dest;

        return 1;
    }

    if (term->op == IR_COND_BR) {
        int changed = 0;

        if (term->u.cond_br.true_target == b->id) {
            term->u.cond_br.true_target = dest;
            changed = 1;
        }

        if (term->u.cond_br.false_target == b->id) {
            term->u.cond_br.false_target = dest;
            changed = 1;
        }

        return changed;
    }

    return 0;
}

static int thread_one(IrFunc *f, const State *out)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        Term left;
        Term right;
        int is_eq = 0;

        if (!b->reachable || !is_test_block(b) || !branch_test(f, b, &left, &right, &is_eq)) {
            continue;
        }

        // A symbol or value defined inside the test block cannot match an older fact
        for (uint32_t pi = 0; pi < b->pred_count; ++pi) {
            IrBlock *pred = f->blocks[b->preds[pi]];
            State edge;
            int same;
            int take_true;
            IrBlockId dest;

            if (!pred->reachable || pred == b || !pred->last || !out[pred->id].visited ||
                (pred->last->op != IR_BR && pred->last->op != IR_COND_BR)) {
                continue;
            }

            edge_state(f, &out[pred->id], pred, b->id, &edge);

            if ((left.kind == TERM_LOAD && !left.addr_def && f->values[left.addr].def_block == b->id) ||
                (right.kind == TERM_LOAD && !right.addr_def && f->values[right.addr].def_block == b->id)) {
                continue;
            }

            same = decide(&edge, &left, &right);

            if (same < 0) {
                continue;
            }

            take_true = (same != 0) == (is_eq != 0);
            dest = take_true ? b->last->u.cond_br.true_target : b->last->u.cond_br.false_target;

            if (thread_edge(f, pred, b, dest)) {
                return 1;
            }
        }
    }

    return 0;
}

// Solve which comparison facts hold at the end of every block
static int solve_facts(IrFunc *f, State *in, State *out)
{
    for (uint32_t pass = 0; pass < THREAD_MAX_ROUNDS; ++pass) {
        int changed = 0;

        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            const IrBlock *b = f->blocks[bi];
            State next_in;
            State next_out;
            int have = 0;

            if (!b->reachable) {
                continue;
            }

            memset(&next_in, 0, sizeof next_in);

            if (bi != 0u) {
                for (uint32_t pi = 0; pi < b->pred_count; ++pi) {
                    const IrBlock *pred = f->blocks[b->preds[pi]];
                    State edge;

                    if (!pred->reachable || !out[pred->id].visited) {
                        continue;
                    }

                    edge_state(f, &out[pred->id], pred, b->id, &edge);

                    if (!have) {
                        next_in = edge;
                        have = 1;
                    } else {
                        state_intersect(&next_in, &edge);
                    }
                }

                if (!have) {
                    continue;
                }
            }

            next_in.visited = 1;
            run_block(b, &next_in, &next_out);

            if (!states_equal(&out[bi], &next_out)) {
                changed = 1;
            }

            in[bi] = next_in;
            out[bi] = next_out;
        }

        if (!changed) {
            return 1;
        }
    }

    return 0;
}

static int has_test_block(const IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        Term left;
        Term right;
        int is_eq;

        if (b->reachable && b->pred_count >= 2u && is_test_block(b) &&
            branch_test(f, b, &left, &right, &is_eq) &&
            (left.kind == TERM_LOAD || right.kind == TERM_LOAD)) {
            return 1;
        }
    }

    return 0;
}

int ir_thread_jumps(IrFunc *f)
{
    State *in;
    State *out;
    int result = 0;

    if (!f || f->block_count < 3u) {
        return 0;
    }

    ir_func_rebuild_cfg(f);

    if (!has_test_block(f)) {
        return 0;
    }

    in = calloc(f->block_count, sizeof *in);
    out = calloc(f->block_count, sizeof *out);

    if (in && out && solve_facts(f, in, out) && thread_one(f, out)) {
        f->cfg_valid = 0;
        f->dom_valid = 0;
        result = 1;
    }

    free(in);
    free(out);

    return result;
}
