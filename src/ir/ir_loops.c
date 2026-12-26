// Natural loop discovery, loop depth, LICM, strength reduction, and LFTR on ZIR

#include "ir_backend.h"
#include "../headers/float_constants.h"
#include <stdlib.h>
#include <string.h>

typedef struct {
    IrBlockId header;
    IrBlockId latch;
    IrBlockId preheader;
    uint8_t *in_loop; // bitmap indexed by block_id
    IrBlockId *blocks;
    uint32_t block_count;
    uint32_t latch_count;
} LoopInfo;

static int is_noreturn_call_inst(const IrInst *inst);
static int loop_has_volatile_memory(const IrFunc *f, const LoopInfo *loop);
static IrValId const_before_branch(IrFunc *f, IrBlock *block, IrType type, uint16_t bits);
static IrValId insert_count_op(IrFunc *f, IrBlock *block, IrInst *before, IrOp op, IrType type,
                               IrValId lhs, IrValId rhs);

static int is_const_i16(const IrFunc *f, IrValId v, int32_t *out)
{
    const IrValue *val;

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 0;
    }

    val = &f->values[v];

    if (!val->is_param && val->def_inst && val->def_inst->op == IR_CONST &&
        ir_type_bytes(val->type) <= 2u) {
        if (ir_type_is_signed(val->type)) {
            if (val->type == IR_I8) {
                *out = (int32_t)(int8_t)(val->def_inst->u.imm.u64 & 0xFFu);
            } else {
                *out = (int32_t)(int16_t)(val->def_inst->u.imm.u64 & 0xFFFFu);
            }
        } else {
            *out = (int32_t)(val->def_inst->u.imm.u64 & 0xFFFFu);
        }

        return 1;
    }

    return 0;
}

// Check if idx is directly iv or a sign/zero extension of iv
static int match_iv_index(const IrFunc *f, IrValId idx, IrValId iv, IrOp *out_cast_op,
                          IrType *out_idx_type)
{
    const IrValue *v;

    if (idx == iv) {
        *out_cast_op = IR_NOP;
        *out_idx_type = f->values[idx].type;
        return 1;
    }

    if (idx == IR_VAL_NONE || idx >= f->value_count) {
        return 0;
    }

    v = &f->values[idx];

    if (!v->is_param && v->def_inst &&
        (v->def_inst->op == IR_ZEXT || v->def_inst->op == IR_SEXT) &&
        v->def_inst->op_count == 1u && v->def_inst->ops[0] == iv) {
        *out_cast_op = v->def_inst->op;
        *out_idx_type = v->type;
        return 1;
    }

    return 0;
}

static int val_defined_outside_loop(const IrFunc *f, IrValId v, const uint8_t *in_loop)
{
    const IrValue *val;

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 1;
    }

    val = &f->values[v];

    if (val->def_block == IR_BLOCK_NONE || val->def_block >= f->block_count) {
        return 1;
    }

    return !in_loop[val->def_block];
}

static int is_licm_safe(const IrInst *inst)
{
    switch (inst->op) {
    case IR_CONST:
    case IR_SYM_ADDR:
    case IR_SLOT_ADDR:
    case IR_ADD:
    case IR_SUB:
    case IR_MUL:
    case IR_AND:
    case IR_OR:
    case IR_XOR:
    case IR_SHL:
    case IR_LSHR:
    case IR_ASHR:
    case IR_NEG:
    case IR_PTR_DIFF:
    case IR_NOT:
    case IR_ZEXT:
    case IR_SEXT:
    case IR_TRUNC:
    case IR_BOOL:
    case IR_PTR_TO_INT:
    case IR_INT_TO_PTR:
    case IR_NEAR_TO_FAR:
    case IR_FAR_TO_NEAR:
    case IR_PTR_ADD:
    case IR_CMP:
        return 1;
    default:
        return 0;
    }
}

static IrValList *get_edge_args(IrBlock *src, IrBlockId dst)
{
    IrInst *term = src->last;

    if (!term) {
        return NULL;
    }

    if (term->op == IR_BR && term->u.br.target == dst) {
        return &term->u.br.args;
    }

    if (term->op == IR_COND_BR) {
        if (term->u.cond_br.true_target == dst && term->u.cond_br.false_target != dst) {
            return &term->u.cond_br.true_args;
        }

        if (term->u.cond_br.false_target == dst && term->u.cond_br.true_target != dst) {
            return &term->u.cond_br.false_args;
        }
    }

    return NULL;
}

static void redirect_edge(IrBlock *src, IrBlockId old_dst, IrBlockId new_dst)
{
    IrInst *term = src->last;

    if (!term) {
        return;
    }

    if (term->op == IR_BR && term->u.br.target == old_dst) {
        term->u.br.target = new_dst;
    } else if (term->op == IR_COND_BR) {
        if (term->u.cond_br.true_target == old_dst) {
            term->u.cond_br.true_target = new_dst;
        }

        if (term->u.cond_br.false_target == old_dst) {
            term->u.cond_br.false_target = new_dst;
        }
    }
}

// Find or create a dedicated preheader block for loop lp
static IrBlockId ensure_preheader(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr = f->blocks[lp->header];
    uint32_t outside_count = 0;
    IrBlockId single_outside = IR_BLOCK_NONE;
    uint32_t i;

    for (i = 0; i < hdr->pred_count; ++i) {
        IrBlockId pid = hdr->preds[i];

        if (!f->blocks[pid]->reachable || lp->in_loop[pid]) {
            continue;
        }

        ++outside_count;
        single_outside = pid;
    }

    if (outside_count == 0) {
        return IR_BLOCK_NONE;
    }

    // Reuse existing single outside predecessor if it only jumps unconditionally to header
    if (outside_count == 1u) {
        IrBlock *pb = f->blocks[single_outside];

        if (pb->last && pb->last->op == IR_BR && pb->last->u.br.target == lp->header) {
            return single_outside;
        }
    }

    // If header has no block params, we can safely insert a dedicated preheader block
    if (hdr->param_count == 0) {
        IrBlock *pre = ir_func_add_block(f, "loop_pre");

        for (i = 0; i < hdr->pred_count; ++i) {
            IrBlockId pid = hdr->preds[i];

            if (!f->blocks[pid]->reachable || lp->in_loop[pid]) {
                continue;
            }

            redirect_edge(f->blocks[pid], lp->header, pre->id);
        }

        ir_build_br(f, pre, lp->header, NULL, 0);
        f->cfg_valid = 0;
        f->dom_valid = 0;
        return pre->id;
    }

    // If single outside pred has a conditional branch with args, split that edge into preheader
    if (outside_count == 1u) {
        IrBlock *pb = f->blocks[single_outside];
        IrValList *eargs = get_edge_args(pb, lp->header);

        if (eargs) {
            IrBlock *pre = ir_func_add_block(f, "loop_pre");
            IrValList saved = *eargs;

            eargs->items = NULL;
            eargs->count = 0;
            eargs->capacity = 0;
            redirect_edge(pb, lp->header, pre->id);
            ir_build_br(f, pre, lp->header, saved.items, saved.count);
            f->cfg_valid = 0;
            f->dom_valid = 0;
            return pre->id;
        }
    }

    return IR_BLOCK_NONE;
}

// Walk backwards from each latch. The header is already marked, so we stop
// there instead of following its predecessors out of the loop
static void add_loop_latch(const IrFunc *f, LoopInfo *loop, IrBlockId latch, IrBlockId *stack)
{
    uint32_t pending = 0;

    ++loop->latch_count;
    loop->latch = latch;

    if (loop->in_loop[latch])
        return;

    loop->in_loop[latch] = 1;
    loop->blocks[loop->block_count++] = latch;
    stack[pending++] = latch;

    while (pending) {
        const IrBlock *block = f->blocks[stack[--pending]];

        for (uint32_t i = 0; i < block->pred_count; ++i) {
            IrBlockId pred = block->preds[i];

            if (!f->blocks[pred]->reachable || loop->in_loop[pred])
                continue;

            loop->in_loop[pred] = 1;
            loop->blocks[loop->block_count++] = pred;
            stack[pending++] = pred;
        }
    }
}

static void collect_natural_loops(IrFunc *f, LoopInfo **out_loops, uint32_t *out_count)
{
    IrBlockId *stack = NULL;
    uint32_t nb;
    uint32_t bi;
    uint32_t i;
    LoopInfo *loops = NULL;
    uint32_t loop_count = 0;
    uint32_t capacity = 0;

    ir_func_compute_doms(f);
    nb = f->block_count;

    for (bi = 0; bi < nb; ++bi) {
        f->blocks[bi]->loop_depth = 0;
    }

    // Find every backedge tail -> header where header dominates tail
    for (bi = 0; bi < nb; ++bi) {
        IrBlock *tail = f->blocks[bi];
        uint32_t s;

        if (!tail->reachable) {
            continue;
        }

        for (s = 0; s < tail->succ_count; ++s) {
            IrBlockId header = tail->succs[s];
            uint32_t li;
            LoopInfo *lp = NULL;

            if (!ir_block_dominates(f, header, bi)) {
                continue;
            }

            // Merge backedges sharing the same header into one natural loop
            for (li = 0; li < loop_count; ++li) {
                if (loops[li].header == header) {
                    lp = &loops[li];
                    break;
                }
            }

            if (!lp) {
                if (loop_count == capacity) {
                    uint32_t new_cap = capacity ? capacity * 2u : 8u;
                    LoopInfo *grown = realloc(loops, new_cap * sizeof *grown);

                    if (!grown) {
                        fputs("zicc: out of memory in ir_loops\n", stderr);
                        exit(EXIT_FAILURE);
                    }

                    loops = grown;
                    capacity = new_cap;
                }

                lp = &loops[loop_count++];
                memset(lp, 0, sizeof *lp);
                lp->header = header;
                lp->preheader = IR_BLOCK_NONE;
                lp->in_loop = calloc(nb, 1);
                lp->blocks = malloc(nb * sizeof *lp->blocks);

                if (!lp->in_loop || !lp->blocks) {
                    fputs("zicc: out of memory in ir_loops\n", stderr);
                    exit(EXIT_FAILURE);
                }

                lp->in_loop[header] = 1;
                lp->blocks[lp->block_count++] = header;
            }

            if (!stack) {
                stack = malloc(nb * sizeof *stack);

                if (!stack) {
                    fputs("zicc: out of memory in ir_loops\n", stderr);
                    exit(EXIT_FAILURE);
                }
            }

            add_loop_latch(f, lp, bi, stack);
        }
    }

    free(stack);

    for (i = 0; i < loop_count; ++i) {
        uint32_t k;

        for (k = 0; k < loops[i].block_count; ++k) {
            ++f->blocks[loops[i].blocks[k]]->loop_depth;
        }
    }

    *out_loops = loops;
    *out_count = loop_count;
}

static void free_loop_infos(LoopInfo *loops, uint32_t count)
{
    uint32_t i;

    for (i = 0; i < count; ++i) {
        free(loops[i].in_loop);
        free(loops[i].blocks);
    }

    free(loops);
}

unsigned ir_measure_natural_loops(IrFunc *f)
{
    LoopInfo *loops;
    uint32_t count;

    collect_natural_loops(f, &loops, &count);
    free_loop_infos(loops, count);
    return count;
}

static void collect_loops_with_preheaders(IrFunc *f, LoopInfo **loops, uint32_t *count)
{
    uint32_t block_count;

    // A new preheader can belong to an outer loop and outgrows the old bitmaps
    do {
        free_loop_infos(*loops, *count);
        collect_natural_loops(f, loops, count);
        block_count = f->block_count;

        for (uint32_t i = 0; i < *count; ++i) {
            (*loops)[i].preheader = ensure_preheader(f, &(*loops)[i]);
        }
    } while (f->block_count != block_count);
}

static const Symbol *resolve_loop_sym_root(const IrFunc *f, IrValId v)
{
    return ir_resolve_sym_root(f, v);
}

// Reassociate a 16-bit add/sub chain like (inv1 + var) - inv2 so (inv1 - inv2) hoists to pre
static int reassociate_invariant_add_sub(IrFunc *f, const LoopInfo *lp, IrBlock *pre,
                                         IrInst *inst)
{
    IrValId inner_val;
    IrValId outer_inv;
    int outer_is_sub;
    int inner_on_rhs = 0;
    const IrValue *iv;
    IrInst *cast_inst = NULL;
    IrInst *inner;
    int lhs_inv;
    int rhs_inv;
    IrValId inv1;
    IrValId var;
    int inner_is_sub;
    int inv1_on_rhs;
    IrOp hoisted_op;
    IrValId hoisted_lhs;
    IrValId hoisted_rhs;
    IrOp remain_op;
    int remain_var_first;
    IrInst *hoisted;

    if ((inst->op != IR_ADD && inst->op != IR_SUB) || inst->op_count != 2u ||
        !ir_type_is_int(inst->type) || ir_type_bytes(inst->type) != 2u) {
        return 0;
    }

    outer_is_sub = inst->op == IR_SUB;

    if (val_defined_outside_loop(f, inst->ops[1], lp->in_loop) &&
        !val_defined_outside_loop(f, inst->ops[0], lp->in_loop)) {
        inner_val = inst->ops[0];
        outer_inv = inst->ops[1];
    } else if (!outer_is_sub &&
               val_defined_outside_loop(f, inst->ops[0], lp->in_loop) &&
               !val_defined_outside_loop(f, inst->ops[1], lp->in_loop)) {
        inner_val = inst->ops[1];
        outer_inv = inst->ops[0];
        inner_on_rhs = 1;
    } else {
        return 0;
    }

    (void)inner_on_rhs;
    iv = &f->values[inner_val];

    if (iv->is_param || !iv->def_inst || iv->use_count != 1u) {
        return 0;
    }

    // Unwrap a single-use same-width integer cast (e.g. i16 -> u16)
    if ((iv->def_inst->op == IR_ZEXT || iv->def_inst->op == IR_SEXT ||
         iv->def_inst->op == IR_TRUNC) &&
        ir_type_is_int(f->values[iv->def_inst->ops[0]].type) &&
        ir_type_bytes(f->values[iv->def_inst->ops[0]].type) == 2u) {
        cast_inst = iv->def_inst;
        inner_val = cast_inst->ops[0];
        iv = &f->values[inner_val];

        if (iv->is_param || !iv->def_inst || iv->use_count != 1u) {
            return 0;
        }
    }

    inner = iv->def_inst;

    if ((inner->op != IR_ADD && inner->op != IR_SUB) || inner->op_count != 2u ||
        !ir_type_is_int(inner->type) || ir_type_bytes(inner->type) != 2u ||
        !lp->in_loop[inner->block_id]) {
        return 0;
    }

    lhs_inv = val_defined_outside_loop(f, inner->ops[0], lp->in_loop);
    rhs_inv = val_defined_outside_loop(f, inner->ops[1], lp->in_loop);

    if (lhs_inv == rhs_inv) {
        return 0;
    }

    inner_is_sub = inner->op == IR_SUB;
    inv1_on_rhs = rhs_inv;
    inv1 = inv1_on_rhs ? inner->ops[1] : inner->ops[0];
    var = inv1_on_rhs ? inner->ops[0] : inner->ops[1];

    if (!inner_is_sub && !outer_is_sub) {
        // (inv1 + var) + inv2 == (inv1 + inv2) + var
        hoisted_op = IR_ADD;
        hoisted_lhs = inv1;
        hoisted_rhs = outer_inv;
        remain_op = IR_ADD;
        remain_var_first = 0;
    } else if (!inner_is_sub && outer_is_sub) {
        // (inv1 + var) - inv2 == (inv1 - inv2) + var
        hoisted_op = IR_SUB;
        hoisted_lhs = inv1;
        hoisted_rhs = outer_inv;
        remain_op = IR_ADD;
        remain_var_first = 0;
    } else if (inner_is_sub && !inv1_on_rhs && !outer_is_sub) {
        // (inv1 - var) + inv2 == (inv1 + inv2) - var
        hoisted_op = IR_ADD;
        hoisted_lhs = inv1;
        hoisted_rhs = outer_inv;
        remain_op = IR_SUB;
        remain_var_first = 0;
    } else if (inner_is_sub && !inv1_on_rhs && outer_is_sub) {
        // (inv1 - var) - inv2 == (inv1 - inv2) - var
        hoisted_op = IR_SUB;
        hoisted_lhs = inv1;
        hoisted_rhs = outer_inv;
        remain_op = IR_SUB;
        remain_var_first = 0;
    } else if (inner_is_sub && inv1_on_rhs && !outer_is_sub) {
        // (var - inv1) + inv2 == var + (inv2 - inv1)
        hoisted_op = IR_SUB;
        hoisted_lhs = outer_inv;
        hoisted_rhs = inv1;
        remain_op = IR_ADD;
        remain_var_first = 1;
    } else {
        // (var - inv1) - inv2 == var - (inv1 + inv2)
        hoisted_op = IR_ADD;
        hoisted_lhs = inv1;
        hoisted_rhs = outer_inv;
        remain_op = IR_SUB;
        remain_var_first = 1;
    }

    hoisted = ir_inst_create(f, hoisted_op, inst->type, AS_NONE);
    hoisted->ops[0] = hoisted_lhs;
    hoisted->ops[1] = hoisted_rhs;
    hoisted->op_count = 2u;
    ir_block_insert_before(pre, pre->last, hoisted);
    f->values[hoisted->result].def_block = pre->id;

    inst->op = remain_op;

    if (remain_var_first) {
        inst->ops[0] = var;
        inst->ops[1] = hoisted->result;
    } else {
        inst->ops[0] = hoisted->result;
        inst->ops[1] = var;
    }

    if (cast_inst) {
        ir_block_remove(f->blocks[cast_inst->block_id], cast_inst);
    }

    ir_block_remove(f->blocks[inner->block_id], inner);
    ir_func_recompute_uses(f);
    return 1;
}

static int prefer_local_word_arithmetic(const IrFunc *f, const IrInst *inst, int unchanged_loop)
{
    int32_t literal;

    if ((inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_AND && inst->op != IR_XOR) ||
        ir_type_bytes(inst->type) != 2u || f->values[inst->result].use_count != 1u ||
        !is_const_i16(f, inst->ops[1], &literal) ||
        (!unchanged_loop && (inst->op == IR_ADD || inst->op == IR_SUB) &&
         (literal < -2 || literal > 2))) {
        return 0;
    }

    for (const IrInst *use = inst->next; use; use = use->next) {
        if (ir_inst_uses_value(use, inst->result)) {
            if (inst->op == IR_XOR) {
                const IrInst *branch = f->blocks[inst->block_id]->last;

                // A materialized comparison can be reused even if its inputs remain in the loop
                return use->op == IR_CMP && use->next == branch && branch->op == IR_COND_BR &&
                       branch->ops[0] == use->result && f->values[use->result].use_count == 1u;
            }

            return use->op == IR_CMP || use->op == IR_BOOL || use->op == IR_STORE;
        }
    }

    return 0;
}

static int prefer_local_word_read(const IrFunc *f, const IrBlock *block, const IrInst *load)
{
    if (load->op != IR_LOAD || load->u.mem.access_bytes != 2u ||
        f->values[load->result].use_count != 1u || block->last->op != IR_COND_BR) {
        return 0;
    }

    const IrBlock *yes = f->blocks[block->last->u.cond_br.true_target];
    const IrBlock *no = f->blocks[block->last->u.cond_br.false_target];

    if (yes->succ_count && no->succ_count) {
        return 0;
    }

    // Keep a word feeding an exit test close enough to use without an extra register home
    for (const IrInst *use = load->next; use; use = use->next) {
        if (ir_inst_uses_value(use, load->result)) {
            return prefer_local_word_arithmetic(f, use, 0);
        }
    }

    return 0;
}

static int run_licm(IrFunc *f, LoopInfo *lp)
{
    IrBlock *pre;
    int hoisted_any = 0;
    int progress = 1;
    int has_any_write = 0;
    int has_opaque_write = 0;
    int unchanged_loop;
    const Symbol *stored_syms[32];
    uint32_t stored_sym_count = 0;

    if (lp->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    pre = f->blocks[lp->preheader];

    // Summarize memory writes inside the loop so read-only / disjoint-symbol loads can hoist
    {
        uint32_t k;

        for (k = 0; k < lp->block_count; ++k) {
            const IrBlock *b = f->blocks[lp->blocks[k]];
            const IrInst *inst;

            for (inst = b->first; inst; inst = inst->next) {
                if (inst->op == IR_CALL || inst->op == IR_MEMCPY ||
                    inst->op == IR_MEMSET || inst->op == IR_BITFIELD_SET || inst->op == IR_INLINE_ASM) {
                    has_any_write = 1;
                    has_opaque_write = 1;
                } else if (inst->op == IR_SLOT_STORE) {
                    has_any_write = 1;
                } else if (inst->op == IR_STORE) {
                    const Symbol *sym = resolve_loop_sym_root(f, inst->ops[0]);

                    has_any_write = 1;

                    if (!sym) {
                        const IrValue *pv = &f->values[inst->ops[0]];

                        if (pv->is_param || !pv->def_inst || pv->def_inst->op != IR_SLOT_ADDR) {
                            has_opaque_write = 1;
                        }
                    } else if (stored_sym_count < 32u) {
                        stored_syms[stored_sym_count++] = sym;
                    } else {
                        has_opaque_write = 1;
                    }
                }
            }
        }
    }

    // With unchanged inputs, a two-block loop only leaves on its first trip
    unchanged_loop = lp->block_count == 2u && !f->blocks[lp->header]->param_count &&
                     !has_any_write && !loop_has_volatile_memory(f, lp);

    while (progress) {
        uint32_t k;

        progress = 0;

        for (k = 0; k < lp->block_count; ++k) {
            IrBlock *b = f->blocks[lp->blocks[k]];
            IrInst *inst;
            int dom_latch = ir_block_dominates(f, b->id, lp->latch);

            inst = b->first;

            while (inst) {
                IrInst *next = inst->next;
                int all_inv = 1;
                int can_hoist = 0;
                uint8_t opi;

                if (inst->result == IR_VAL_NONE) {
                    inst = next;
                    continue;
                }

                // A branch can consume the comparison flags directly when the predicate stays here
                if (((inst->op == IR_CMP || inst->op == IR_BOOL) && b->last->op == IR_COND_BR &&
                     b->last->ops[0] == inst->result && f->values[inst->result].use_count == 1u) ||
                    prefer_local_word_arithmetic(f, inst, unchanged_loop) || prefer_local_word_read(f, b, inst)) {
                    inst = next;
                    continue;
                }

                // Pure constants and symbol addresses have no dependencies and can always hoist
                if (inst->op == IR_CONST || inst->op == IR_SYM_ADDR) {
                    can_hoist = 1;
                } else if (!dom_latch) {
                    // Also hoist cheap non-trapping 16-bit arithmetic with a constant (e.g. px + 6)
                    if ((inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_AND ||
                         inst->op == IR_OR || inst->op == IR_XOR || inst->op == IR_SHL ||
                         inst->op == IR_LSHR) &&
                        inst->op_count == 2u && ir_type_bytes(inst->type) <= 2u) {
                        const IrValue *lhs = &f->values[inst->ops[0]];
                        const IrValue *rhs = &f->values[inst->ops[1]];
                        int32_t c_tmp = 0;

                        if (is_const_i16(f, inst->ops[0], &c_tmp) ||
                            is_const_i16(f, inst->ops[1], &c_tmp)) {
                            can_hoist = 1;
                        }

                        // Combining two private inputs before the loop keeps only one word live
                        if (inst->op == IR_AND && lhs->use_count == 1u && rhs->use_count == 1u &&
                            ((lhs->def_inst && lhs->def_inst->op == IR_NOT) ||
                             (rhs->def_inst && rhs->def_inst->op == IR_NOT))) {
                            can_hoist = 1;
                        }
                    } else if (inst->op == IR_ZEXT && inst->op_count == 1u &&
                               ir_type_bytes(inst->type) == 2u &&
                               f->values[inst->ops[0]].type == IR_U8) {
                        can_hoist = 1;
                    }

                    if (!can_hoist) {
                        inst = next;
                        continue;
                    }
                } else if (is_licm_safe(inst)) {
                    can_hoist = 1;
                } else if (inst->op == IR_LOAD && !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                           (ir_type_bytes(inst->type) <= 2u ||
                            (inst->type == IR_PTR24 && !has_any_write &&
                             f->values[inst->ops[0]].def_inst &&
                             f->values[inst->ops[0]].def_inst->op == IR_SYM_ADDR))) {
                    if (!has_any_write) {
                        can_hoist = 1;
                    } else if (!has_opaque_write) {
                        const Symbol *lsym = resolve_loop_sym_root(f, inst->ops[0]);

                        if (lsym) {
                            uint32_t si;
                            int clobbered = 0;

                            for (si = 0; si < stored_sym_count; ++si) {
                                if (stored_syms[si] == lsym) {
                                    clobbered = 1;
                                    break;
                                }
                            }

                            if (!clobbered) {
                                can_hoist = 1;
                            }
                        }
                    }
                }

                if (!can_hoist) {
                    inst = next;
                    continue;
                }

                for (opi = 0; opi < inst->op_count; ++opi) {
                    if (!val_defined_outside_loop(f, inst->ops[opi], lp->in_loop)) {
                        all_inv = 0;
                        break;
                    }
                }

                if (all_inv) {
                    ir_block_remove(b, inst);
                    ir_block_insert_before(pre, pre->last, inst);
                    f->values[inst->result].def_block = pre->id;
                    hoisted_any = 1;
                    progress = 1;

                    // When a loop-invariant u8 is zero-extended to a word in pre, reuse the word for bool(u8)
                    if (inst->op == IR_ZEXT && inst->op_count == 1u &&
                        ir_type_bytes(inst->type) == 2u &&
                        f->values[inst->ops[0]].type == IR_U8) {
                        uint32_t lk;

                        for (lk = 0; lk < lp->block_count; ++lk) {
                            IrInst *scan;

                            for (scan = f->blocks[lp->blocks[lk]]->first; scan; scan = scan->next) {
                                if (scan->op == IR_BOOL && scan->op_count == 1u &&
                                    scan->ops[0] == inst->ops[0]) {
                                    scan->ops[0] = inst->result;
                                }
                            }
                        }
                    }
                } else if (dom_latch && reassociate_invariant_add_sub(f, lp, pre, inst)) {
                    hoisted_any = 1;
                    progress = 1;
                }

                inst = next;
            }
        }
    }

    return hoisted_any;
}

static IrInst *counted_loop_guard(const IrFunc *f, const LoopInfo *lp)
{
    const IrBlock *hdr = f->blocks[lp->header];
    const IrInst *term = hdr->last;
    const IrValue *cond;

    if (!term || term->op != IR_COND_BR ||
        !lp->in_loop[term->u.cond_br.true_target] ||
        lp->in_loop[term->u.cond_br.false_target]) {
        return NULL;
    }

    cond = &f->values[term->ops[0]];

    if (cond->is_param || !cond->def_inst || cond->def_inst->block_id != hdr->id ||
        cond->def_inst->op != IR_CMP) {
        return NULL;
    }

    return cond->def_inst;
}

static int32_t nonnegative_word_bound(const IrFunc *f, IrValId v)
{
    const IrKnown *known = &f->values[v].known;
    int32_t constant;

    if (is_const_i16(f, v, &constant)) {
        return constant;
    }

    if (known->valid && known->umax <= INT16_MAX) {
        return (int32_t)known->umax;
    }

    return -1;
}

// A signed index starting at or above zero cannot wrap on a unit step guarded by index < limit
static int32_t counted_index_max(const IrFunc *f, IrValId index)
{
    const IrValue *value = &f->values[index];
    const IrBlock *head;
    const IrInst *guard;
    IrBlockId taken;
    int32_t bound = nonnegative_word_bound(f, index);
    int initial = 0;
    uint32_t k;

    if (bound >= 0) {
        return bound;
    }

    if (!value->is_param || value->type != IR_I16 || value->def_block == IR_BLOCK_NONE) {
        return -1;
    }

    head = f->blocks[value->def_block];

    if (head->pred_count != 2u || !head->last || head->last->op != IR_COND_BR) {
        return -1;
    }

    taken = head->last->u.cond_br.true_target;
    guard = f->values[head->last->ops[0]].def_inst;

    if (!guard || guard->op != IR_CMP || guard->u.cmp.pred != IR_CMP_SLT ||
        guard->ops[0] != index || f->values[guard->ops[1]].type != IR_I16 ||
        f->blocks[taken]->pred_count != 1u) {
        return -1;
    }

    for (k = 0; k < head->pred_count; ++k) {
        IrBlock *from = f->blocks[head->preds[k]];
        IrValList *args = get_edge_args(from, head->id);
        IrValId incoming;
        const IrInst *step;
        int32_t unit;

        if (!args) {
            return -1;
        }

        incoming = args->items[value->def_param_index];

        if (nonnegative_word_bound(f, incoming) >= 0) {
            ++initial;
            continue;
        }

        step = f->values[incoming].def_inst;

        if (!step || step->op != IR_ADD || step->ops[0] != index ||
            !is_const_i16(f, step->ops[1], &unit) || unit != 1 ||
            !ir_block_dominates(f, taken, from->id)) {
            return -1;
        }
    }

    return initial ? INT16_MAX : -1;
}

static int narrow_signed_iv_test(const IrFunc *f, IrInst *guard, IrValId iv,
                                 IrValId init, int32_t step)
{
    int32_t limit_max;

    if (!guard || (guard->u.cmp.pred != IR_CMP_SLT && guard->u.cmp.pred != IR_CMP_SLE) ||
        guard->ops[0] != iv ||
        f->values[iv].type != IR_I16 || f->values[guard->ops[1]].type != IR_I16 ||
        step <= 0 || nonnegative_word_bound(f, init) < 0) {
        return 0;
    }

    // An inclusive bound lets the index take one extra step before leaving
    limit_max = nonnegative_word_bound(f, guard->ops[1]);

    if (limit_max < 0 || limit_max - (guard->u.cmp.pred == IR_CMP_SLT) + step > INT16_MAX) {
        return 0;
    }

    guard->u.cmp.pred = guard->u.cmp.pred == IR_CMP_SLT ? IR_CMP_ULT : IR_CMP_ULE;
    return 1;
}

static void discard_unused_counter(IrFunc *f, IrValId iv, IrValId next,
                                   IrValList *latch_args, uint32_t position, IrValId init)
{
    ir_func_recompute_uses(f);

    // Break a counter that only feeds itself so ordinary dead-code removal can erase it
    if (f->values[iv].use_count == 1u && f->values[next].use_count == 1u) {
        latch_args->items[position] = init;
    }
}

// Remember where a counted stack-array access lands before replacing its index with a cursor
static void mark_stack_cursor_accesses(IrFunc *f, const LoopInfo *lp, const IrInst *guard,
                                       IrValId iv, const IrInst *address)
{
    const IrInst *base = f->values[address->ops[0]].def_inst;
    const IrBlock *header = f->blocks[lp->header];
    int32_t limit;
    int64_t start;
    int64_t last;
    uint32_t size;
    uint32_t k;

    if (!base || base->op != IR_SLOT_ADDR || address->ops[1] != iv || !guard ||
        guard->u.cmp.pred != IR_CMP_ULT || guard->ops[0] != iv ||
        !is_const_i16(f, guard->ops[1], &limit) || limit <= 0) {
        return;
    }

    size = f->slots[base->u.slot.slot_id].size;
    start = (int64_t)base->u.slot.offset + address->u.ptr_add.imm_offset;
    last = start + (int64_t)(limit - 1) * address->u.ptr_add.scale;

    if (start < 0 || last >= size) {
        return;
    }

    for (k = 0; k < lp->block_count; ++k) {
        IrBlock *b = f->blocks[lp->blocks[k]];
        IrInst *use;

        if (b == header || !ir_block_dominates(f, header->last->u.cond_br.true_target, b->id)) {
            continue;
        }

        for (use = b->first; use; use = use->next) {
            if ((use->op == IR_LOAD || use->op == IR_STORE) && use->ops[0] == address->result &&
                use->u.mem.access_bytes && last + use->u.mem.access_bytes <= size) {
                use->u.mem.flags |= IR_MEM_LOW_WRAM;
            }
        }
    }
}

// A word index and its next value address fixed displacements from the same near cursor
static int match_offset_index(const IrFunc *f, IrValId val, IrValId index, IrValId next,
                              int32_t step, int32_t *out_delta)
{
    const IrValue *v;
    const IrInst *def;
    int32_t c = 0;

    if (val == index) {
        *out_delta = 0;
        return 1;
    }

    if (val == next) {
        *out_delta = step;
        return 1;
    }

    if (val == IR_VAL_NONE || val >= f->value_count) {
        return 0;
    }

    v = &f->values[val];

    if (v->is_param || !v->def_inst || ir_type_bytes(v->type) != 2u || !ir_type_is_int(v->type)) {
        return 0;
    }

    def = v->def_inst;

    if (def->op == IR_ADD && def->op_count == 2u) {
        if (def->ops[0] == index && is_const_i16(f, def->ops[1], &c)) {
            *out_delta = c;
            return 1;
        }

        if (def->ops[1] == index && is_const_i16(f, def->ops[0], &c)) {
            *out_delta = c;
            return 1;
        }
    } else if (def->op == IR_SUB && def->op_count == 2u) {
        if (def->ops[0] == index && is_const_i16(f, def->ops[1], &c)) {
            *out_delta = -c;
            return 1;
        }
    }

    return 0;
}

static void reuse_near_cursor(IrFunc *f, const LoopInfo *loop, const IrInst *guard, const IrInst *original,
                              IrValId cursor, IrValId index, IrValId next, int32_t step)
{
    uint32_t bi;

    if (original->type != IR_PTR16 || ir_type_bytes(f->values[index].type) != 2u ||
        original->ops[1] != index) {
        return;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst;

        if (!ir_block_dominates(f, loop->header, bi)) {
            continue;
        }

        for (inst = block->first; inst; inst = inst->next) {
            int32_t index_delta = 0;
            uint32_t displacement;

            if (inst == original || inst->op != IR_PTR_ADD || inst->op_count != 2u ||
                inst->type != IR_PTR16 || inst->addr_space != original->addr_space ||
                inst->ops[0] != original->ops[0] ||
                inst->u.ptr_add.scale != original->u.ptr_add.scale ||
                !match_offset_index(f, inst->ops[1], index, next, step, &index_delta)) {
                continue;
            }

            displacement = (uint32_t)inst->u.ptr_add.imm_offset -
                           (uint32_t)original->u.ptr_add.imm_offset +
                           (uint32_t)index_delta * original->u.ptr_add.scale;

            mark_stack_cursor_accesses(f, loop, guard, index, inst);
            inst->ops[0] = cursor;
            inst->op_count = 1u;
            inst->u.ptr_add.flags &= ~IR_MEM_NOWRAP;
            inst->u.ptr_add.imm_offset = (int16_t)(uint16_t)displacement;
            inst->u.ptr_add.scale = 1u;

            if (inst->u.ptr_add.imm_offset == 0) {
                ir_func_replace_all_uses(f, inst->result, cursor);
            }
        }
    }
}

// Advance a wrapping word pointer when each iteration must access its element
// Is another byte array named by a symbol read or written at the same loop index?
static int shares_symbol_index(const IrFunc *f, const LoopInfo *loop, const IrInst *address, IrValId iv)
{
    uint32_t k;

    for (k = 0; k < loop->block_count; ++k) {
        const IrInst *other;

        for (other = f->blocks[loop->blocks[k]]->first; other; other = other->next) {
            const IrValue *base;

            if (other == address || other->op != IR_PTR_ADD || other->type != IR_PTR16 ||
                other->op_count != 2u || other->ops[1] != iv || other->u.ptr_add.scale != 1u ||
                other->ops[0] == address->ops[0]) {
                continue;
            }

            base = &f->values[other->ops[0]];

            if (!base->is_param && base->def_inst && base->def_inst->op == IR_SYM_ADDR &&
                (base->addr_space == AS_NEAR || base->addr_space == AS_LORAM)) {
                return 1;
            }
        }
    }

    return 0;
}

// Every use reads or writes memory through the address, rather than keeping it as a pointer
static int only_accessed_through(const IrFunc *f, IrValId address)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (!ir_inst_uses_value(inst, address)) {
                continue;
            }

            if (inst->op == IR_LOAD && inst->ops[0] == address) {
                continue;
            }

            if (inst->op == IR_STORE && inst->ops[0] == address && inst->ops[1] != address) {
                continue;
            }

            return 0;
        }
    }

    return 1;
}

// How far past a named object's address an index can reach. An index that only reads or
// writes the object stays inside it, so a bound looser than the object's size doesn't count
static uint64_t in_object_reach(const IrFunc *f, const IrInst *address, uint32_t limit)
{
    const IrInst *base = f->values[address->ops[0]].def_inst;
    uint32_t size;

    // Only a bound with a real known limit counts. With any count at all the cursor form stays,
    // since later passes can pair its byte reads into word reads
    if (!base || base->op != IR_SYM_ADDR || !base->u.sym.sym || base->u.sym.offset < 0 ||
        !f->parser || limit >= UINT16_MAX || !only_accessed_through(f, address->result)) {
        return limit;
    }

    size = ast_type_width(f->parser, base->u.sym.sym->type);

    if (size <= (uint32_t)base->u.sym.offset) {
        return limit;
    }

    size -= (uint32_t)base->u.sym.offset;
    return limit < size ? limit : size;
}

static int prefer_near_cursor(const IrFunc *f, const LoopInfo *loop, const IrInst *guard,
                              const IrInst *address, IrValId iv, int32_t step, IrOp cast_op)
{
    const IrValue *base = &f->values[address->ops[0]];
    const IrValue *limit;
    const IrBlock *header = f->blocks[loop->header];
    int32_t constant;

    if ((base->addr_space != AS_NEAR && base->addr_space != AS_LORAM) ||
        f->values[iv].type != IR_U16 || cast_op != IR_NOP || step != 1 ||
        address->u.ptr_add.imm_offset != 0 || !guard || guard->u.cmp.pred != IR_CMP_ULT ||
        guard->ops[0] != iv || header->last->u.cond_br.true_target != address->block_id ||
        !val_defined_outside_loop(f, guard->ops[1], loop->in_loop) ||
        is_const_i16(f, guard->ops[1], &constant)) {
        return 0;
    }

    // Two named arrays read by the same index share one register step instead of two pointers
    if (shares_symbol_index(f, loop, address, iv)) {
        return 0;
    }

    // A bounded index can use the symbol directly without another loop variable
    limit = &f->values[guard->ops[1]];

    return !base->known.valid || !limit->known.valid ||
           (uint64_t)base->known.umax +
               in_object_reach(f, address, (uint32_t)limit->known.umax) > 65536u;
}

// Both bit masks will use the same byte offset as a word array indexed by iv
static int shares_bit_index(const IrFunc *f, const LoopInfo *loop, IrValId iv)
{
    unsigned halves = 0;

    for (uint32_t k = 0; k < loop->block_count; ++k) {
        const IrBlock *block = f->blocks[loop->blocks[k]];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            const IrInst *index;
            int32_t value;

            if (inst->op != IR_SHL || inst->type != IR_U16 ||
                !is_const_i16(f, inst->ops[0], &value) || value != 1) {
                continue;
            }

            index = f->values[inst->ops[1]].def_inst;

            if (inst->ops[1] == iv) {
                halves |= 1u;
            } else if (index && (index->op == IR_OR || index->op == IR_ADD) &&
                       index->ops[0] == iv && is_const_i16(f, index->ops[1], &value) && value == 8) {
                halves |= 2u;
            }
        }
    }

    return halves == 3u;
}

// A bounded ROM index fits in X, so the loop need not carry a separate three-byte pointer
static int prefer_rom_index(const IrFunc *f, const LoopInfo *loop, const IrInst *guard, const IrInst *address,
                            IrValId iv, IrValId init, int32_t step)
{
    const IrInst *base = f->values[address->ops[0]].def_inst;
    int32_t bound;

    if (address->type != IR_PTR24 || address->addr_space != AS_ROM ||
        !base || base->op != IR_SYM_ADDR || !guard || guard->ops[0] != iv ||
        (guard->u.cmp.pred != IR_CMP_ULT && guard->u.cmp.pred != IR_CMP_SLT) ||
        step != 1) {
        return 0;
    }

    bound = nonnegative_word_bound(f, guard->ops[1]);

    // The unsigned guard bounds the slot in the body even with an unknown start
    if (nonnegative_word_bound(f, init) < 0 &&
        !(guard->u.cmp.pred == IR_CMP_ULT && f->values[iv].type == IR_U16 && bound > 0 && bound <= 8 &&
          address->block_id != guard->block_id && address->u.ptr_add.scale == 2u &&
          f->parser && f->parser->lut_synthesis_mode >= OPT_LUT_SMALL && shares_bit_index(f, loop, iv))) {
        return 0;
    }

    return bound > 0 && (uint64_t)(bound - 1) * address->u.ptr_add.scale <= UINT16_MAX;
}

static int cursor_step_matches_index(const IrFunc *f, const IrInst *address, const IrInst *guard,
                                     IrValId iv, IrOp cast, int32_t step)
{
    const IrKnown *range = &f->values[iv].known;
    uint32_t period = 1u << ir_type_bits(f->values[iv].type);
    uint32_t pointer_mask = address->type == IR_PTR16 ? UINT16_MAX : 0xffffffu;
    int signed_index = cast == IR_SEXT || (cast == IR_NOP && ir_type_is_signed(f->values[iv].type));
    int32_t low = signed_index ? -(int32_t)(period / 2u) : 0;
    int32_t high = low + (int32_t)period - 1;

    // A wrapped index still works when it moves the pointer by a whole address space
    if (((period * address->u.ptr_add.scale) & pointer_mask) == 0) {
        return 1;
    }

    if (range->valid && (!signed_index || range->signed_valid)) {
        int32_t min = signed_index ? range->min : (int32_t)range->umin;
        int32_t max = signed_index ? range->max : (int32_t)range->umax;

        if ((int64_t)min + step >= low && (int64_t)max + step <= high) {
            return 1;
        }
    }

    // A strict bound leaves room for one more step in the same integer type
    if (guard && guard->ops[0] == iv && f->values[guard->ops[1]].type == f->values[iv].type) {
        return (step == 1 && guard->u.cmp.pred == (signed_index ? IR_CMP_SLT : IR_CMP_ULT)) ||
               (step == -1 && guard->u.cmp.pred == (signed_index ? IR_CMP_SGT : IR_CMP_UGT));
    }

    return 0;
}

static int loop_has_volatile_memory(const IrFunc *f, const LoopInfo *loop)
{
    for (uint32_t i = 0; i < loop->block_count; ++i) {
        const IrBlock *block = f->blocks[loop->blocks[i]];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                return 1;
            }
        }
    }

    return 0;
}

typedef struct {
    IrInst *address;
    uint32_t scale;
    uint32_t byte_bias;
} SharedIndexUse;

// The block sits in a smaller loop nested inside this one
static int in_nested_loop(const LoopInfo *loops, uint32_t lcount, uint32_t which, IrBlockId block)
{
    for (uint32_t i = 0; i < lcount; ++i) {
        if (i != which && loops[i].in_loop[block] && loops[i].block_count < loops[which].block_count &&
            loops[which].in_loop[loops[i].header]) {
            return 1;
        }
    }

    return 0;
}

// Widest load or store through the address, or zero when something else uses it
static uint32_t shared_index_access(const IrFunc *f, const IrInst *address, int *needs_x)
{
    uint32_t widest = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *u = f->blocks[bi]->first; u; u = u->next) {
            int32_t constant;

            if (!ir_inst_uses_value(u, address->result)) {
                continue;
            }

            if (u->op == IR_LOAD && u->ops[0] == address->result) {
                if (u->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    return 0;
                }

                widest = u->u.mem.access_bytes > widest ? u->u.mem.access_bytes : widest;
            } else if (u->op == IR_STORE && u->ops[0] == address->result && u->ops[1] != address->result) {
                if (u->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    return 0;
                }

                // Storing zero becomes STZ, which has no Y-indexed form
                if (is_const_i16(f, u->ops[1], &constant) && constant == 0) {
                    *needs_x += 1;
                }

                widest = u->u.mem.access_bytes > widest ? u->u.mem.access_bytes : widest;
            } else {
                return 0;
            }
        }
    }

    return widest;
}

// A bit above the whole loop range adds a fixed bias to the array index
static uint32_t shared_index_bias(const IrFunc *f, IrValId index, IrValId iv, int32_t limit)
{
    const IrInst *inst = f->values[index].def_inst;
    int32_t bit;

    if (f->values[index].is_param || !inst || f->values[iv].type != IR_U16) {
        return 0;
    }

    if (inst->op == IR_ZEXT) {
        index = inst->ops[0];
        inst = f->values[index].def_inst;
    }

    if (f->values[index].is_param || !inst || inst->op != IR_OR || inst->type != IR_U16 ||
        !((inst->ops[0] == iv && is_const_i16(f, inst->ops[1], &bit)) ||
          (inst->ops[1] == iv && is_const_i16(f, inst->ops[0], &bit))) ||
        bit < limit || (bit & (bit - 1))) {
        return 0;
    }

    return (uint32_t)bit;
}

// Give arrays with the same element size one shared scaled index instead of a pointer each
static int share_static_indices(IrFunc *f, const Parser *p, LoopInfo *loops, uint32_t lcount, uint32_t which)
{
    LoopInfo *lp = &loops[which];
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    IrValList *pre_args;
    IrValList *latch_args;
    IrInst *guard;
    int changed = 0;

    if (!p || lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];
    guard = counted_loop_guard(f, lp);

    if (hdr->pred_count != 2u || !guard || !pre->last || !latch->last) {
        return 0;
    }

    pre_args = get_edge_args(pre, hdr->id);
    latch_args = get_edge_args(latch, hdr->id);

    if (!pre_args || !latch_args) {
        return 0;
    }

    for (uint32_t pi = 0; pi < hdr->param_count && pi < pre_args->count && pi < latch_args->count; ++pi) {
        IrValId iv = hdr->params[pi];
        IrValId init = pre_args->items[pi];
        IrValId next = latch_args->items[pi];
        IrInst *step = f->values[next].is_param ? NULL : f->values[next].def_inst;
        SharedIndexUse uses[16];
        uint32_t use_count = 0;
        uint32_t scales[3] = {0, 0, 0};
        uint32_t members[3] = {0, 0, 0};
        int needs_x[3] = {0, 0, 0};
        uint32_t group_count = 0;
        int32_t limit;
        int32_t amount;
        int32_t init_max;
        int descending;
        int usable = 1;

        if (!ir_type_is_int(f->values[iv].type) || ir_type_bytes(f->values[iv].type) > 2u ||
            !step || (step->op != IR_ADD && step->op != IR_SUB) ||
            step->op_count != 2u || !lp->in_loop[step->block_id] ||
            !((step->ops[0] == iv && is_const_i16(f, step->ops[1], &amount)) ||
              (step->op == IR_ADD && step->ops[1] == iv && is_const_i16(f, step->ops[0], &amount))) ||
            amount != 1 || guard->ops[0] != iv || !val_defined_outside_loop(f, init, lp->in_loop)) {
            continue;
        }

        descending = step->op == IR_SUB;
        init_max = nonnegative_word_bound(f, init);

        // A byte counter is always small, even when no range was recorded for it
        if (init_max < 0 && !ir_type_is_signed(f->values[init].type) && ir_type_bits(f->values[init].type) <= 8u) {
            init_max = 255;
        }

        // Even a start past the limit must scale without wrapping so the new guard still exits
        if (init_max < 0 || init_max > 16383) {
            continue;
        }

        if (descending) {
            // A signed countdown can reach -1 after its last access, then exits before wrapping
            if (guard->u.cmp.pred != IR_CMP_SGE || f->values[iv].type != IR_I16 ||
                nonnegative_word_bound(f, guard->ops[1]) < 0 ||
                !val_defined_outside_loop(f, guard->ops[1], lp->in_loop)) {
                continue;
            }

            limit = init_max + 1;
        } else if ((guard->u.cmp.pred != IR_CMP_ULT && guard->u.cmp.pred != IR_CMP_SLT) ||
                   !is_const_i16(f, guard->ops[1], &limit) || limit <= 0) {
            continue;
        }

        for (uint32_t k = 0; k < lp->block_count && usable; ++k) {
            IrBlock *b = f->blocks[lp->blocks[k]];

            // The header runs before the guard has checked the index, and a smaller inner loop
            // keeps its own pointers, which beat a reloaded index there
            if (b->id == hdr->id || in_nested_loop(loops, lcount, which, b->id)) {
                continue;
            }

            for (IrInst *inst = b->first; inst && usable; inst = inst->next) {
                const IrValue *base;
                IrOp cast_op;
                IrType idx_type;
                uint32_t bytes;
                uint32_t size;
                uint32_t bias = 0;
                int x_uses = 0;
                uint32_t g;

                if (inst->op != IR_PTR_ADD || inst->op_count != 2u || inst->result == IR_VAL_NONE ||
                    (inst->u.ptr_add.scale != 1u && inst->u.ptr_add.scale != 2u && inst->u.ptr_add.scale != 4u) ||
                    inst->u.ptr_add.imm_offset < 0) {
                    continue;
                }

                if (!match_iv_index(f, inst->ops[1], iv, &cast_op, &idx_type)) {
                    bias = shared_index_bias(f, inst->ops[1], iv, limit) * inst->u.ptr_add.scale;

                    if (!bias || (uint32_t)inst->u.ptr_add.imm_offset > (uint32_t)INT32_MAX - bias) {
                        continue;
                    }
                }

                base = &f->values[inst->ops[0]];

                if (base->is_param || !base->def_inst || base->def_inst->op != IR_SYM_ADDR ||
                    !base->def_inst->u.sym.sym || base->def_inst->u.sym.offset < 0 ||
                    base->def_inst->u.sym.is_func_adapter ||
                    !((inst->type == IR_PTR16 && (base->addr_space == AS_NEAR || base->addr_space == AS_LORAM)) ||
                      (inst->type == IR_PTR24 && base->addr_space == AS_ROM))) {
                    continue;
                }

                bytes = shared_index_access(f, inst, &x_uses);
                size = ast_type_width(p, base->def_inst->u.sym.sym->type);

                // Only an access the guard keeps inside its array can use absolute indexing
                if (!bytes || (uint64_t)base->def_inst->u.sym.offset + inst->u.ptr_add.imm_offset +
                              (uint64_t)(limit - 1) * inst->u.ptr_add.scale + bytes + bias > size ||
                    (uint64_t)limit * inst->u.ptr_add.scale > UINT16_MAX) {
                    continue;
                }

                if (inst->type == IR_PTR24) {
                    x_uses += 3;
                }

                for (g = 0; g < group_count && scales[g] != inst->u.ptr_add.scale; ++g) {
                }

                if (g == group_count) {
                    scales[group_count++] = inst->u.ptr_add.scale;
                }

                if (use_count == 16u) {
                    usable = 0;
                    break;
                }

                members[g] += 1;
                needs_x[g] += x_uses;
                uses[use_count].address = inst;
                uses[use_count].scale = inst->u.ptr_add.scale;
                uses[use_count].byte_bias = bias;
                ++use_count;
            }
        }

        // Only X and Y can hold a shared index, so the smallest third group keeps its own pointer
        if (usable && group_count == 3u) {
            uint32_t drop = 0;
            uint32_t kept = 0;

            for (uint32_t g = 1; g < 3u; ++g) {
                if (members[g] < members[drop] || (members[g] == members[drop] && scales[g] > scales[drop])) {
                    drop = g;
                }
            }

            for (uint32_t k = 0; k < use_count; ++k) {
                if (uses[k].scale != scales[drop]) {
                    uses[kept++] = uses[k];
                }
            }

            use_count = kept;

            for (uint32_t g = drop; g + 1u < 3u; ++g) {
                scales[g] = scales[g + 1u];
                members[g] = members[g + 1u];
                needs_x[g] = needs_x[g + 1u];
            }

            group_count = 2u;
        }

        // Sharing only pays when it replaces more pointers than it adds indices
        if (!usable || use_count <= group_count || (members[0] < 2u && members[1] < 2u)) {
            continue;
        }

        {
            IrValId indices[2] = {IR_VAL_NONE, IR_VAL_NONE};
            uint32_t y_group = UINT32_MAX;
            IrValId wide = init;

            if (f->values[init].type != IR_U16) {
                IrInst *extend = ir_inst_create(f, IR_ZEXT, IR_U16, AS_NONE);

                extend->ops[0] = init;
                extend->op_count = 1u;
                ir_block_insert_before(pre, pre->last, extend);
                f->values[extend->result].def_block = pre->id;
                wide = extend->result;
            }

            // The group that needs X least can use absolute Y addressing
            if (group_count == 2u) {
                y_group = needs_x[0] <= needs_x[1] ? 0u : 1u;
            }

            for (uint32_t g = 0; g < group_count; ++g) {
                IrInst *start;
                IrInst *advance;

                // The original word counter already is the index for byte arrays
                if (scales[g] == 1u && ir_type_bytes(f->values[iv].type) == 2u) {
                    indices[g] = iv;
                    continue;
                }

                start = ir_inst_create(f, IR_MUL, IR_U16, AS_NONE);
                advance = ir_inst_create(f, descending ? IR_SUB : IR_ADD, IR_U16, AS_NONE);
                start->ops[0] = wide;
                start->ops[1] = const_before_branch(f, pre, IR_U16, (uint16_t)scales[g]);
                start->op_count = 2u;
                ir_block_insert_before(pre, pre->last, start);
                f->values[start->result].def_block = pre->id;

                indices[g] = ir_block_add_param(f, hdr, IR_U16, AS_NONE);
                ir_vallist_push(f, pre_args, start->result);

                advance->ops[0] = indices[g];
                advance->ops[1] = IR_VAL_NONE;
                advance->op_count = 2u;
                ir_block_insert_before(f->blocks[step->block_id], step->next, advance);
                f->values[advance->result].def_block = step->block_id;
                ir_vallist_push(f, latch_args, advance->result);

                {
                    IrInst *scale_const = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);

                    scale_const->u.imm.u64 = scales[g];
                    ir_block_insert_before(f->blocks[step->block_id], advance, scale_const);
                    f->values[scale_const->result].def_block = step->block_id;
                    advance->ops[1] = scale_const->result;
                }
            }

            for (uint32_t k = 0; k < use_count; ++k) {
                IrInst *address = uses[k].address;
                uint32_t g = scales[0] == uses[k].scale ? 0u : 1u;

                IrInst *old_index = f->values[address->ops[1]].def_inst;

                address->ops[1] = indices[g];
                address->u.ptr_add.scale = 1u;
                address->u.ptr_add.imm_offset += (int32_t)uses[k].byte_bias;
                address->u.ptr_add.flags |= IR_MEM_IN_OBJECT;

                // Drop the old bias and its widening when they no longer have a reader
                if (uses[k].byte_bias) {
                    ir_func_recompute_uses(f);

                    while (old_index && old_index->block_id != IR_BLOCK_NONE &&
                           !f->values[old_index->result].use_count &&
                           (old_index->op == IR_ZEXT || old_index->op == IR_OR)) {
                        const IrValId input = old_index->ops[0];

                        ir_block_remove(f->blocks[old_index->block_id], old_index);
                        ir_func_recompute_uses(f);
                        old_index = old_index->op == IR_ZEXT ? f->values[input].def_inst : NULL;
                    }
                }

                if (g == y_group) {
                    address->u.ptr_add.flags |= IR_MEM_PREFER_Y;
                }
            }

            // Test one index directly when the old counter has no other reader. The Y index
            // compares without a load because it already sits in a register
            if (!descending) {
                uint32_t g = y_group != UINT32_MAX ? y_group : 0u;
                int only_counts = 1;

                ir_func_recompute_uses(f);

                for (uint32_t k = 0; k < lp->block_count; ++k) {
                    IrBlock *b = f->blocks[lp->blocks[k]];

                    for (IrInst *u = b->first; u;) {
                        IrInst *after = u->next;

                        if (u != step && u != guard && ir_inst_uses_value(u, iv)) {
                            if ((u->op == IR_ZEXT || u->op == IR_SEXT) && u->result != IR_VAL_NONE &&
                                f->values[u->result].use_count == 0u) {
                                ir_block_remove(b, u);
                            } else {
                                only_counts = 0;
                            }
                        }

                        u = after;
                    }
                }

                ir_func_recompute_uses(f);

                if (only_counts && f->values[iv].use_count == 2u && f->values[next].use_count == 1u) {
                    guard->u.cmp.pred = IR_CMP_ULT;
                    guard->ops[0] = indices[g];
                    guard->ops[1] = const_before_branch(f, pre, IR_U16, (uint16_t)((uint32_t)limit * scales[g]));
                    discard_unused_counter(f, iv, next, latch_args, pi, init);
                }
            }

            changed = 1;
            break;
        }
    }

    return changed;
}

// Match a loop-invariant ROM array base: @sym or (@sym + zext(u16_off) + imm) where @sym fits in 64 KiB
static int match_fixed_rom_u16_base(const IrFunc *f, const Parser *p, IrValId base_val,
                                    IrValId *out_sym_val, IrValId *out_u16_off, int32_t *out_imm)
{
    const IrValue *bv;
    const IrInst *sym_inst;
    IrValId sym_val;
    IrValId u16_off = IR_VAL_NONE;
    int32_t imm = 0;
    uint32_t obj_size;

    if (!p || base_val == IR_VAL_NONE || base_val >= f->value_count) {
        return 0;
    }

    bv = &f->values[base_val];

    if (bv->is_param || !bv->def_inst) {
        return 0;
    }

    if (bv->def_inst->op == IR_SYM_ADDR) {
        sym_val = base_val;
        sym_inst = bv->def_inst;
    } else if (bv->def_inst->op == IR_PTR_ADD && bv->def_inst->op_count == 2u &&
               bv->def_inst->u.ptr_add.scale == 1u) {
        const IrInst *pa = bv->def_inst;
        const IrValue *sv = &f->values[pa->ops[0]];
        const IrValue *iv = &f->values[pa->ops[1]];

        if (sv->is_param || !sv->def_inst || sv->def_inst->op != IR_SYM_ADDR) {
            return 0;
        }

        sym_val = pa->ops[0];
        sym_inst = sv->def_inst;
        imm = pa->u.ptr_add.imm_offset;

        if (iv->type == IR_U16 || iv->type == IR_U8) {
            u16_off = pa->ops[1];
        } else if (!iv->is_param && iv->def_inst && iv->def_inst->op == IR_ZEXT &&
                   iv->def_inst->op_count == 1u &&
                   (f->values[iv->def_inst->ops[0]].type == IR_U16 ||
                    f->values[iv->def_inst->ops[0]].type == IR_U8)) {
            u16_off = iv->def_inst->ops[0];
        } else {
            return 0;
        }
    } else {
        return 0;
    }

    if (sym_inst->addr_space != AS_ROM || sym_inst->u.sym.is_func_adapter ||
        !sym_inst->u.sym.sym || !sym_inst->u.sym.sym->type.array ||
        sym_inst->u.sym.offset != 0) {
        return 0;
    }

    obj_size = ast_type_width(p, sym_inst->u.sym.sym->type);

    if (obj_size == 0u || obj_size > 65536u) {
        return 0;
    }

    *out_sym_val = sym_val;
    *out_u16_off = u16_off;
    *out_imm = imm;
    return 1;
}

static int nearby_cursor_offset(const IrFunc *f, const IrInst *access, IrValId base, int32_t base_offset)
{
    const IrInst *first = f->values[base].def_inst;
    const IrInst *second = f->values[access->ops[0]].def_inst;
    int64_t gap;

    if (access->addr_space != AS_NEAR || !first || !second ||
        first->op != IR_SYM_ADDR || second->op != IR_SYM_ADDR ||
        !first->u.sym.sym || first->u.sym.sym != second->u.sym.sym ||
        first->addr_space != second->addr_space) {
        return 0;
    }

    gap = (int64_t)second->u.sym.offset + access->u.ptr_add.imm_offset -
          first->u.sym.offset - base_offset;
    return gap > 0 && gap <= 2 ? (int)gap : 0;
}

// One scaled dereference is cheaper than spilling a second counter across an indirect call
static int prefer_word_index_across_call(const IrFunc *f, const LoopInfo *loop, const IrInst *address)
{
    const IrValue *base = &f->values[address->ops[0]];

    if (address->type != IR_PTR16 || address->u.ptr_add.scale != 2u ||
        base->addr_space != AS_NEAR || !base->def_inst || base->def_inst->op != IR_SYM_ADDR ||
        f->values[address->result].use_count != 1u || !only_accessed_through(f, address->result)) {
        return 0;
    }

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        for (const IrInst *inst = f->blocks[loop->blocks[i]]->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL && inst->u.call.callee_val != IR_VAL_NONE) {
                return 1;
            }
        }
    }

    return 0;
}

static int run_strength_reduction_and_lftr(IrFunc *f, const Parser *p, LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    IrValList *pre_args;
    IrValList *latch_args;
    IrInst *guard;
    uint32_t pi;
    int changed = 0;
    int do_sr = !(p && p->no_strength_reduction);
    int do_lftr = !(p && p->no_index_elimination);

    if (!do_sr || lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    // Require header to have exactly 2 reachable preds: preheader and latch
    if (hdr->pred_count != 2u || hdr->param_count == 0) {
        return 0;
    }

    pre_args = get_edge_args(pre, hdr->id);
    latch_args = get_edge_args(latch, hdr->id);
    guard = counted_loop_guard(f, lp);

    if (!pre_args || !latch_args) {
        return 0;
    }

    // Scan header block params for basic affine IVs: iv = phi(init, iv +/- step)
    for (pi = 0; pi < hdr->param_count; ++pi) {
        IrValId iv = hdr->params[pi];
        IrValId init_v = pre_args->items[pi];
        IrValId next_v = latch_args->items[pi];
        const IrValue *nv;
        IrInst *step_inst;
        int32_t step = 0;
        uint32_t k;
        IrValId lftr_cursor = IR_VAL_NONE;
        IrValId lftr_base = IR_VAL_NONE;
        int32_t lftr_imm_off = 0;
        uint32_t lftr_scale = 0;
        IrOp cursor_cast = IR_NOP;
        IrType cursor_index_type = IR_VOID;
        int has_rom_x_iv = 0;
        int countdown = 0;

        if (ir_type_bytes(f->values[iv].type) > 2u || !ir_type_is_int(f->values[iv].type)) {
            continue;
        }

        if (!val_defined_outside_loop(f, init_v, lp->in_loop)) {
            continue;
        }

        nv = &f->values[next_v];

        if (nv->is_param || !nv->def_inst) {
            continue;
        }

        step_inst = nv->def_inst;

        if (step_inst->op == IR_ADD) {
            if (step_inst->ops[0] == iv && is_const_i16(f, step_inst->ops[1], &step) &&
                step != 0) {
                // iv + step
            } else if (step_inst->ops[1] == iv && is_const_i16(f, step_inst->ops[0], &step) &&
                       step != 0) {
                // step + iv
            } else {
                continue;
            }
        } else if (step_inst->op == IR_SUB) {
            int32_t raw_step = 0;

            if (step_inst->ops[0] == iv && is_const_i16(f, step_inst->ops[1], &raw_step) &&
                raw_step != 0) {
                step = -raw_step;
            } else {
                continue;
            }
        } else {
            continue;
        }

        // When an IV (step 1) feeds >= 2 scale-2 near-symbol accesses and its bound fits 16-bit
        // scaled (*2), LFTR the IV itself into iv2 = iv * 2 so all arrays share one index register
        if (do_lftr && step == 1 && ir_type_bytes(f->values[iv].type) == 2u &&
            hdr->last && hdr->last->op == IR_COND_BR) {
            const IrValue *cval = &f->values[hdr->last->ops[0]];
            IrInst *cmp_inst = (!cval->is_param && cval->def_inst &&
                                cval->def_inst->op == IR_CMP &&
                                cval->def_inst->block_id == hdr->id)
                                   ? cval->def_inst
                                   : NULL;

            if (cmp_inst && cmp_inst->ops[0] == iv &&
                (cmp_inst->u.cmp.pred == IR_CMP_ULT || cmp_inst->u.cmp.pred == IR_CMP_NE) &&
                val_defined_outside_loop(f, cmp_inst->ops[1], lp->in_loop)) {
                uint32_t scale2_uses = 0;
                uint32_t total_uses = 0;
                int32_t arr_max = 65535;
                int32_t init_c0 = 0;
                int exit_eq_lim = (cmp_inst->u.cmp.pred == IR_CMP_ULT &&
                                   is_const_i16(f, init_v, &init_c0) && init_c0 == 0);
                int has_outside_use = 0;
                int all_ok = 1;
                uint32_t bi2;

                for (bi2 = 0; bi2 < f->block_count && all_ok; ++bi2) {
                    const IrInst *u;

                    for (u = f->blocks[bi2]->first; u && all_ok; u = u->next) {
                        uint32_t oi;
                        int uses_iv = 0;

                        for (oi = 0; oi < u->op_count; ++oi) {
                            if (u->ops[oi] == iv) {
                                uses_iv = 1;
                                ++total_uses;
                            }
                        }

                        if (!uses_iv) {
                            continue;
                        }

                        if (u == step_inst || u == cmp_inst) {
                            continue;
                        }

                        if (!lp->in_loop[bi2] && exit_eq_lim) {
                            has_outside_use = 1;
                            continue;
                        }

                        if (lp->in_loop[bi2] && u->op == IR_PTR_ADD && u->type == IR_PTR16 &&
                            u->op_count == 2u && u->ops[1] == iv && u->u.ptr_add.scale == 2u &&
                            val_defined_outside_loop(f, u->ops[0], lp->in_loop)) {
                            const IrValue *bv = &f->values[u->ops[0]];

                            if (!bv->is_param && bv->def_inst &&
                                bv->def_inst->op == IR_SYM_ADDR && bv->addr_space != AS_DP) {
                                ++scale2_uses;

                                if (bv->def_inst->u.sym.sym &&
                                    bv->def_inst->u.sym.sym->type.array &&
                                    bv->def_inst->u.sym.sym->type.array != ~0u) {
                                    int32_t lim = (int32_t)bv->def_inst->u.sym.sym->type.array;

                                    if (lim < arr_max) {
                                        arr_max = lim;
                                    }
                                }

                                continue;
                            }
                        }

                        all_ok = 0;
                    }
                }

                // Check block exit edge args carrying iv (allowed if exit_eq_lim -> rewrite to limit)
                if (all_ok && scale2_uses >= 2u && arr_max <= 16383) {
                    uint32_t bi3;

                    for (bi3 = 0; bi3 < f->block_count && all_ok; ++bi3) {
                        const IrInst *term = f->blocks[bi3]->last;
                        uint32_t oi;

                        if (!term) {
                            continue;
                        }

                        if (term->op == IR_BR) {
                            for (oi = 0; oi < term->u.br.args.count; ++oi) {
                                if (term->u.br.args.items[oi] == iv) {
                                    if (!lp->in_loop[term->u.br.target] && exit_eq_lim) {
                                        has_outside_use = 1;
                                    } else {
                                        all_ok = 0;
                                    }
                                }
                            }
                        } else if (term->op == IR_COND_BR) {
                            for (oi = 0; oi < term->u.cond_br.true_args.count; ++oi) {
                                if (term->u.cond_br.true_args.items[oi] == iv) {
                                    if (!lp->in_loop[term->u.cond_br.true_target] && exit_eq_lim) {
                                        has_outside_use = 1;
                                    } else {
                                        all_ok = 0;
                                    }
                                }
                            }

                            for (oi = 0; oi < term->u.cond_br.false_args.count; ++oi) {
                                if (term->u.cond_br.false_args.items[oi] == iv) {
                                    if (!lp->in_loop[term->u.cond_br.false_target] && exit_eq_lim) {
                                        has_outside_use = 1;
                                    } else {
                                        all_ok = 0;
                                    }
                                }
                            }
                        }
                    }
                }

                if (all_ok && scale2_uses >= 2u && arr_max <= 16383) {
                    IrValId orig_lim = cmp_inst->ops[1];
                    IrInst *c1 = ir_inst_create(f, IR_CONST, f->values[iv].type, AS_NONE);
                    IrInst *init2 = ir_inst_create(f, IR_SHL, f->values[iv].type, AS_NONE);
                    IrInst *lim2 = ir_inst_create(f, IR_SHL, f->values[iv].type, AS_NONE);
                    IrInst *c2 = ir_inst_create(f, IR_CONST, f->values[iv].type, AS_NONE);
                    IrInst *next2 = ir_inst_create(f, IR_ADD, f->values[iv].type, AS_NONE);
                    IrValId iv2;

                    // Rewrite post-loop uses of unsigned [0..limit) IV to limit itself
                    if (has_outside_use) {
                        uint32_t bi3;

                        for (bi3 = 0; bi3 < f->block_count; ++bi3) {
                            IrInst *u;
                            uint32_t oi;

                            if (!lp->in_loop[bi3]) {
                                for (u = f->blocks[bi3]->first; u; u = u->next) {
                                    for (oi = 0; oi < u->op_count; ++oi) {
                                        if (u->ops[oi] == iv) {
                                            u->ops[oi] = orig_lim;
                                        }
                                    }
                                }
                            }

                            u = f->blocks[bi3]->last;

                            if (u && u->op == IR_BR && !lp->in_loop[u->u.br.target]) {
                                for (oi = 0; oi < u->u.br.args.count; ++oi) {
                                    if (u->u.br.args.items[oi] == iv) {
                                        u->u.br.args.items[oi] = orig_lim;
                                    }
                                }
                            } else if (u && u->op == IR_COND_BR) {
                                if (!lp->in_loop[u->u.cond_br.true_target]) {
                                    for (oi = 0; oi < u->u.cond_br.true_args.count; ++oi) {
                                        if (u->u.cond_br.true_args.items[oi] == iv) {
                                            u->u.cond_br.true_args.items[oi] = orig_lim;
                                        }
                                    }
                                }

                                if (!lp->in_loop[u->u.cond_br.false_target]) {
                                    for (oi = 0; oi < u->u.cond_br.false_args.count; ++oi) {
                                        if (u->u.cond_br.false_args.items[oi] == iv) {
                                            u->u.cond_br.false_args.items[oi] = orig_lim;
                                        }
                                    }
                                }
                            }
                        }
                    }

                    c1->u.imm.u64 = 1ULL;
                    ir_block_insert_before(pre, pre->last, c1);
                    f->values[c1->result].def_block = pre->id;

                    init2->ops[0] = init_v;
                    init2->ops[1] = c1->result;
                    init2->op_count = 2u;
                    ir_block_insert_before(pre, pre->last, init2);
                    f->values[init2->result].def_block = pre->id;

                    lim2->ops[0] = orig_lim;
                    lim2->ops[1] = c1->result;
                    lim2->op_count = 2u;
                    ir_block_insert_before(pre, pre->last, lim2);
                    f->values[lim2->result].def_block = pre->id;

                    iv2 = ir_block_add_param(f, hdr, f->values[iv].type, AS_NONE);
                    ir_vallist_push(f, pre_args, init2->result);

                    c2->u.imm.u64 = 2ULL;
                    ir_block_insert_before(latch, latch->last, c2);
                    f->values[c2->result].def_block = latch->id;

                    next2->ops[0] = iv2;
                    next2->ops[1] = c2->result;
                    next2->op_count = 2u;
                    ir_block_insert_before(latch, latch->last, next2);
                    f->values[next2->result].def_block = latch->id;
                    ir_vallist_push(f, latch_args, next2->result);

                    cmp_inst->ops[0] = iv2;
                    cmp_inst->ops[1] = lim2->result;

                    for (k = 0; k < lp->block_count; ++k) {
                        IrInst *u;

                        for (u = f->blocks[lp->blocks[k]]->first; u; u = u->next) {
                            if (u->op == IR_PTR_ADD && u->type == IR_PTR16 && u->op_count == 2u &&
                                u->ops[1] == iv && u->u.ptr_add.scale == 2u) {
                                u->ops[1] = iv2;
                                u->u.ptr_add.scale = 1u;
                            }
                        }
                    }

                    discard_unused_counter(f, iv, next_v, latch_args, pi, init_v);
                    changed = 1;
                    continue;
                }
            }
        }

        if ((!p || !p->no_known_values) && narrow_signed_iv_test(f, guard, iv, init_v, step)) {
            changed = 1;
        }

        // The next trip only runs for a nonzero count, so its pre-decrement cannot wrap
        if (step == -1 && f->values[iv].type == IR_U16 && latch->last->op == IR_COND_BR &&
            latch->last->u.cond_br.true_target == hdr->id &&
            latch->last->u.cond_br.false_target != hdr->id) {
            const IrInst *test = f->values[latch->last->ops[0]].def_inst;

            countdown = test && test->op == IR_BOOL && test->ops[0] == next_v;
        }

        if (step == -1 && f->values[iv].type == IR_U16 && step_inst->block_id != hdr->id &&
            hdr->last->op == IR_COND_BR &&
            lp->in_loop[hdr->last->u.cond_br.true_target] &&
            !lp->in_loop[hdr->last->u.cond_br.false_target]) {
            const IrInst *test = f->values[hdr->last->ops[0]].def_inst;

            countdown |= test && test->op == IR_BOOL && test->ops[0] == iv;
        }

        // Strength-reduce near/far IR_PTR_ADD(inv_base, iv or cast(iv), imm_offset, scale)
        for (k = 0; k < lp->block_count; ++k) {
            IrBlock *b = f->blocks[lp->blocks[k]];
            IrInst *inst = b->first;

            while (inst) {
                IrInst *next = inst->next;
                IrOp cast_op = IR_NOP;
                IrType idx_type = IR_VOID;
                int predecrement = countdown && inst->op == IR_PTR_ADD && inst->type == IR_PTR24 &&
                    inst->op_count == 2u && inst->u.ptr_add.scale > 1u &&
                    match_iv_index(f, inst->ops[1], next_v, &cast_op, &idx_type) && cast_op == IR_ZEXT;

                if (inst->op == IR_PTR_ADD &&
                    (inst->type == IR_PTR16 || inst->type == IR_PTR24) &&
                    inst->op_count == 2u &&
                    (predecrement || match_iv_index(f, inst->ops[1], iv, &cast_op, &idx_type)) &&
                    val_defined_outside_loop(f, inst->ops[0], lp->in_loop) &&
                    inst->u.ptr_add.scale >= 1u && inst->u.ptr_add.scale <= 256u) {
                    int32_t delta = step * (int32_t)inst->u.ptr_add.scale;

                    // A shared loop index already addresses this access through X or Y
                    if (inst->u.ptr_add.flags & IR_MEM_IN_OBJECT) {
                        inst = next;
                        continue;
                    }

                    // A byte array element read inside an inner loop indexes off the counter as
                    // cheaply as a cursor would, without stepping one more pointer every pass
                    if (inst->type == IR_PTR16 && inst->u.ptr_add.scale == 1u &&
                        inst->u.ptr_add.imm_offset == 0 &&
                        f->blocks[inst->block_id]->loop_depth > hdr->loop_depth &&
                        !f->values[inst->ops[0]].is_param && f->values[inst->ops[0]].def_inst &&
                        f->values[inst->ops[0]].def_inst->op == IR_SYM_ADDR &&
                        (f->values[inst->ops[0]].addr_space == AS_NEAR ||
                         f->values[inst->ops[0]].addr_space == AS_LORAM)) {
                        inst = next;
                        continue;
                    }

                    if ((!p || !p->no_indexed_operands) &&
                        (prefer_rom_index(f, lp, guard, inst, iv, init_v, step) ||
                         prefer_word_index_across_call(f, lp, inst))) {
                        inst = next;
                        continue;
                    }

                    if (!predecrement && !cursor_step_matches_index(f, inst, guard, iv, cast_op, step)) {
                        inst = next;
                        continue;
                    }

                    // Keep scale-1 near symbol accesses indexed (a:sym,x) when IV cannot be LFTR'd
                    if (inst->type == IR_PTR16 && inst->u.ptr_add.scale == 1u &&
                        (cast_op == IR_NOP ||
                         ir_type_bytes(idx_type) == ir_type_bytes(f->values[iv].type))) {
                        const IrValue *bv = &f->values[inst->ops[0]];
                        int is_near_sym = (!bv->is_param && bv->def_inst &&
                                           bv->def_inst->op == IR_SYM_ADDR &&
                                           bv->addr_space != AS_DP);

                        if (is_near_sym) {
                            int32_t init_c = 0;
                            int32_t lim_c = 0;
                            int lftr_possible = 0;

                            ir_func_recompute_uses(f);

                            if (do_lftr && step > 0 && f->values[iv].use_count <= 3u &&
                                hdr->last && hdr->last->op == IR_COND_BR &&
                                is_const_i16(f, init_v, &init_c)) {
                                const IrValue *cv = &f->values[hdr->last->ops[0]];

                                if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_CMP &&
                                    cv->def_inst->ops[0] == iv &&
                                    is_const_i16(f, cv->def_inst->ops[1], &lim_c)) {
                                    lftr_possible = 1;
                                }
                            }

                            // A byte index already steps in one instruction and needs no saved base across calls
                            if (delta == 1 && lftr_possible && inst->u.ptr_add.imm_offset == 0) {
                                inst = next;
                                continue;
                            }

                            if (!lftr_possible && !prefer_near_cursor(f, lp, guard, inst, iv, step, cast_op)) {
                                inst = next;
                                continue;
                            }
                        }
                    }

                    if (delta >= -16384 && delta <= 16384 && delta != 0) {
                        IrValId init_idx = init_v;
                        IrInst *init_ptr;
                        IrValId cursor;
                        IrInst *next_ptr;

                        if (!predecrement && (!p || !p->no_indexed_operands) && inst->type == IR_PTR24 &&
                            (inst->addr_space == AS_ROM || inst->addr_space == AS_FAR) &&
                            only_accessed_through(f, inst->result)) {
                            IrValId rom_sym = IR_VAL_NONE;
                            IrValId base_u16 = IR_VAL_NONE;
                            int32_t base_imm = 0;
                            int32_t init_c = 0;

                            if (match_fixed_rom_u16_base(f, p, inst->ops[0], &rom_sym, &base_u16, &base_imm) &&
                                is_const_i16(f, init_v, &init_c) && init_c >= 0 &&
                                base_imm >= 0 && inst->u.ptr_add.imm_offset >= 0) {
                                int64_t total_const = (int64_t)base_imm +
                                                      (int64_t)inst->u.ptr_add.imm_offset +
                                                      (int64_t)init_c * (int64_t)inst->u.ptr_add.scale;

                                if (total_const >= 0 && total_const <= 65535) {
                                    IrValId init_off;
                                    IrValId idx_iv;
                                    IrValId step_const;
                                    IrInst *next_idx;
                                    IrInst *zext_idx;

                                    if (base_u16 == IR_VAL_NONE) {
                                        init_off = const_before_branch(f, pre, IR_U16, (uint16_t)total_const);
                                    } else {
                                        if (f->values[base_u16].type != IR_U16) {
                                            IrInst *widen = ir_inst_create(f, IR_ZEXT, IR_U16, AS_NONE);

                                            widen->ops[0] = base_u16;
                                            widen->op_count = 1u;
                                            ir_block_insert_before(pre, pre->last, widen);
                                            f->values[widen->result].def_block = pre->id;
                                            base_u16 = widen->result;
                                        }

                                        if (total_const != 0) {
                                            IrValId cval = const_before_branch(f, pre, IR_U16, (uint16_t)total_const);
                                            IrInst *add_i = ir_inst_create(f, IR_ADD, IR_U16, AS_NONE);

                                            add_i->ops[0] = base_u16;
                                            add_i->ops[1] = cval;
                                            add_i->op_count = 2u;
                                            ir_block_insert_before(pre, pre->last, add_i);
                                            f->values[add_i->result].def_block = pre->id;
                                            init_off = add_i->result;
                                        } else {
                                            init_off = base_u16;
                                        }
                                    }

                                    idx_iv = ir_block_add_param(f, hdr, IR_U16, AS_NONE);
                                    ir_vallist_push(f, pre_args, init_off);

                                    step_const = const_before_branch(f, latch, IR_U16,
                                                                     (uint16_t)(delta > 0 ? delta : -delta));
                                    next_idx = ir_inst_create(f, delta > 0 ? IR_ADD : IR_SUB, IR_U16, AS_NONE);
                                    next_idx->ops[0] = idx_iv;
                                    next_idx->ops[1] = step_const;
                                    next_idx->op_count = 2u;
                                    ir_block_insert_before(latch, latch->last, next_idx);
                                    f->values[next_idx->result].def_block = latch->id;
                                    ir_vallist_push(f, latch_args, next_idx->result);

                                    zext_idx = ir_inst_create(f, IR_ZEXT, IR_I32, AS_NONE);
                                    zext_idx->ops[0] = idx_iv;
                                    zext_idx->op_count = 1u;
                                    ir_block_insert_before(b, inst, zext_idx);
                                    f->values[zext_idx->result].def_block = b->id;

                                    inst->ops[0] = rom_sym;
                                    inst->ops[1] = zext_idx->result;
                                    inst->op_count = 2u;
                                    inst->addr_space = AS_ROM;
                                    f->values[inst->result].addr_space = AS_ROM;
                                    inst->u.ptr_add.imm_offset = 0;
                                    inst->u.ptr_add.scale = 1u;
                                    inst->u.ptr_add.flags |= IR_MEM_IN_OBJECT;
                                    has_rom_x_iv = 1;
                                    changed = 1;
                                    inst = next;
                                    continue;
                                }
                            }
                        }

                        if ((!p || !p->no_indexed_operands) && inst->type == IR_PTR16 &&
                            lftr_cursor != IR_VAL_NONE && inst->u.ptr_add.scale == lftr_scale &&
                            cast_op == cursor_cast && idx_type == cursor_index_type &&
                            f->values[lftr_cursor].addr_space == inst->addr_space) {
                            int gap = nearby_cursor_offset(f, inst, lftr_base, lftr_imm_off);

                            if (gap && only_accessed_through(f, inst->result)) {
                                // Use an instruction's displacement for the neighboring field
                                inst->ops[0] = lftr_cursor;
                                inst->op_count = 1u;
                                inst->u.ptr_add.imm_offset = gap;
                                inst->u.ptr_add.scale = 1u;
                                inst->u.ptr_add.flags |= IR_MEM_CURSOR_FIELD;
                                changed = 1;
                                inst = next;
                                continue;
                            }
                        }

                        if (predecrement) {
                            IrValId one = const_before_branch(f, pre, IR_U16, 1u);

                            init_idx = insert_count_op(f, pre, pre->last, IR_SUB, IR_U16, init_v, one);
                        }

                        if (cast_op != IR_NOP) {
                            IrInst *cinst = ir_inst_create(f, cast_op, idx_type, AS_NONE);

                            cinst->ops[0] = init_idx;
                            cinst->op_count = 1u;
                            ir_block_insert_before(pre, pre->last, cinst);
                            f->values[cinst->result].def_block = pre->id;
                            init_idx = cinst->result;
                        }

                        // Materialize initial pointer in preheader: base + init * scale + imm_off
                        init_ptr = ir_inst_create(f, IR_PTR_ADD, inst->type, inst->addr_space);
                        init_ptr->ops[0] = inst->ops[0];
                        init_ptr->ops[1] = init_idx;
                        init_ptr->op_count = 2u;
                        init_ptr->u.ptr_add.imm_offset = inst->u.ptr_add.imm_offset;
                        init_ptr->u.ptr_add.scale = inst->u.ptr_add.scale;
                        ir_block_insert_before(pre, pre->last, init_ptr);
                        f->values[init_ptr->result].def_block = pre->id;

                        // Add pointer cursor block param to header
                        cursor = ir_block_add_param(f, hdr, inst->type, inst->addr_space);
                        ir_vallist_push(f, pre_args, init_ptr->result);

                        // Advance pointer cursor in latch: cursor + delta
                        next_ptr = ir_inst_create(f, IR_PTR_ADD, inst->type, inst->addr_space);
                        next_ptr->ops[0] = cursor;
                        next_ptr->op_count = 1u;
                        next_ptr->u.ptr_add.imm_offset = delta;
                        next_ptr->u.ptr_add.scale = 1u;
                        ir_block_insert_before(latch, latch->last, next_ptr);
                        f->values[next_ptr->result].def_block = latch->id;
                        ir_vallist_push(f, latch_args, next_ptr->result);

                        // Remember near candidate for LFTR
                        if (lftr_cursor == IR_VAL_NONE && inst->type == IR_PTR16) {
                            lftr_cursor = cursor;
                            lftr_base = inst->ops[0];
                            lftr_imm_off = inst->u.ptr_add.imm_offset;
                            lftr_scale = inst->u.ptr_add.scale;
                            cursor_cast = cast_op;
                            cursor_index_type = idx_type;
                        }

                        mark_stack_cursor_accesses(f, lp, guard, iv, inst);
                        reuse_near_cursor(f, lp, guard, inst, cursor, iv, next_v, step);
                        ir_func_replace_all_uses(f, inst->result, cursor);
                        f->values[inst->result].def_inst = NULL;
                        ir_block_remove(b, inst);
                        changed = 1;
                    }
                }

                inst = next;
            }
        }

        // When a ROM symbol IV requires X, steer the companion near cursor to Y so both stay in registers
        if (has_rom_x_iv && lftr_cursor != IR_VAL_NONE) {
            for (k = 0; k < lp->block_count; ++k) {
                IrBlock *b = f->blocks[lp->blocks[k]];

                for (IrInst *u = b->first; u; u = u->next) {
                    if ((u->op == IR_LOAD || u->op == IR_STORE) && u->u.mem.access_bytes <= 2u) {
                        IrValId ptr = u->ops[0];
                        const IrValue *pv = &f->values[ptr];

                        if (ptr == lftr_cursor ||
                            (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_PTR_ADD &&
                             pv->def_inst->op_count == 1u && pv->def_inst->ops[0] == lftr_cursor)) {
                            u->u.mem.flags |= IR_MEM_PREFER_Y;
                        }
                    }
                }
            }
        }

        // The base address identifies index zero only if the descending span fits in a bank
        if (do_lftr && lftr_cursor != IR_VAL_NONE && guard && step == -1 &&
            !lftr_imm_off && f->values[iv].type == IR_I16 && guard->ops[0] == iv &&
            guard->u.cmp.pred == IR_CMP_SGT) {
            int32_t maximum = counted_index_max(f, init_v);
            int32_t end;

            ir_func_recompute_uses(f);

            if (maximum >= 0 && (uint32_t)maximum * lftr_scale < 65536u &&
                f->values[iv].use_count == 2u && is_const_i16(f, guard->ops[1], &end) && !end) {
                guard->u.cmp.pred = IR_CMP_NE;
                guard->ops[0] = lftr_cursor;
                guard->ops[1] = lftr_base;
                discard_unused_counter(f, iv, next_v, latch_args, pi, init_v);
                changed = 1;
            }
        }

        // LFTR: if iv is now only used by step_inst and header's exit compare, compare cursor
        if (do_lftr && lftr_cursor != IR_VAL_NONE && guard && step > 0) {
            int32_t init_c = 0;
            int32_t limit_c = 0;

            ir_func_recompute_uses(f);

            if (ir_type_bytes(f->values[iv].type) == 2u && f->values[iv].use_count == 2u &&
                guard->ops[0] == iv && f->values[guard->ops[1]].type == f->values[iv].type &&
                ((guard->u.cmp.pred == IR_CMP_SLT && f->values[iv].type == IR_I16) ||
                 guard->u.cmp.pred == IR_CMP_ULT || guard->u.cmp.pred == IR_CMP_NE) &&
                is_const_i16(f, init_v, &init_c) && is_const_i16(f, guard->ops[1], &limit_c) &&
                (guard->u.cmp.pred != IR_CMP_ULT || init_c >= 0)) {
                int64_t span = (int64_t)limit_c - (int64_t)init_c;
                int64_t end_offset = lftr_imm_off + (int64_t)limit_c * lftr_scale;

                if (span > 0 && (span % step) == 0 &&
                    span * lftr_scale < 65536 && end_offset >= INT32_MIN &&
                    end_offset <= INT32_MAX) {
                    IrInst *end_ptr = ir_inst_create(f, IR_PTR_ADD, IR_PTR16,
                                                     f->values[lftr_cursor].addr_space);

                    end_ptr->ops[0] = lftr_base;
                    end_ptr->op_count = 1u;
                    end_ptr->u.ptr_add.imm_offset = (int32_t)end_offset;
                    end_ptr->u.ptr_add.scale = 1u;
                    ir_block_insert_before(pre, pre->last, end_ptr);
                    f->values[end_ptr->result].def_block = pre->id;

                    guard->u.cmp.pred = IR_CMP_NE;
                    guard->ops[0] = lftr_cursor;
                    guard->ops[1] = end_ptr->result;

                    discard_unused_counter(f, iv, next_v, latch_args, pi, init_v);
                    changed = 1;
                }
            }
        }
    }

    return changed;
}

// The object and offset a near address names when it is a fixed place inside a declared object
static int symbol_place(const IrFunc *f, IrValId value, const Symbol **out_sym, int64_t *out_offset)
{
    const IrValue *v = &f->values[value];
    const IrInst *def = v->is_param ? NULL : v->def_inst;
    int64_t extra = 0;

    // A fresh cursor starts at base + constant * scale + offset
    if (def && def->op == IR_PTR_ADD && (def->op_count == 1u || def->op_count == 2u)) {
        int32_t index = 0;

        if (def->op_count == 2u && !is_const_i16(f, def->ops[1], &index)) {
            return 0;
        }

        extra = def->u.ptr_add.imm_offset + (int64_t)index * def->u.ptr_add.scale;
        v = &f->values[def->ops[0]];
        def = v->is_param ? NULL : v->def_inst;
    }

    if (!def || def->op != IR_SYM_ADDR || !def->u.sym.sym || def->u.sym.str || def->u.sym.is_func_adapter ||
        (v->addr_space != AS_NEAR && v->addr_space != AS_LORAM)) {
        return 0;
    }

    *out_sym = def->u.sym.sym;
    *out_offset = (int64_t)def->u.sym.offset + extra;
    return 1;
}

// How a cursor value is used, checked before anything is rewritten
typedef struct
{
    const Symbol *sym;
    int64_t base_offset; // Where the counter's zero sits inside the object
    uint32_t size;
    int is_loram;
} SymbolCursorCheck;

// An access through the cursor plus offset must land inside the object, like the C access it came from
static int symbol_cursor_access_ok(const SymbolCursorCheck *check, const IrInst *use, int64_t offset)
{
    int64_t start = check->base_offset + offset;

    if (use->u.mem.flags & IR_MEM_MMIO) {
        return 0;
    }

    // A volatile low RAM access keeps its address wrapping inside the bank
    if (check->is_loram && (use->u.mem.flags & IR_MEM_VOLATILE)) {
        return 0;
    }

    return start >= 0 && start + (int64_t)use->u.mem.access_bytes <= (int64_t)check->size;
}

// How many branch arguments of a terminator are this value
static uint32_t terminator_uses(const IrInst *term, IrValId value)
{
    uint32_t count = 0;

    if (term->op == IR_BR) {
        for (uint32_t k = 0; k < term->u.br.args.count; ++k) {
            count += term->u.br.args.items[k] == value;
        }
    } else if (term->op == IR_COND_BR) {
        for (uint32_t k = 0; k < term->u.cond_br.true_args.count; ++k) {
            count += term->u.cond_br.true_args.items[k] == value;
        }

        for (uint32_t k = 0; k < term->u.cond_br.false_args.count; ++k) {
            count += term->u.cond_br.false_args.items[k] == value;
        }

        count += term->ops[0] == value;
    }

    return count;
}

// Every use of a cursor value is a field access, its step, or a test against the same object
static int symbol_cursor_uses_ok(const IrFunc *f, const SymbolCursorCheck *check, IrValId value,
                                 const IrInst *step, const IrInst *latch_branch, const IrValList *latch_args,
                                 uint32_t position)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *use = f->blocks[bi]->first; use; use = use->next) {
            if (!ir_inst_uses_value(use, value) || use == step) {
                continue;
            }

            if (use->op == IR_LOAD && use->ops[0] == value) {
                if (!symbol_cursor_access_ok(check, use, 0)) {
                    return 0;
                }

                continue;
            }

            if (use->op == IR_STORE && use->ops[0] == value && use->ops[1] != value) {
                if (!symbol_cursor_access_ok(check, use, 0)) {
                    return 0;
                }

                continue;
            }

            // A field: every access through it must stay inside the object
            if (use->op == IR_PTR_ADD && use->op_count == 1u && use->ops[0] == value &&
                !(use->u.ptr_add.flags & IR_MEM_INDEX_WRAP)) {
                IrValId field = use->result;

                for (uint32_t bj = 0; bj < f->block_count; ++bj) {
                    for (const IrInst *access = f->blocks[bj]->first; access; access = access->next) {
                        if (!ir_inst_uses_value(access, field)) {
                            continue;
                        }

                        if (!((access->op == IR_LOAD && access->ops[0] == field) ||
                              (access->op == IR_STORE && access->ops[0] == field && access->ops[1] != field)) ||
                            !symbol_cursor_access_ok(check, access, use->u.ptr_add.imm_offset)) {
                            return 0;
                        }
                    }
                }

                continue;
            }

            // A pointer test against another place in the same object compares offsets instead
            if (use->op == IR_CMP && use->op_count == 2u && (use->ops[0] == value) != (use->ops[1] == value)) {
                IrValId other = use->ops[0] == value ? use->ops[1] : use->ops[0];
                const Symbol *other_sym;
                int64_t other_offset;
                int64_t relative;
                IrCmpPred pred = use->u.cmp.pred;

                if (pred != IR_CMP_EQ && pred != IR_CMP_NE && pred != IR_CMP_ULT && pred != IR_CMP_ULE &&
                    pred != IR_CMP_UGT && pred != IR_CMP_UGE) {
                    return 0;
                }

                if (!symbol_place(f, other, &other_sym, &other_offset) || other_sym != check->sym) {
                    return 0;
                }

                relative = other_offset - check->base_offset;

                if (relative < 0 || relative > (int64_t)check->size) {
                    return 0;
                }

                continue;
            }

            // The loop's own back edge carries the stepped cursor, and no other edge carries either value
            if (use == latch_branch && latch_args->items[position] == value &&
                terminator_uses(use, value) == 1u) {
                continue;
            }

            return 0;
        }
    }

    return 1;
}

// Point the uses of a cursor value at the object plus an offset counter
static void rewrite_symbol_cursor_uses(IrFunc *f, const SymbolCursorCheck *check, IrValId value,
                                       IrValId counter, IrValId symbol, const IrInst *step,
                                       const IrInst *latch_branch)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *use = block->first; use; use = use->next) {
            if (use == step || use == latch_branch || !ir_inst_uses_value(use, value)) {
                continue;
            }

            if (use->op == IR_PTR_ADD) {
                // The field keeps its displacement, which now sits in the operand
                use->ops[0] = symbol;
                use->ops[1] = counter;
                use->op_count = 2u;
                use->u.ptr_add.scale = 1u;
                use->u.ptr_add.flags &= ~(uint32_t)IR_MEM_CURSOR_FIELD;
                continue;
            }

            if (use->op == IR_LOAD || use->op == IR_STORE) {
                IrInst *address = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, f->values[value].addr_space);

                address->ops[0] = symbol;
                address->ops[1] = counter;
                address->op_count = 2u;
                address->u.ptr_add.scale = 1u;
                ir_block_insert_before(block, use, address);
                f->values[address->result].def_block = block->id;
                use->ops[0] = address->result;
                continue;
            }

            if (use->op == IR_CMP) {
                int left = use->ops[0] == value;
                IrValId other = left ? use->ops[1] : use->ops[0];
                const Symbol *other_sym;
                int64_t other_offset;
                IrInst *constant = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);

                symbol_place(f, other, &other_sym, &other_offset);
                constant->u.imm.u64 = (uint16_t)(other_offset - check->base_offset);
                ir_block_insert_before(block, use, constant);
                f->values[constant->result].def_block = block->id;
                use->ops[left ? 0 : 1] = counter;
                use->ops[left ? 1 : 0] = constant->result;
            }
        }
    }
}

// Whether a load or store reaches a cursor value through a nonzero field offset
static int symbol_cursor_has_field(const IrFunc *f, IrValId value)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *access = f->blocks[bi]->first; access; access = access->next) {
            const IrValue *address;

            if (access->op != IR_LOAD && access->op != IR_STORE) {
                continue;
            }

            address = &f->values[access->ops[0]];

            if (!address->is_param && address->def_inst && address->def_inst->op == IR_PTR_ADD &&
                address->def_inst->op_count == 1u && address->def_inst->ops[0] == value &&
                address->def_inst->u.ptr_add.imm_offset != 0) {
                return 1;
            }
        }
    }

    return 0;
}

// How many instructions anywhere use a value
static uint32_t value_user_count(const IrFunc *f, IrValId value)
{
    uint32_t count = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *use = f->blocks[bi]->first; use; use = use->next) {
            count += ir_inst_uses_value(use, value) ? 1u : 0u;
        }
    }

    return count;
}

// A cursor over a declared object that can step an offset instead
typedef struct
{
    uint32_t position; // Header parameter
    SymbolCursorCheck check;
    IrValId symbol;
    int64_t start; // Offset of the first element from the counter's zero
    int32_t delta;
    int has_field;
    IrValId counter; // Set once converted
    IrValId stepped;
} SymbolCursor;

// A near cursor that walks a declared object steps a byte offset instead, so each access names the
// object in its operand (a:.loword(table+field),x). This costs the same as the cursor and keeps
// every operand a fixed place in a known object, which interrupt handlers need for their addressing.
// Tables walked in step share one offset counter
static int index_symbol_cursors(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    IrValList *pre_args;
    IrValList *latch_args;
    SymbolCursor found[8];
    uint32_t found_count = 0;
    uint32_t param_count;
    int changed = 0;

    if (!f->parser || lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    if (hdr->pred_count != 2u || !pre->last || !latch->last) {
        return 0;
    }

    pre_args = get_edge_args(pre, hdr->id);
    latch_args = get_edge_args(latch, hdr->id);

    if (!pre_args || !latch_args) {
        return 0;
    }

    ir_func_recompute_uses(f);
    param_count = hdr->param_count;

    for (uint32_t pi = 0; pi < param_count && pi < pre_args->count && pi < latch_args->count &&
                          found_count < 8u; ++pi) {
        IrValId cursor = hdr->params[pi];
        IrValId init = pre_args->items[pi];
        IrValId next = latch_args->items[pi];
        const IrValue *cv = &f->values[cursor];
        const IrInst *step = f->values[next].is_param ? NULL : f->values[next].def_inst;
        SymbolCursor *candidate = &found[found_count];
        const IrInst *sym_def;
        int64_t start;

        if (cv->type != IR_PTR16 || (cv->addr_space != AS_NEAR && cv->addr_space != AS_LORAM) || !step ||
            step->op != IR_PTR_ADD || step->op_count != 1u || step->ops[0] != cursor ||
            step->u.ptr_add.imm_offset == 0 || step->u.ptr_add.imm_offset < -16384 ||
            step->u.ptr_add.imm_offset > 16384 || !symbol_place(f, init, &candidate->check.sym, &start)) {
            continue;
        }

        // The object's own address anchors the counter at its first byte
        sym_def = f->values[init].def_inst;

        if (sym_def->op == IR_PTR_ADD) {
            sym_def = f->values[sym_def->ops[0]].def_inst;
        }

        candidate->position = pi;
        candidate->symbol = sym_def->result;
        candidate->check.base_offset = sym_def->u.sym.offset;
        candidate->check.size = ast_type_width(f->parser, candidate->check.sym->type);
        candidate->check.is_loram = f->values[candidate->symbol].addr_space == AS_LORAM;
        candidate->start = start - candidate->check.base_offset;
        candidate->delta = step->u.ptr_add.imm_offset;
        candidate->counter = IR_VAL_NONE;
        candidate->stepped = IR_VAL_NONE;

        if (candidate->check.size == 0u || candidate->check.size > 0xFFFFu ||
            ast_function_type(candidate->check.sym->type) ||
            f->values[candidate->symbol].addr_space != cv->addr_space || candidate->start < 0 ||
            candidate->start > (int64_t)candidate->check.size ||
            !symbol_cursor_uses_ok(f, &candidate->check, cursor, step, latch->last, latch_args, pi) ||
            !symbol_cursor_uses_ok(f, &candidate->check, next, NULL, latch->last, latch_args, pi)) {
            continue;
        }

        candidate->has_field = symbol_cursor_has_field(f, cursor) || symbol_cursor_has_field(f, next);
        ++found_count;
    }

    // Cursors whose stepped value has other readers go first, so the rest can share their counters
    for (uint32_t k = 0; k < 2u * found_count; ++k) {
        SymbolCursor *cursor_info = &found[k % found_count];
        uint32_t pi = cursor_info->position;
        IrValId cursor = hdr->params[pi];
        IrValId init = pre_args->items[pi];
        IrValId next = latch_args->items[pi];
        IrInst *step_inst;
        IrBlock *step_block;
        const SymbolCursor *partner = NULL;
        int back_edge_only;
        int in_step = 0;

        if (cursor_info->counter != IR_VAL_NONE || next == init) {
            continue;
        }

        back_edge_only = value_user_count(f, next) == 1u;

        if ((k < found_count) == back_edge_only) {
            continue;
        }

        step_inst = f->values[next].def_inst;
        step_block = f->blocks[step_inst->block_id];

        // Tables walked in step can share one counter, which frees an index register
        for (uint32_t j = 0; j < found_count; ++j) {
            if (&found[j] != cursor_info && found[j].start == cursor_info->start &&
                found[j].delta == cursor_info->delta) {
                in_step = 1;

                if (found[j].counter != IR_VAL_NONE && !partner) {
                    partner = &found[j];
                }
            }
        }

        // Outside handlers, a pointer only read or written at its own address can use (dp) addressing
        // without an index register, so it stays a pointer unless it shares a counter
        if (!f->is_interrupt && !cursor_info->has_field && !in_step) {
            continue;
        }

        if (partner && back_edge_only) {
            // Only the back edge reads the stepped cursor, so the partner's counter serves both
            cursor_info->counter = partner->counter;
            cursor_info->stepped = partner->stepped;
            rewrite_symbol_cursor_uses(f, &cursor_info->check, cursor, cursor_info->counter,
                                       cursor_info->symbol, step_inst, latch->last);
        } else {
            int32_t delta = cursor_info->delta;
            IrInst *amount = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);
            IrInst *advance = ir_inst_create(f, delta > 0 ? IR_ADD : IR_SUB, IR_U16, AS_NONE);

            cursor_info->counter = ir_block_add_param(f, hdr, IR_U16, AS_NONE);
            ir_vallist_push(f, pre_args, const_before_branch(f, pre, IR_U16, (uint16_t)cursor_info->start));

            amount->u.imm.u64 = (uint16_t)(delta > 0 ? delta : -delta);
            ir_block_insert_before(step_block, step_inst, amount);
            f->values[amount->result].def_block = step_block->id;

            advance->ops[0] = cursor_info->counter;
            advance->ops[1] = amount->result;
            advance->op_count = 2u;
            ir_block_insert_before(step_block, step_inst, advance);
            f->values[advance->result].def_block = step_block->id;
            cursor_info->stepped = advance->result;
            ir_vallist_push(f, latch_args, cursor_info->stepped);

            rewrite_symbol_cursor_uses(f, &cursor_info->check, cursor, cursor_info->counter,
                                       cursor_info->symbol, step_inst, latch->last);
            rewrite_symbol_cursor_uses(f, &cursor_info->check, next, cursor_info->stepped,
                                       cursor_info->symbol, NULL, latch->last);
        }

        // The old cursor now only feeds itself, so dead-code removal erases it
        latch_args->items[pi] = init;
        changed = 1;
    }

    return changed;
}

// Count from the offset start when the loop only reads the counter plus one invariant value
static int rebase_offset_counter(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    IrValList *pre_args;
    IrValList *latch_args;
    int changed = 0;

    if (lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    if (hdr->pred_count != 2u || !pre->last || !latch->last) {
        return 0;
    }

    pre_args = get_edge_args(pre, hdr->id);
    latch_args = get_edge_args(latch, hdr->id);

    if (!pre_args || !latch_args) {
        return 0;
    }

    for (uint32_t pi = 0; pi < hdr->param_count && pi < pre_args->count && pi < latch_args->count; ++pi) {
        IrValId iv = hdr->params[pi];
        IrValId init = pre_args->items[pi];
        IrValId next = latch_args->items[pi];
        IrType type = f->values[iv].type;
        IrInst *step = f->values[next].is_param ? NULL : f->values[next].def_inst;
        IrValId step_const;
        IrValId offset = IR_VAL_NONE;
        uint32_t offset_uses = 0;
        int32_t amount;
        int usable = 1;

        if (!ir_type_is_int(type) || ir_type_bytes(type) > 2u || !step || step->op != IR_ADD ||
            step->op_count != 2u || !lp->in_loop[step->block_id] ||
            !val_defined_outside_loop(f, init, lp->in_loop)) {
            continue;
        }

        if (step->ops[0] == iv && is_const_i16(f, step->ops[1], &amount)) {
            step_const = step->ops[1];
        } else if (step->ops[1] == iv && is_const_i16(f, step->ops[0], &amount)) {
            step_const = step->ops[0];
        } else {
            continue;
        }

        ir_func_recompute_uses(f);

        if (f->values[next].use_count != 1u) {
            continue;
        }

        // Every other read must add the same non-constant invariant in the same type
        for (uint32_t k = 0; k < lp->block_count && usable; ++k) {
            for (const IrInst *u = f->blocks[lp->blocks[k]]->first; u && usable; u = u->next) {
                IrValId other;

                if (u == step || !ir_inst_uses_value(u, iv)) {
                    continue;
                }

                if (u->op != IR_ADD || u->op_count != 2u || u->type != type ||
                    (u->ops[0] == iv) == (u->ops[1] == iv)) {
                    usable = 0;
                    break;
                }

                other = u->ops[0] == iv ? u->ops[1] : u->ops[0];

                if (f->values[other].type != type || !val_defined_outside_loop(f, other, lp->in_loop) ||
                    is_const_i16(f, other, &amount) || (offset != IR_VAL_NONE && other != offset)) {
                    usable = 0;
                    break;
                }

                offset = other;
                ++offset_uses;
            }
        }

        if (!usable || offset == IR_VAL_NONE || f->values[iv].use_count != offset_uses + 1u) {
            continue;
        }

        {
            IrInst *start = ir_inst_create(f, IR_ADD, type, AS_NONE);
            IrInst *step2 = ir_inst_create(f, IR_ADD, type, AS_NONE);
            IrValId shifted;

            start->ops[0] = init;
            start->ops[1] = offset;
            start->op_count = 2u;
            ir_block_insert_before(pre, pre->last, start);
            f->values[start->result].def_block = pre->id;

            shifted = ir_block_add_param(f, hdr, type, AS_NONE);
            ir_vallist_push(f, pre_args, start->result);

            step2->ops[0] = shifted;
            step2->ops[1] = step_const;
            step2->op_count = 2u;
            ir_block_insert_before(f->blocks[step->block_id], step->next, step2);
            f->values[step2->result].def_block = step->block_id;
            ir_vallist_push(f, latch_args, step2->result);

            for (uint32_t k = 0; k < lp->block_count; ++k) {
                for (IrInst *u = f->blocks[lp->blocks[k]]->first; u; u = u->next) {
                    if (u != step && u->op == IR_ADD && u->result != IR_VAL_NONE && ir_inst_uses_value(u, iv)) {
                        ir_func_replace_all_uses(f, u->result, shifted);
                    }
                }
            }

            discard_unused_counter(f, iv, next, latch_args, pi, init);
            changed = 1;
        }
    }

    return changed;
}

// The address optimizer may create the multiply before folding constants again
static int is_zero_index_start(const IrFunc *f, IrValId value)
{
    const IrInst *inst = f->values[value].def_inst;
    int32_t constant;

    if (is_const_i16(f, value, &constant)) {
        return constant == 0;
    }

    if (!inst || inst->op != IR_MUL || inst->type != IR_U16) {
        return 0;
    }

    value = inst->ops[0];
    inst = f->values[value].def_inst;

    if (inst && inst->op == IR_ZEXT) {
        value = inst->ops[0];
    }

    return is_const_i16(f, value, &constant) && constant == 0;
}

// Test the scaled offset already in A when it is the last update in a branchy loop
static int test_updated_scaled_index(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrInst *branch = latch->last;
    IrInst *compare;
    IrInst *scaled;
    IrValList *start;
    IrValList *back;
    int32_t limit;
    int32_t stride;
    unsigned matched = 0;

    if (loop->block_count < 2u || loop->latch_count != 1u || loop->preheader == IR_BLOCK_NONE ||
        head->pred_count != 2u || !branch || branch->op != IR_COND_BR ||
        branch->u.cond_br.true_target != head->id ||
        loop->in_loop[branch->u.cond_br.false_target]) {
        return 0;
    }

    compare = f->values[branch->ops[0]].def_inst;

    if (!compare || compare->block_id != latch->id || compare->op != IR_CMP ||
        compare->u.cmp.pred != IR_CMP_ULT || !is_const_i16(f, compare->ops[1], &limit) || limit < 2) {
        return 0;
    }

    scaled = compare->prev;

    while (scaled && scaled->op == IR_CONST) {
        scaled = scaled->prev;
    }

    if (!scaled || scaled->op != IR_ADD || scaled->type != IR_U16 ||
        !is_const_i16(f, scaled->ops[1], &stride) || stride < 3 || stride > 8 ||
        (uint32_t)limit * (uint32_t)stride > UINT16_MAX) {
        return 0;
    }

    start = get_edge_args(f->blocks[loop->preheader], head->id);
    back = get_edge_args(latch, head->id);

    if (!start || !back) {
        return 0;
    }

    for (uint32_t i = 0; i < head->param_count; ++i) {
        if (!is_zero_index_start(f, start->items[i])) {
            continue;
        }

        if (back->items[i] == scaled->result && scaled->ops[0] == head->params[i]) {
            matched |= 1u;
        }

        if (back->items[i] == compare->ops[0]) {
            const IrInst *step = f->values[back->items[i]].def_inst;
            int32_t one;

            if (step && step->block_id == latch->id && step->op == IR_ADD &&
                ir_type_bytes(step->type) == 2u && step->ops[0] == head->params[i] &&
                is_const_i16(f, step->ops[1], &one) && one == 1) {
                matched |= 2u;
            }
        }
    }

    if (matched != 3u || f->values[compare->result].use_count != 1u) {
        return 0;
    }

    // Both offsets start at zero and step together until the bound, before either can wrap
    compare->ops[0] = scaled->result;
    compare->ops[1] = const_before_branch(f, f->blocks[loop->preheader], IR_U16,
                                         (uint16_t)((uint32_t)limit * (uint32_t)stride));
    return 1;
}

static int test_scaled_countdown(IrFunc *f, IrBlock *loop)
{
    IrInst *branch = loop->last;
    IrInst *compare, *step;
    IrBlock *pre, *guard;
    IrValList *start, *back, *out;
    IrValId current, limit, initial;
    IrBlockId pre_id;
    uint32_t position, uses = 2u;
    int32_t one;

    if (loop->pred_count != 2u || !branch || branch->op != IR_COND_BR ||
        branch->u.cond_br.true_target != loop->id || branch->u.cond_br.false_target == loop->id) {
        return 0;
    }

    compare = f->values[branch->ops[0]].def_inst;
    if (!compare || compare->op != IR_CMP || compare->u.cmp.pred != IR_CMP_SGE ||
        compare->block_id != loop->id || f->values[compare->result].use_count != 1u) {
        return 0;
    }

    step = f->values[compare->ops[0]].def_inst;
    if (!step || step->op != IR_SUB || step->type != IR_I16 || step->block_id != loop->id ||
        !is_const_i16(f, step->ops[1], &one) || one != 1) {
        return 0;
    }

    current = step->ops[0];
    limit = compare->ops[1];
    if (!f->values[current].is_param || f->values[current].def_block != loop->id ||
        f->values[current].use_count != 1u || nonnegative_word_bound(f, limit) < 0) {
        return 0;
    }

    pre_id = loop->preds[0] == loop->id ? loop->preds[1] : loop->preds[0];
    pre = f->blocks[pre_id];
    if (pre->pred_count != 1u || !pre->last || pre->last->op != IR_BR ||
        pre->last->u.br.target != loop->id) {
        return 0;
    }

    start = &pre->last->u.br.args;
    back = &branch->u.cond_br.true_args;
    out = &branch->u.cond_br.false_args;
    position = f->values[current].def_param_index;
    initial = start->items[position];
    guard = f->blocks[pre->preds[0]];

    if (!guard->last || guard->last->op != IR_COND_BR || guard->last->u.cond_br.true_target != pre->id ||
        guard->last->u.cond_br.false_target == pre->id || back->items[position] != step->result) {
        return 0;
    }

    const IrInst *entry_test = f->values[guard->last->ops[0]].def_inst;
    int32_t maximum = nonnegative_word_bound(f, initial);

    if (!entry_test || entry_test->op != IR_CMP || entry_test->ops[0] != initial || entry_test->ops[1] != limit ||
        (entry_test->u.cmp.pred != IR_CMP_SGE && entry_test->u.cmp.pred != IR_CMP_UGE) ||
        maximum < 0 || maximum > 16383) {
        return 0;
    }

    for (uint32_t i = 0; i < out->count; ++i) {
        uses += out->items[i] == step->result;
    }

    if (f->values[step->result].use_count != uses) {
        return 0;
    }

    for (uint32_t i = 0; i < loop->param_count; ++i) {
        const IrInst *scaled = f->values[start->items[i]].def_inst;
        const IrInst *advance = f->values[back->items[i]].def_inst;
        const IrInst *cast;
        int32_t shift, stride;

        if (!scaled || scaled->op != IR_SHL || scaled->type != IR_U16 ||
            !is_const_i16(f, scaled->ops[1], &shift) || shift != 1 ||
            !advance || advance->op != IR_SUB || advance->type != IR_U16 || advance->block_id != loop->id ||
            advance->ops[0] != loop->params[i] || !is_const_i16(f, advance->ops[1], &stride) || stride != 2) {
            continue;
        }

        cast = f->values[scaled->ops[0]].def_inst;
        if (scaled->ops[0] != initial && (!cast || cast->op != IR_ZEXT || cast->ops[0] != initial)) {
            continue;
        }

        // Entry passed initial >= limit. Each index reaches limit - 1 exactly once before exit
        IrInst *stop = ir_inst_create(f, IR_SUB, IR_I16, AS_NONE);
        IrInst *word = ir_inst_create(f, IR_ZEXT, IR_U16, AS_NONE);
        IrInst *offset = ir_inst_create(f, IR_SHL, IR_U16, AS_NONE);

        stop->ops[0] = limit;
        stop->ops[1] = const_before_branch(f, pre, IR_I16, 1u);
        stop->op_count = 2u;
        word->ops[0] = stop->result;
        word->op_count = 1u;
        offset->ops[0] = word->result;
        offset->ops[1] = const_before_branch(f, pre, IR_U16, 1u);
        offset->op_count = 2u;
        ir_block_insert_before(pre, pre->last, stop);
        ir_block_insert_before(pre, pre->last, word);
        ir_block_insert_before(pre, pre->last, offset);
        f->values[stop->result].def_block = pre->id;
        f->values[word->result].def_block = pre->id;
        f->values[offset->result].def_block = pre->id;
        compare->u.cmp.pred = IR_CMP_NE;
        compare->ops[0] = advance->result;
        compare->ops[1] = offset->result;

        for (uint32_t j = 0; j < out->count; ++j) {
            if (out->items[j] == step->result) {
                out->items[j] = stop->result;
            }
        }

        discard_unused_counter(f, current, step->result, back, position, initial);
        return 1;
    }

    return 0;
}

int ir_test_scaled_countdowns(IrFunc *f)
{
    int changed = 0;

    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        changed |= test_scaled_countdown(f, f->blocks[i]);
    }

    return changed;
}

static IrValId remap_val(IrValId v, const IrValId *old_v, const IrValId *new_v, uint32_t n)
{
    uint32_t i;

    for (i = 0; i < n; ++i) {
        if (old_v[i] == v) {
            return new_v[i];
        }
    }

    return v;
}

static void clone_header_cond_into(IrFunc *f, IrBlock *dst, const IrBlock *hdr,
                                   const IrValId *hdr_params, uint32_t hdr_pcount,
                                   IrBlockId body_id, IrBlockId exit_id, int true_is_body,
                                   uint32_t exit_params)
{
    IrValList orig_args = dst->last->u.br.args;
    IrValList exit_args = {0};
    IrValId old_v[48];
    IrValId new_v[48];
    uint32_t map_n = 0;
    const IrInst *inst;
    IrValId cond;
    IrInst *term = dst->last;
    uint32_t k;

    for (k = 0; k < hdr_pcount && k < orig_args.count && map_n < 48u; ++k) {
        old_v[map_n] = hdr_params[k];
        new_v[map_n] = orig_args.items[k];
        ++map_n;

        if (exit_params & (1u << k)) {
            ir_vallist_push(f, &exit_args, orig_args.items[k]);
        }
    }

    for (inst = hdr->first; inst && inst != hdr->last; inst = inst->next) {
        IrInst *cp = ir_inst_create(f, inst->op, inst->type, inst->addr_space);

        cp->op_count = inst->op_count;
        cp->u = inst->u;

        for (k = 0; k < inst->op_count; ++k) {
            cp->ops[k] = remap_val(inst->ops[k], old_v, new_v, map_n);
        }

        ir_block_insert_before(dst, term, cp);

        if (cp->result != IR_VAL_NONE) {
            f->values[cp->result].def_block = dst->id;
            f->values[cp->result].known = f->values[inst->result].known;

            if (map_n < 48u) {
                old_v[map_n] = inst->result;
                new_v[map_n] = cp->result;
                ++map_n;
            }
        }
    }

    cond = remap_val(hdr->last->ops[0], old_v, new_v, map_n);
    term->op = IR_COND_BR;
    term->ops[0] = cond;
    term->op_count = 1u;
    memset(&term->u.cond_br, 0, sizeof term->u.cond_br);

    if (true_is_body) {
        term->u.cond_br.true_target = body_id;
        term->u.cond_br.true_args = orig_args;
        term->u.cond_br.false_target = exit_id;
        term->u.cond_br.false_args = exit_args;
    } else {
        term->u.cond_br.true_target = exit_id;
        term->u.cond_br.true_args = exit_args;
        term->u.cond_br.false_target = body_id;
        term->u.cond_br.false_args = orig_args;
    }
}

static IrValId insert_count_op(IrFunc *f, IrBlock *block, IrInst *before, IrOp op, IrType type,
                               IrValId lhs, IrValId rhs)
{
    IrInst *inst = ir_inst_create(f, op, type, AS_NONE);

    inst->ops[0] = lhs;
    inst->ops[1] = rhs;
    inst->op_count = rhs == IR_VAL_NONE ? 1u : 2u;
    ir_block_insert_before(block, before, inst);
    f->values[inst->result].def_block = block->id;
    return inst->result;
}

// After rotation the exit has its own parameters. Check that the original index has no other readers
static int index_only_controls_loop(const IrFunc *f, IrValId index, const IrInst *guard, const IrInst *step)
{
    uint32_t bi;

    if (guard && f->values[index].use_count == 2u) {
        return 1;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst != guard && inst != step && ir_inst_uses_value(inst, index)) {
                return 0;
            }
        }
    }

    return 1;
}

// A taken loop reaches initial +/- trips. The entry guard still passes the initial value on zero trips
static int replace_exit_index(IrFunc *f, IrBlock *pre, IrBlock *latch, IrValId update,
                               IrValId initial, IrValId trips, IrOp step)
{
    IrValList *out = &latch->last->u.cond_br.false_args;
    uint32_t i;
    int replaced = 0;

    for (i = 0; i < out->count; ++i) {
        if (out->items[i] == update) {
            IrInst *guard = f->values[pre->last->ops[0]].def_inst;

            out->items[i] = insert_count_op(f, pre, guard, step, f->values[initial].type, initial, trips);
            replaced = 1;
        }
    }

    return replaced;
}

// Two indices meeting in the middle advance the same distance in half as many trips
static IrValId inward_trip_count(IrFunc *f, IrBlock *pre, IrBlock *latch, const IrInst *guard,
                                 IrValList *first, IrValList *back,
                                 const IrValId *params, uint32_t count, IrValId right, IrValId left,
                                 int left_is_zero)
{
    uint32_t k;

    for (k = 0; k < count; ++k) {
        IrValId next = back->items[k];
        const IrInst *step = f->values[next].def_inst;
        int32_t unit;

        if (params[k] == right && f->values[next].use_count == 1u &&
            step && step->op == IR_SUB && step->ops[0] == right &&
            is_const_i16(f, step->ops[1], &unit) && unit == 1 && index_only_controls_loop(f, right, guard, step)) {
            IrInst *entry_guard = f->values[pre->last->ops[0]].def_inst;
            IrType type = f->values[right].type;
            IrInst *unit_inst = ir_build_const(f, pre, type, 1);
            IrValId one = unit_inst->result;
            IrValId gap = first->items[k];
            IrValId trips;

            ir_block_remove(pre, unit_inst);
            ir_block_insert_before(pre, entry_guard, unit_inst);

            if (!left_is_zero) {
                gap = insert_count_op(f, pre, entry_guard, IR_SUB, type, gap, left);
            }

            if (left_is_zero && guard->u.cmp.pred == IR_CMP_SLT) {
                // A positive signed bound leaves room to round up before halving
                gap = insert_count_op(f, pre, entry_guard, IR_ADD, type, gap, one);
                trips = insert_count_op(f, pre, entry_guard, IR_LSHR, type, gap, one);
            } else {
                // The guard makes the gap nonzero, even when it spans all 65,535 steps
                gap = insert_count_op(f, pre, entry_guard, IR_SUB, type, gap, one);
                trips = insert_count_op(f, pre, entry_guard, IR_LSHR, type, gap, one);
                trips = insert_count_op(f, pre, entry_guard, IR_ADD, type, trips, one);
            }

            replace_exit_index(f, pre, latch, next, first->items[k], trips, IR_SUB);
            back->items[k] = first->items[k];
            return trips;
        }
    }

    return IR_VAL_NONE;
}

// Other counters that only report a final value take exactly the same number of steps
static void replace_companion_counts(IrFunc *f, IrBlock *pre, IrBlock *latch, const IrValId *params,
                                     uint32_t count, IrValList *first, IrValList *back, IrValId trips)
{
    uint32_t i;

    for (i = 0; i < count; ++i) {
        IrValId index = params[i];
        IrValId next = back->items[i];
        const IrInst *step = f->values[next].def_inst;
        int32_t unit;

        if (f->values[index].type != f->values[trips].type || !step || f->values[next].use_count != 1u ||
            (step->op != IR_ADD && step->op != IR_SUB) || step->ops[0] != index ||
            !is_const_i16(f, step->ops[1], &unit) || unit != 1 ||
            !index_only_controls_loop(f, index, NULL, step)) {
            continue;
        }

        if (replace_exit_index(f, pre, latch, next, first->items[i], trips, step->op)) {
            back->items[i] = first->items[i];
        }
    }
}

static int fixed_symbol_cursor(const IrFunc *f, IrValId first)
{
    const IrInst *base = f->values[first].def_inst;

    if (base && base->op == IR_PTR_ADD) {
        if (base->op_count == 2u) {
            const IrInst *index = f->values[base->ops[1]].def_inst;

            while (index && (index->op == IR_ZEXT || index->op == IR_SEXT || index->op == IR_TRUNC)) {
                index = f->values[index->ops[0]].def_inst;
            }

            if (!index || index->op != IR_CONST) {
                return 0;
            }
        }

        base = f->values[base->ops[0]].def_inst;
    }

    return base && base->op == IR_SYM_ADDR;
}

// Add a loop-invariant column offset to both ends of a strided cursor once
static int bias_strided_cursor(IrFunc *f, IrBlock *body)
{
    IrInst *branch = body->last;
    IrInst *test, *advance, *address = NULL;
    IrBlock *pre;
    IrValId cursor, bound, index;
    IrValId start;
    uint32_t position;
    IrInst *first, *end;

    if (body->pred_count != 2u || body->param_count != 1u || !branch ||
        branch->op != IR_COND_BR || branch->u.cond_br.true_target != body->id ||
        branch->u.cond_br.false_target == body->id || branch->u.cond_br.true_args.count != 1u) {
        return 0;
    }

    cursor = body->params[0];
    test = f->values[branch->ops[0]].def_inst;
    advance = f->values[branch->u.cond_br.true_args.items[0]].def_inst;
    pre = f->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];

    if (f->values[cursor].type != IR_PTR16 || f->values[cursor].addr_space != AS_NEAR ||
        f->values[cursor].use_count != 2u || !test || test->op != IR_CMP ||
        test->block_id != body->id || test->u.cmp.pred != IR_CMP_NE ||
        f->values[test->result].use_count != 1u || !advance || advance->op != IR_PTR_ADD ||
        advance->block_id != body->id || advance->op_count != 1u || advance->ops[0] != cursor ||
        advance->u.ptr_add.imm_offset <= 2 || f->values[advance->result].use_count != 2u ||
        !pre->last || pre->last->op != IR_BR || pre->last->u.br.target != body->id ||
        pre->last->u.br.args.count != 1u || (test->ops[0] != advance->result && test->ops[1] != advance->result)) {
        return 0;
    }

    position = test->ops[0] == advance->result ? 1u : 0u;
    bound = test->ops[position];
    start = pre->last->u.br.args.items[0];

    if (!ir_block_dominates(f, f->values[bound].def_block, pre->id)) {
        return 0;
    }

    for (IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst->op == IR_PTR_ADD && inst->type == IR_PTR16 && inst->addr_space == AS_NEAR &&
            inst->op_count == 2u && inst->ops[0] == cursor && inst->u.ptr_add.scale > 1u &&
            !inst->u.ptr_add.imm_offset) {
            address = inst;
            break;
        }
    }

    if (!address) {
        return 0;
    }

    index = address->ops[1];

    if (!ir_block_dominates(f, f->values[index].def_block, pre->id)) {
        return 0;
    }

    first = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, start, index, 0, address->u.ptr_add.scale, 0u);
    end = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, bound, index, 0, address->u.ptr_add.scale, 0u);
    ir_block_remove(pre, first);
    ir_block_remove(pre, end);
    ir_block_insert_before(pre, pre->last, first);
    ir_block_insert_before(pre, pre->last, end);
    pre->last->u.br.args.items[0] = first->result;
    test->ops[position] = end->result;
    advance->u.ptr_add.flags &= ~IR_MEM_NOWRAP;
    memset(&f->values[cursor].known, 0, sizeof f->values[cursor].known);
    memset(&f->values[advance->result].known, 0, sizeof f->values[advance->result].known);
    ir_func_replace_all_uses(f, address->result, cursor);
    ir_block_remove(body, address);
    return 1;
}

// Three equally spaced reads from fixed arrays can share one byte offset in X
static int share_static_word_index(IrFunc *f, const Parser *p, IrBlock *body)
{
    IrInst *branch = body->last;
    IrInst *test;
    IrBlock *pre;
    IrValList *enter, *back;
    const IrInst *starts[3];
    IrValId bases[3];
    IrInst *loads[3];
    uint32_t slots[3];
    IrValId offset, next;
    uint32_t lanes = 0, span = 0;

    if (!p || !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != body->id ||
        branch->u.cond_br.false_target == body->id || body->pred_count != 2u ||
        branch->u.cond_br.true_args.count != body->param_count) {
        return 0;
    }

    pre = f->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];
    test = f->values[branch->ops[0]].def_inst;
    back = &branch->u.cond_br.true_args;

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != body->id ||
        pre->last->u.br.args.count != body->param_count || !test || test->op != IR_CMP ||
        test->block_id != body->id || test->u.cmp.pred != IR_CMP_NE || f->values[test->result].use_count != 1u) {
        return 0;
    }

    enter = &pre->last->u.br.args;

    for (uint32_t i = 0; i < body->param_count; ++i) {
        IrValId cursor = body->params[i];
        const IrInst *start = f->values[enter->items[i]].def_inst;
        const IrInst *advance = f->values[back->items[i]].def_inst;
        int stops = test->ops[0] == back->items[i] || test->ops[1] == back->items[i];
        IrInst *load = NULL;

        if (f->values[cursor].type != IR_PTR16 || f->values[cursor].addr_space != AS_NEAR ||
            f->values[cursor].use_count != 2u || !start || start->op != IR_SYM_ADDR || start->addr_space != AS_NEAR ||
            !start->u.sym.sym || !start->u.sym.sym->defined || start->u.sym.sym->runtime_ram ||
            start->u.sym.offset < 0 || !advance || advance->op != IR_PTR_ADD || advance->block_id != body->id ||
            advance->op_count != 1u || advance->ops[0] != cursor || advance->u.ptr_add.imm_offset != 2 ||
            f->values[advance->result].use_count != 1u + (uint32_t)stops) {
            continue;
        }

        for (IrInst *inst = body->first; inst != branch; inst = inst->next) {
            if (inst->op == IR_LOAD && inst->ops[0] == cursor && inst->u.mem.access_bytes == 2u &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                load = inst;
                break;
            }
        }

        if (!load) {
            continue;
        }

        if (stops) {
            IrValId limit = test->ops[test->ops[0] == advance->result ? 1u : 0u];
            const IrInst *end = f->values[limit].def_inst;
            int64_t distance = end && end->op == IR_SYM_ADDR && end->addr_space == AS_NEAR &&
                               end->u.sym.sym == start->u.sym.sym ?
                               (int64_t)end->u.sym.offset - start->u.sym.offset : 0;

            if (distance <= 2 || distance > UINT16_MAX || distance % 2 || span) {
                return 0;
            }

            span = (uint32_t)distance;
        }

        if (lanes == 3u) {
            return 0;
        }

        starts[lanes] = start;
        bases[lanes] = enter->items[i];
        slots[lanes] = i;
        loads[lanes++] = load;
    }

    if (lanes != 3u || !span) {
        return 0;
    }

    for (uint32_t i = 0; i < lanes; ++i) {
        if ((uint64_t)starts[i]->u.sym.offset + span > ast_type_width(p, starts[i]->u.sym.sym->type)) {
            return 0;
        }
    }

    offset = ir_block_add_param(f, body, IR_U16, AS_NONE);
    f->values[offset].known.valid = 1;
    f->values[offset].known.umax = span - 2u;
    f->values[offset].known.zero_mask = 0xFFFF0001u;
    ir_vallist_push(f, enter, const_before_branch(f, pre, IR_U16, 0u));

    for (uint32_t i = 0; i < lanes; ++i) {
        IrInst *truncate = loads[i]->next;
        IrInst *at = ir_build_ptr_add(f, body, IR_PTR16, AS_NEAR, bases[i], offset, 0, 1u, IR_MEM_NOWRAP);

        ir_block_remove(body, at);
        ir_block_insert_before(body, loads[i], at);
        loads[i]->ops[0] = at->result;
        back->items[slots[i]] = bases[i];

        if (truncate && truncate->op == IR_TRUNC && truncate->type == IR_U8 &&
            truncate->ops[0] == loads[i]->result && f->values[loads[i]->result].use_count == 1u) {
            loads[i]->type = IR_U8;
            loads[i]->u.mem.access_bytes = 1u;
            f->values[loads[i]->result].type = IR_U8;
            memset(&f->values[loads[i]->result].known, 0, sizeof f->values[loads[i]->result].known);
            ir_func_replace_all_uses(f, truncate->result, loads[i]->result);
            ir_block_remove(body, truncate);
        }
    }

    next = insert_count_op(f, body, test, IR_ADD, IR_U16, offset, const_before_branch(f, pre, IR_U16, 2u));
    ir_vallist_push(f, back, next);
    test->ops[0] = next;
    test->ops[1] = const_before_branch(f, pre, IR_U16, (uint16_t)span);
    return 1;
}

// A cursor can stop the loop when it first reaches the computed end address
static int compare_end_cursor(IrFunc *f, IrBlock *pre, IrInst *test, const IrValId *params,
                              uint32_t count, IrValList *first, IrValList *back, IrValId trips,
                              int32_t fixed_trips)
{
    uint32_t i;

    for (i = 0; i < count; ++i) {
        IrValId next = back->items[i];
        IrValId cursor = params[i];
        const IrInst *step = f->values[next].def_inst;
        IrInst *end;

        if (f->values[cursor].type != IR_PTR16 || !step || step->op != IR_PTR_ADD ||
            step->ops[0] != cursor || step->op_count != 1u) {
            continue;
        }

        if (fixed_trips > 0) {
            int64_t distance = (int64_t)step->u.ptr_add.imm_offset * fixed_trips;

            // The fixed end is a linker constant and no earlier step can reach it modulo 65536
            if (!distance || distance < -65535 || distance > 65535 ||
                !fixed_symbol_cursor(f, first->items[i])) {
                continue;
            }

            end = ir_build_ptr_add(f, pre, IR_PTR16, f->values[cursor].addr_space,
                                   first->items[i], IR_VAL_NONE, (int32_t)distance, 1, 0);
        } else {
            if (step->u.ptr_add.imm_offset != 1) {
                continue;
            }

            end = ir_build_ptr_add(f, pre, IR_PTR16, f->values[cursor].addr_space,
                                   first->items[i], trips, 0, 1, 0);
        }

        ir_block_remove(pre, end);
        ir_block_insert_before(pre, f->values[pre->last->ops[0]].def_inst, end);
        test->u.cmp.pred = IR_CMP_NE;
        test->ops[0] = next;
        test->ops[1] = end->result;
        return 1;
    }

    return 0;
}

static void count_down_rotated_loop(IrFunc *f, const LoopInfo *loop, IrBlock *pre, IrBlock *latch,
                                    const IrValId *params, uint32_t count)
{
    const IrInst *guard = counted_loop_guard(f, loop);
    IrValList *first_args = &pre->last->u.cond_br.true_args;
    IrValList *back_args = &latch->last->u.cond_br.true_args;
    IrInst *test = f->values[latch->last->ops[0]].def_inst;
    uint32_t k;

    if (!guard || (guard->u.cmp.pred != IR_CMP_SLT && guard->u.cmp.pred != IR_CMP_ULT)) {
        return;
    }

    for (k = 0; k < count; ++k) {
        IrValId iv = params[k];
        IrValId next = back_args->items[k];
        IrInst *add = f->values[next].def_inst;
        IrValId one;
        IrValId trips = guard->ops[1];
        IrValId first = first_args->items[k];
        IrValId zero = first;
        int32_t initial, constant;
        int constant_start = is_const_i16(f, first, &initial);
        int zero_start = constant_start && initial == 0;

        if (guard->ops[0] != iv ||
            f->values[iv].type != f->values[guard->ops[1]].type ||
            f->values[next].use_count != 1u ||
            !add || add->op != IR_ADD || (add->ops[0] != iv && add->ops[1] != iv)) {
            continue;
        }

        one = add->ops[add->ops[0] == iv ? 1 : 0];

        if (!is_const_i16(f, one, &constant) || constant != 1) {
            continue;
        }

        if (constant_start && is_const_i16(f, trips, &constant) && constant > initial &&
            compare_end_cursor(f, pre, test, params, count, first_args, back_args,
                               IR_VAL_NONE, constant - initial)) {
            if (f->values[iv].use_count == 2u) {
                back_args->items[k] = first;
            }

            return;
        }

        if (ir_type_bytes(f->values[iv].type) != 2u) {
            continue;
        }

        if (!val_defined_outside_loop(f, trips, loop->in_loop)) {
            if (!index_only_controls_loop(f, iv, guard, add)) {
                continue;
            }

            trips = inward_trip_count(f, pre, latch, guard, first_args, back_args, params, count, trips, first,
                                      zero_start);

            if (trips == IR_VAL_NONE) {
                continue;
            }

            replace_exit_index(f, pre, latch, next, first, trips, IR_ADD);
            replace_companion_counts(f, pre, latch, params, count, first_args, back_args, trips);

            if (compare_end_cursor(f, pre, test, params, count, first_args, back_args, trips, 0)) {
                back_args->items[k] = first;
                return;
            }

            if (!zero_start) {
                IrInst *entry_guard = f->values[pre->last->ops[0]].def_inst;
                IrInst *stop = ir_build_const(f, pre, f->values[iv].type, 0);

                ir_block_remove(pre, stop);
                ir_block_insert_before(pre, entry_guard, stop);
                zero = stop->result;
            }
        } else if (!constant_start || f->values[iv].use_count != 2u) {
            IrValList *out = &latch->last->u.cond_br.false_args;
            const IrInst *store = latch->first;

            if (!zero_start || guard->u.cmp.pred != IR_CMP_SLT ||
                f->values[iv].type != IR_I16 || is_const_i16(f, trips, &constant) ||
                latch->last->u.cond_br.true_target != latch->id || !store ||
                store->op != IR_STORE || store->u.mem.access_bytes != 2u ||
                !index_only_controls_loop(f, iv, guard, add)) {
                continue;
            }

            for (uint32_t j = 0; j < count; ++j) {
                const IrInst *cursor;

                if (params[j] != store->ops[0] || f->values[params[j]].type != IR_PTR16) {
                    continue;
                }

                cursor = f->values[back_args->items[j]].def_inst;
                if (!cursor || cursor->op != IR_PTR_ADD || cursor->op_count != 1u ||
                    cursor->ops[0] != params[j] || cursor->u.ptr_add.imm_offset != 2) {
                    continue;
                }

                // A taken entry guard and unit increments reach the signed bound exactly
                test->u.cmp.pred = IR_CMP_NE;

                for (uint32_t i = 0; i < out->count; ++i) {
                    if (out->items[i] == next) {
                        out->items[i] = trips;
                    }
                }

                return;
            }

            continue;
        } else if (!zero_start) {
            IrInst *entry_guard = f->values[pre->last->ops[0]].def_inst;
            IrType type = f->values[iv].type;
            IrInst *distance = ir_build_binary(f, pre, IR_SUB, type, trips, first);
            IrInst *stop = ir_build_const(f, pre, type, 0);

            ir_block_remove(pre, distance);
            ir_block_insert_before(pre, entry_guard, distance);
            ir_block_remove(pre, stop);
            ir_block_insert_before(pre, entry_guard, stop);
            trips = distance->result;
            zero = stop->result;
        }

        // On the taken entry edge the remaining distance fits in one nonzero word
        test->u.cmp.pred = IR_CMP_NE;
        test->ops[1] = zero;
        first_args->items[k] = trips;
        add->op = IR_SUB;
        add->ops[0] = iv;
        add->ops[1] = one;

        if (add->block_id == latch->id) {
            ir_block_remove(latch, add);
            ir_block_insert_before(latch, test, add);
        }

        f->values[iv].known.valid = 0;
        f->values[next].known.valid = 0;
        return;
    }
}

static int sink_header_pointer_steps(IrFunc *f, IrBlock *head)
{
    IrInst *branch = head->last;
    IrBlock *arms[2];
    int changed = 0;

    if (!branch || branch->op != IR_COND_BR ||
        branch->u.cond_br.true_args.count || branch->u.cond_br.false_args.count) {
        return 0;
    }

    arms[0] = f->blocks[branch->u.cond_br.true_target];
    arms[1] = f->blocks[branch->u.cond_br.false_target];

    if (arms[0] == arms[1] || arms[0] == head || arms[1] == head ||
        arms[0]->pred_count != 1u || arms[1]->pred_count != 1u) {
        return 0;
    }

    for (IrInst *inst = head->first; inst != branch;) {
        IrInst *next = inst->next;
        unsigned used = 0;
        int valid = 1;

        if (inst->op != IR_PTR_ADD || inst->type != IR_PTR16 || inst->op_count != 1u ||
            inst->u.ptr_add.imm_offset < 1 || inst->u.ptr_add.imm_offset > 2 ||
            !f->values[inst->ops[0]].is_param || f->values[inst->ops[0]].def_block != head->id) {
            inst = next;
            continue;
        }

        for (uint32_t bi = 0; bi < f->block_count && valid; ++bi) {
            for (const IrInst *use = f->blocks[bi]->first; use; use = use->next) {
                if (!ir_inst_uses_value(use, inst->result)) {
                    continue;
                }

                if (ir_block_dominates(f, arms[0]->id, bi)) {
                    used |= 1u;
                } else if (ir_block_dominates(f, arms[1]->id, bi)) {
                    used |= 2u;
                } else {
                    valid = 0;
                }

                break;
            }
        }

        if (valid && used) {
            for (uint32_t i = 0; i < 2u; ++i) {
                IrBlock *arm = arms[i];
                IrInst *copy;
                IrInst *before;

                if (!(used & (1u << i))) {
                    continue;
                }

                for (before = arm->first; before != arm->last; before = before->next) {
                    if (ir_inst_uses_value(before, inst->result)) {
                        break;
                    }
                }

                copy = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, inst->addr_space);
                copy->op_count = 1u;
                copy->ops[0] = inst->ops[0];
                copy->u.ptr_add = inst->u.ptr_add;
                ir_block_insert_before(arm, before, copy);
                f->values[copy->result].def_block = arm->id;

                for (uint32_t bi = 0; bi < f->block_count; ++bi) {
                    if (ir_block_dominates(f, arm->id, bi)) {
                        ir_block_replace_uses(f->blocks[bi], inst->result, copy->result);
                    }
                }
            }

            ir_block_remove(head, inst);
            changed = 1;
        }

        inst = next;
    }

    return changed;
}

static int rotate_simple_loop(IrFunc *f, const LoopInfo *loop, int eliminate_index)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch = NULL;
    IrBlock *body;
    IrBlockId body_id;
    IrBlockId exit_id;
    int true_is_body;
    const IrInst *inst;
    uint32_t bi;
    uint32_t i;
    uint32_t pure_count = 0;
    uint32_t exit_params = 0;

    if (loop->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    hdr = f->blocks[loop->header];
    pre = f->blocks[loop->preheader];

    if (hdr->id == 0 || hdr->pred_count != 2u || hdr->param_count > 32u ||
        !hdr->last || hdr->last->op != IR_COND_BR ||
        hdr->last->u.cond_br.true_args.count != 0u ||
        hdr->last->u.cond_br.false_args.count != 0u) {
        return 0;
    }

    for (i = 0; i < hdr->pred_count; ++i) {
        if (hdr->preds[i] != pre->id) {
            latch = f->blocks[hdr->preds[i]];
        }
    }

    if (!latch || latch->id == hdr->id || latch->id == pre->id ||
        !pre->last || pre->last->op != IR_BR || pre->last->u.br.target != hdr->id ||
        !latch->last || latch->last->op != IR_BR || latch->last->u.br.target != hdr->id) {
        return 0;
    }

    {
        IrBlockId bt = hdr->last->u.cond_br.true_target;
        IrBlockId bf = hdr->last->u.cond_br.false_target;
        int t_in = loop->in_loop[bt];
        int f_in = loop->in_loop[bf];

        if (t_in == f_in) {
            return 0;
        }

        true_is_body = t_in;
        body_id = t_in ? bt : bf;
        exit_id = t_in ? bf : bt;
    }

    if (body_id == hdr->id || body_id == pre->id) {
        return 0;
    }

    body = f->blocks[body_id];

    if (body->pred_count != 1u || body->preds[0] != hdr->id || body->param_count != 0u) {
        return 0;
    }

    // Header must contain only a few pure instructions used solely inside the header
    for (inst = hdr->first; inst && inst != hdr->last; inst = inst->next) {
        if (ir_op_has_side_effect(inst->op) || inst->op == IR_LOAD || inst->op == IR_SLOT_LOAD ||
            inst->op == IR_CALL || inst->op == IR_PARAM || inst->op == IR_INLINE_MARK) {
            return 0;
        }

        ++pure_count;

        if (pure_count > 6u) {
            return 0;
        }

        if (inst->result != IR_VAL_NONE) {
            for (bi = 0; bi < f->block_count; ++bi) {
                const IrInst *u;

                if (bi == hdr->id) {
                    continue;
                }

                for (u = f->blocks[bi]->first; u; u = u->next) {
                    if (ir_inst_uses_value(u, inst->result)) {
                        return 0;
                    }
                }
            }
        }
    }

    // A value consumed after the loop can leave on the entry test or on the backedge test
    for (i = 0; i < hdr->param_count; ++i) {
        IrValId pv = hdr->params[i];

        for (bi = 0; bi < f->block_count; ++bi) {
            const IrInst *u;

            if (loop->in_loop[bi] || ir_block_dominates(f, body_id, bi)) {
                continue;
            }

            for (u = f->blocks[bi]->first; u; u = u->next) {
                if (ir_inst_uses_value(u, pv)) {
                    const IrBlock *exit_bb = f->blocks[exit_id];

                    if (exit_bb->pred_count != 1u || !ir_block_dominates(f, exit_id, bi)) {
                        return 0;
                    }

                    exit_params |= 1u << i;
                    break;
                }
            }
        }
    }

    // Move header block params to body
    {
        IrValId saved_params[32];
        uint32_t saved_pc = hdr->param_count;

        // Count the original uses before cloning adds entry and latch tests
        ir_func_recompute_uses(f);

        for (i = 0; i < saved_pc; ++i) {
            saved_params[i] = hdr->params[i];

            if (exit_params & (1u << i)) {
                IrValId old = saved_params[i];
                IrValId out = ir_block_add_param(f, f->blocks[exit_id], f->values[old].type,
                                                 f->values[old].addr_space);

                for (bi = 0; bi < f->block_count; ++bi) {
                    if (!loop->in_loop[bi] && ir_block_dominates(f, exit_id, bi)) {
                        ir_block_replace_uses(f->blocks[bi], old, out);
                    }
                }
            }
        }

        if (saved_pc > 0) {
            body->params = ir_pool_alloc(&f->pool, saved_pc * sizeof *body->params, 8);
            body->param_cap = saved_pc;
            body->param_count = saved_pc;

            for (i = 0; i < saved_pc; ++i) {
                body->params[i] = saved_params[i];
                f->values[saved_params[i]].def_block = body->id;
            }

            hdr->param_count = 0;
        }

        clone_header_cond_into(f, pre, hdr, saved_params, saved_pc, body_id, exit_id,
                               true_is_body, exit_params);
        clone_header_cond_into(f, latch, hdr, saved_params, saved_pc, body_id, exit_id,
                               true_is_body, exit_params);

        if (true_is_body && eliminate_index) {
            count_down_rotated_loop(f, loop, pre, latch, saved_params, saved_pc);
        }
    }

    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

// A pointer that is a symbol's address plus fixed steps, seen through ptr_to_int too
static int symbol_offset_of(const IrFunc *f, IrValId v, const Symbol **sym, int32_t *offset)
{
    const IrInst *def = f->values[v].is_param ? NULL : f->values[v].def_inst;
    int32_t steps = 0;

    if (def && def->op == IR_PTR_TO_INT && def->op_count == 1u) {
        def = f->values[def->ops[0]].is_param ? NULL : f->values[def->ops[0]].def_inst;
    }

    // Only constant steps count, never a step scaled by a run time index
    while (def && def->op == IR_PTR_ADD) {
        steps += def->u.ptr_add.imm_offset;

        if (def->op_count == 2u) {
            const IrInst *index = f->values[def->ops[1]].is_param ? NULL : f->values[def->ops[1]].def_inst;

            if (!index || index->op != IR_CONST) {
                return 0;
            }

            steps += (int32_t)index->u.imm.u64 * (int32_t)def->u.ptr_add.scale;
        } else if (def->op_count != 1u) {
            return 0;
        }

        def = f->values[def->ops[0]].is_param ? NULL : f->values[def->ops[0]].def_inst;
    }

    if (!def || def->op != IR_SYM_ADDR || !def->u.sym.sym) {
        return 0;
    }

    *sym = def->u.sym.sym;
    *offset = def->u.sym.offset + steps;
    return 1;
}

static int unroll_pointer_scan_loop(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    IrValId p;
    IrValId init_p;
    IrValId next_p;
    IrValId end_val;
    int32_t stride = 0;
    int back_is_true = 0;
    IrBlockId exit_done = IR_BLOCK_NONE;
    IrBlockId exit_hit = IR_BLOCK_NONE;
    IrBlockId body_ids[4];
    uint32_t body_count = 0;
    uint32_t total_insts = 0;
    uint32_t table_entries = 0;
    uint32_t k;
    uint32_t bi;
    int hit_uses_p = 0;
    IrValId p_hit = IR_VAL_NONE;

    if (lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE ||
        lp->block_count < 2u || lp->block_count > 4u) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    if (hdr->id == latch->id || hdr->pred_count != 2u || hdr->param_count != 1u ||
        latch->param_count != 0u || !pre->last || pre->last->op != IR_BR ||
        pre->last->u.br.target != hdr->id || pre->last->u.br.args.count != 1u ||
        !latch->last || latch->last->op != IR_COND_BR) {
        return 0;
    }

    p = hdr->params[0];
    init_p = pre->last->u.br.args.items[0];

    if (f->values[p].type != IR_PTR16 || !val_defined_outside_loop(f, init_p, lp->in_loop)) {
        return 0;
    }

    // Identify backedge and exit_done on latch
    {
        const IrInst *lt = latch->last;

        if (lt->u.cond_br.true_target == hdr->id &&
            lt->u.cond_br.false_target != hdr->id &&
            lt->u.cond_br.true_args.count == 1u &&
            lt->u.cond_br.false_args.count == 0u) {
            back_is_true = 1;
            next_p = lt->u.cond_br.true_args.items[0];
            exit_done = lt->u.cond_br.false_target;
        } else if (lt->u.cond_br.false_target == hdr->id &&
                   lt->u.cond_br.true_target != hdr->id &&
                   lt->u.cond_br.false_args.count == 1u &&
                   lt->u.cond_br.true_args.count == 0u) {
            back_is_true = 0;
            next_p = lt->u.cond_br.false_args.items[0];
            exit_done = lt->u.cond_br.true_target;
        } else {
            return 0;
        }
    }

    if (lp->in_loop[exit_done]) {
        return 0;
    }

    // Check next_p = ptr_add p + stride (constant 2..16) in latch
    {
        const IrValue *nv = &f->values[next_p];

        if (nv->is_param || !nv->def_inst || nv->def_inst->block_id != latch->id ||
            nv->def_inst->op != IR_PTR_ADD || nv->def_inst->op_count != 1u ||
            nv->def_inst->ops[0] != p ||
            nv->def_inst->u.ptr_add.imm_offset < 2 ||
            nv->def_inst->u.ptr_add.imm_offset > 16) {
            return 0;
        }

        stride = nv->def_inst->u.ptr_add.imm_offset;
    }

    // A four-record table rarely repays the two-way scan's entry and remainder checks
    {
        const IrInst *base = f->values[init_p].def_inst;

        if (base && base->op == IR_SYM_ADDR && base->u.sym.sym && base->u.sym.sym->type.array &&
            base->u.sym.offset == 0) {
            unsigned extent = ast_type_width(NULL, base->u.sym.sym->type);

            if (extent && extent <= 4u * (unsigned)stride) {
                return 0;
            }

            table_entries = extent / (unsigned)stride;
        }
    }

    // Check latch condition is cmp.ne/eq(next_p or ptr_to_int(next_p), end_val)
    {
        const IrValue *cv = &f->values[latch->last->ops[0]];
        const IrInst *cmp;
        IrCmpPred want_pred = back_is_true ? IR_CMP_NE : IR_CMP_EQ;
        IrValId c0;
        IrValId c1;
        int lhs_is_next = 0;
        int rhs_is_next = 0;

        if (cv->is_param || !cv->def_inst || cv->def_inst->block_id != latch->id ||
            cv->def_inst->op != IR_CMP || cv->def_inst->u.cmp.pred != want_pred) {
            return 0;
        }

        cmp = cv->def_inst;
        c0 = cmp->ops[0];
        c1 = cmp->ops[1];

        if (c0 == next_p) {
            lhs_is_next = 1;
        } else if (!f->values[c0].is_param && f->values[c0].def_inst &&
                   f->values[c0].def_inst->op == IR_PTR_TO_INT &&
                   f->values[c0].def_inst->ops[0] == next_p) {
            lhs_is_next = 1;
        }

        if (c1 == next_p) {
            rhs_is_next = 1;
        } else if (!f->values[c1].is_param && f->values[c1].def_inst &&
                   f->values[c1].def_inst->op == IR_PTR_TO_INT &&
                   f->values[c1].def_inst->ops[0] == next_p) {
            rhs_is_next = 1;
        }

        if (lhs_is_next == rhs_is_next) {
            return 0;
        }

        end_val = lhs_is_next ? c1 : c0;

        if (!val_defined_outside_loop(f, end_val, lp->in_loop) ||
            ir_type_bytes(f->values[end_val].type) != 2u) {
            return 0;
        }
    }

    // Verify all non-latch loop blocks are tiny, read-only, single-entry, with at most 1 hit exit
    body_ids[body_count++] = hdr->id;

    for (k = 0; k < lp->block_count; ++k) {
        IrBlockId bid = lp->blocks[k];
        const IrBlock *b = f->blocks[bid];
        const IrInst *inst;

        if (bid != hdr->id && bid != latch->id) {
            if (b->param_count != 0u) {
                return 0;
            }

            body_ids[body_count++] = bid;
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_STORE || inst->op == IR_SLOT_STORE || inst->op == IR_CALL ||
                inst->op == IR_MEMCPY || inst->op == IR_MEMSET || inst->op == IR_INLINE_ASM ||
                inst->op == IR_SWITCH) {
                return 0;
            }

            if (bid != latch->id) {
                ++total_insts;
            }

            // No loop-defined value (other than p) may be used outside the loop
            if (inst->result != IR_VAL_NONE) {
                for (bi = 0; bi < f->block_count; ++bi) {
                    const IrInst *u;

                    if (lp->in_loop[bi]) {
                        continue;
                    }

                    for (u = f->blocks[bi]->first; u; u = u->next) {
                        if (ir_inst_uses_value(u, inst->result)) {
                            return 0;
                        }
                    }
                }
            }
        }

        if (bid != latch->id && b->last) {
            if (b->last->op == IR_BR) {
                IrBlockId t = b->last->u.br.target;

                if (!lp->in_loop[t]) {
                    if (b->last->u.br.args.count != 0u ||
                        (exit_hit != IR_BLOCK_NONE && exit_hit != t)) {
                        return 0;
                    }

                    exit_hit = t;
                } else if (t == hdr->id) {
                    return 0;
                }
            } else if (b->last->op == IR_COND_BR) {
                IrBlockId ts[2];
                int ti;

                ts[0] = b->last->u.cond_br.true_target;
                ts[1] = b->last->u.cond_br.false_target;

                if (b->last->u.cond_br.true_args.count != 0u ||
                    b->last->u.cond_br.false_args.count != 0u) {
                    return 0;
                }

                for (ti = 0; ti < 2; ++ti) {
                    if (!lp->in_loop[ts[ti]]) {
                        if (exit_hit != IR_BLOCK_NONE && exit_hit != ts[ti]) {
                            return 0;
                        }

                        exit_hit = ts[ti];
                    } else if (ts[ti] == hdr->id) {
                        return 0;
                    }
                }
            } else {
                return 0;
            }
        }
    }

    if (total_insts > 14u || exit_hit == exit_done) {
        return 0;
    }

    // Check if p is used outside the loop; if so, every use must be dominated by exit_hit
    if (exit_hit != IR_BLOCK_NONE) {
        const IrBlock *eh = f->blocks[exit_hit];

        if (eh->param_count != 0u) {
            return 0;
        }

        for (k = 0; k < eh->pred_count; ++k) {
            if (!lp->in_loop[eh->preds[k]]) {
                return 0;
            }
        }
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *u;

        if (lp->in_loop[bi]) {
            continue;
        }

        for (u = f->blocks[bi]->first; u; u = u->next) {
            if (ir_inst_uses_value(u, p)) {
                if (exit_hit == IR_BLOCK_NONE || !ir_block_dominates(f, exit_hit, bi)) {
                    return 0;
                }

                hit_uses_p = 1;
            }
        }
    }

    // Rewrite outside uses of p to a new block parameter on exit_hit
    if (hit_uses_p) {
        p_hit = ir_block_add_param(f, f->blocks[exit_hit], f->values[p].type,
                                   f->values[p].addr_space);

        for (bi = 0; bi < f->block_count; ++bi) {
            IrInst *u;

            if (lp->in_loop[bi]) {
                continue;
            }

            for (u = f->blocks[bi]->first; u; u = u->next) {
                uint32_t oi;

                for (oi = 0; oi < u->op_count; ++oi) {
                    if (u->ops[oi] == p) {
                        u->ops[oi] = p_hit;
                    }
                }

                if (u->op == IR_CALL) {
                    for (oi = 0; oi < u->u.call.args.count; ++oi) {
                        if (u->u.call.args.items[oi] == p) {
                            u->u.call.args.items[oi] = p_hit;
                        }
                    }

                    if (u->u.call.callee_val == p) {
                        u->u.call.callee_val = p_hit;
                    }

                    if (u->u.call.has_sret && u->u.call.sret_ptr == p) {
                        u->u.call.sret_ptr = p_hit;
                    }
                } else if (u->op == IR_BR) {
                    for (oi = 0; oi < u->u.br.args.count; ++oi) {
                        if (u->u.br.args.items[oi] == p) {
                            u->u.br.args.items[oi] = p_hit;
                        }
                    }
                } else if (u->op == IR_COND_BR) {
                    for (oi = 0; oi < u->u.cond_br.true_args.count; ++oi) {
                        if (u->u.cond_br.true_args.items[oi] == p) {
                            u->u.cond_br.true_args.items[oi] = p_hit;
                        }
                    }

                    for (oi = 0; oi < u->u.cond_br.false_args.count; ++oi) {
                        if (u->u.cond_br.false_args.items[oi] == p) {
                            u->u.cond_br.false_args.items[oi] = p_hit;
                        }
                    }
                }
            }
        }

        // Original 1x loop edges to exit_hit now pass p
        for (k = 0; k < body_count; ++k) {
            IrInst *t = f->blocks[body_ids[k]]->last;

            if (t->op == IR_BR && t->u.br.target == exit_hit) {
                ir_vallist_push(f, &t->u.br.args, p);
            } else if (t->op == IR_COND_BR) {
                if (t->u.cond_br.true_target == exit_hit) {
                    ir_vallist_push(f, &t->u.cond_br.true_args, p);
                }

                if (t->u.cond_br.false_target == exit_hit) {
                    ir_vallist_push(f, &t->u.cond_br.false_args, p);
                }
            }
        }
    }

    // Scan whole groups first, leaving the original loop for partial groups and wrapped ranges
    {
        IrAddrSpace pas = f->values[p].addr_space;
        const Symbol *init_sym;
        const Symbol *end_sym;
        int32_t init_off;
        int32_t end_off;
        int fixed_end = symbol_offset_of(f, end_val, &end_sym, &end_off);
        // Two dependent tests leave useful work in each lane of a long scan
        uint32_t lanes = !fixed_end && table_entries >= 16u && body_count == 2u && hit_uses_p ? 4u : 2u;
        int32_t lookahead = (int32_t)(lanes - 1u) * stride;
        int whole_groups = fixed_end && symbol_offset_of(f, init_p, &init_sym, &init_off) &&
                           init_sym == end_sym && end_off > init_off &&
                           (end_off - init_off) % ((int32_t)lanes * stride) == 0;
        IrBlock *setup = ir_func_add_block(f, "scan_prep");
        IrBlock *step = ir_func_add_block(f, "scan_latch");
        IrBlock *tail = ir_func_add_block(f, "scan_tail");
        IrBlock *entries[4] = {NULL};
        IrBlock *hits[4] = {NULL};
        IrBlock *lanes_body[4][4];
        IrValId cursors[4];
        IrValId p_rem;
        IrValId init_u16;
        IrValId end_u16;
        IrValId lookahead_value;
        IrValId limit;
        IrInst *inst_new;

        for (uint32_t lane = 0; lane < lanes; ++lane) {
            if (lane) {
                entries[lane] = ir_func_add_block(f, "scan_mid");

                if (hit_uses_p) {
                    hits[lane] = ir_func_add_block(f, "scan_hit");
                }
            }

            for (k = 0; k < body_count; ++k) {
                lanes_body[lane][k] = ir_func_add_block(f, lane || k ? "scan_test" : "scan_head");
            }
        }

        cursors[0] = ir_block_add_param(f, lanes_body[0][0], IR_PTR16, pas);
        p_rem = ir_block_add_param(f, tail, IR_PTR16, pas);

        // Skip the grouped loop when subtracting the lookahead would underflow
        {
            IrInst *pre_term = pre->last;

            if (f->values[end_val].type == IR_U16) {
                end_u16 = end_val;
            } else {
                inst_new = ir_inst_create(f, IR_PTR_TO_INT, IR_U16, AS_NONE);
                inst_new->ops[0] = end_val;
                inst_new->op_count = 1u;
                ir_block_insert_before(pre, pre_term, inst_new);
                f->values[inst_new->result].def_block = pre->id;
                end_u16 = inst_new->result;
            }

            inst_new = ir_inst_create(f, IR_PTR_TO_INT, IR_U16, AS_NONE);
            inst_new->ops[0] = init_p;
            inst_new->op_count = 1u;
            ir_block_insert_before(pre, pre_term, inst_new);
            f->values[inst_new->result].def_block = pre->id;
            init_u16 = inst_new->result;

            inst_new = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);
            inst_new->u.imm.u64 = (uint64_t)lookahead;
            ir_block_insert_before(pre, pre_term, inst_new);
            f->values[inst_new->result].def_block = pre->id;
            lookahead_value = inst_new->result;

            inst_new = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);
            inst_new->ops[0] = end_u16;
            inst_new->ops[1] = lookahead_value;
            inst_new->op_count = 2u;
            inst_new->u.cmp.pred = IR_CMP_UGE;
            ir_block_insert_before(pre, pre_term, inst_new);
            f->values[inst_new->result].def_block = pre->id;

            pre_term->op = IR_COND_BR;
            pre_term->ops[0] = inst_new->result;
            pre_term->op_count = 1u;
            memset(&pre_term->u.cond_br, 0, sizeof pre_term->u.cond_br);
            pre_term->u.cond_br.true_target = setup->id;
            pre_term->u.cond_br.false_target = hdr->id;
            ir_vallist_push(f, &pre_term->u.cond_br.false_args, init_p);

            if (whole_groups) {
                pre_term->op = IR_BR;
                pre_term->op_count = 0u;
                memset(&pre_term->u.br, 0, sizeof pre_term->u.br);
                pre_term->u.br.target = lanes_body[0][0]->id;
                ir_vallist_push(f, &pre_term->u.br.args, init_p);
            }
        }

        // Enter the grouped loop only if all its first entries precede the end
        {
            IrInst *sub_i = ir_inst_create(f, IR_SUB, IR_U16, AS_NONE);
            IrInst *cmp_i;
            IrInst *br_i;

            sub_i->ops[0] = end_u16;
            sub_i->ops[1] = lookahead_value;
            sub_i->op_count = 2u;
            ir_block_append(setup, sub_i);
            f->values[sub_i->result].def_block = setup->id;
            limit = sub_i->result;

            cmp_i = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);
            cmp_i->ops[0] = init_u16;
            cmp_i->ops[1] = limit;
            cmp_i->op_count = 2u;
            cmp_i->u.cmp.pred = IR_CMP_ULT;
            ir_block_append(setup, cmp_i);
            f->values[cmp_i->result].def_block = setup->id;

            br_i = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
            br_i->ops[0] = cmp_i->result;
            br_i->op_count = 1u;
            br_i->u.cond_br.true_target = lanes_body[0][0]->id;
            ir_vallist_push(f, &br_i->u.cond_br.true_args, init_p);
            br_i->u.cond_br.false_target = hdr->id;
            ir_vallist_push(f, &br_i->u.cond_br.false_args, init_p);
            ir_block_append(setup, br_i);
        }

        // Each lane uses a fixed displacement. A hit materializes its pointer on the cold edge
        for (uint32_t lane = 1; lane < lanes; ++lane) {
            IrInst *mid = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pas);

            mid->ops[0] = cursors[0];
            mid->op_count = 1u;
            mid->u.ptr_add.imm_offset = (int32_t)lane * stride;
            mid->u.ptr_add.scale = 1u;
            mid->u.ptr_add.flags = IR_MEM_NOWRAP;
            ir_block_append(entries[lane], mid);
            f->values[mid->result].def_block = entries[lane]->id;
            cursors[lane] = mid->result;
            ir_build_br(f, entries[lane], lanes_body[lane][0]->id, NULL, 0);

            if (hits[lane]) {
                IrInst *pointer = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pas);

                pointer->ops[0] = cursors[0];
                pointer->op_count = 1u;
                pointer->u.ptr_add = mid->u.ptr_add;
                ir_block_append(hits[lane], pointer);
                f->values[pointer->result].def_block = hits[lane]->id;
                ir_build_br(f, hits[lane], exit_hit, &pointer->result, 1);
            }
        }

        for (uint32_t lane = 0; lane < lanes; ++lane) {
            IrValId old_v[32];
            IrValId new_v[32];
            uint32_t map_n = 0;
            IrValId cur_p = cursors[lane];
            IrBlock **dst_arr = lanes_body[lane];
            IrBlockId miss_target = lane + 1u < lanes ? entries[lane + 1u]->id : step->id;

            old_v[map_n] = p;
            new_v[map_n] = cur_p;
            ++map_n;

            for (k = 0; k < body_count; ++k) {
                const IrBlock *src_b = f->blocks[body_ids[k]];
                IrBlock *dst_b = dst_arr[k];
                const IrInst *si;

                for (si = src_b->first; si; si = si->next) {
                    IrInst *cp = ir_inst_create(f, si->op, si->type, si->addr_space);
                    uint32_t oi;

                    cp->op_count = si->op_count;
                    cp->u = si->u;

                    for (oi = 0; oi < si->op_count; ++oi) {
                        cp->ops[oi] = remap_val(si->ops[oi], old_v, new_v, map_n);
                    }

                    if (cp->op == IR_BR) {
                        IrBlockId t = cp->u.br.target;
                        uint32_t bi_m;

                        memset(&cp->u.br.args, 0, sizeof cp->u.br.args);

                        if (t == latch->id) {
                            cp->u.br.target = miss_target;
                        } else if (t == exit_hit) {
                            if (hits[lane]) {
                                cp->u.br.target = hits[lane]->id;
                            } else if (hit_uses_p) {
                                ir_vallist_push(f, &cp->u.br.args, cur_p);
                            }
                        } else {
                            for (bi_m = 0; bi_m < body_count; ++bi_m) {
                                if (body_ids[bi_m] == t) {
                                    cp->u.br.target = dst_arr[bi_m]->id;
                                    break;
                                }
                            }
                        }
                    } else if (cp->op == IR_COND_BR) {
                        IrBlockId *tptr[2];
                        IrValList *aptr[2];
                        int ti;

                        memset(&cp->u.cond_br.true_args, 0, sizeof cp->u.cond_br.true_args);
                        memset(&cp->u.cond_br.false_args, 0, sizeof cp->u.cond_br.false_args);
                        tptr[0] = &cp->u.cond_br.true_target;
                        tptr[1] = &cp->u.cond_br.false_target;
                        aptr[0] = &cp->u.cond_br.true_args;
                        aptr[1] = &cp->u.cond_br.false_args;

                        for (ti = 0; ti < 2; ++ti) {
                            IrBlockId t = *tptr[ti];
                            uint32_t bi_m;

                            if (t == latch->id) {
                                *tptr[ti] = miss_target;
                            } else if (t == exit_hit) {
                                if (hits[lane]) {
                                    *tptr[ti] = hits[lane]->id;
                                } else if (hit_uses_p) {
                                    ir_vallist_push(f, aptr[ti], cur_p);
                                }
                            } else {
                                for (bi_m = 0; bi_m < body_count; ++bi_m) {
                                    if (body_ids[bi_m] == t) {
                                        *tptr[ti] = dst_arr[bi_m]->id;
                                        break;
                                    }
                                }
                            }
                        }
                    }

                    ir_block_append(dst_b, cp);

                    if (cp->result != IR_VAL_NONE) {
                        f->values[cp->result].def_block = dst_b->id;
                        f->values[cp->result].known = f->values[si->result].known;

                        if (map_n < 32u) {
                            old_v[map_n] = si->result;
                            new_v[map_n] = cp->result;
                            ++map_n;
                        }
                    }
                }
            }
        }

        // A completed group advances its cursor before testing for another group
        {
            IrInst *nx = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pas);
            IrInst *nxi = ir_inst_create(f, IR_PTR_TO_INT, IR_U16, AS_NONE);
            IrInst *cmp_i = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);
            IrInst *br_i = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);

            nx->ops[0] = cursors[0];
            nx->op_count = 1u;
            nx->u.ptr_add.imm_offset = stride * (int32_t)lanes;
            nx->u.ptr_add.scale = 1u;
            ir_block_append(step, nx);
            f->values[nx->result].def_block = step->id;

            nxi->ops[0] = nx->result;
            nxi->op_count = 1u;
            ir_block_append(step, nxi);
            f->values[nxi->result].def_block = step->id;

            cmp_i->ops[0] = nxi->result;
            cmp_i->ops[1] = whole_groups ? end_u16 : limit;
            cmp_i->op_count = 2u;
            cmp_i->u.cmp.pred = whole_groups ? IR_CMP_NE : IR_CMP_ULT;
            ir_block_append(step, cmp_i);
            f->values[cmp_i->result].def_block = step->id;

            br_i->ops[0] = cmp_i->result;
            br_i->op_count = 1u;
            br_i->u.cond_br.true_target = lanes_body[0][0]->id;
            ir_vallist_push(f, &br_i->u.cond_br.true_args, nx->result);

            // Whole groups land exactly on the end and leave directly
            if (whole_groups) {
                br_i->u.cond_br.false_target = exit_done;
            } else {
                br_i->u.cond_br.false_target = tail->id;
                ir_vallist_push(f, &br_i->u.cond_br.false_args, nx->result);
            }

            ir_block_append(step, br_i);
        }

        // The original loop checks any entries left in the final partial group
        {
            IrInst *ri = ir_inst_create(f, IR_PTR_TO_INT, IR_U16, AS_NONE);
            IrInst *cmp_i = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);
            IrInst *br_i = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);

            ri->ops[0] = p_rem;
            ri->op_count = 1u;
            ir_block_append(tail, ri);
            f->values[ri->result].def_block = tail->id;

            cmp_i->ops[0] = ri->result;
            cmp_i->ops[1] = end_u16;
            cmp_i->op_count = 2u;
            cmp_i->u.cmp.pred = IR_CMP_NE;
            ir_block_append(tail, cmp_i);
            f->values[cmp_i->result].def_block = tail->id;

            br_i->ops[0] = cmp_i->result;
            br_i->op_count = 1u;
            br_i->u.cond_br.true_target = hdr->id;
            ir_vallist_push(f, &br_i->u.cond_br.true_args, p_rem);
            br_i->u.cond_br.false_target = exit_done;
            ir_block_append(tail, br_i);
        }
    }

    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

// Ops a folding loop may copy freely: no stores, calls, exits or markers
static int reduction_op_ok(const IrInst *inst)
{
    switch (inst->op) {
    case IR_STORE:
    case IR_SLOT_LOAD:
    case IR_SLOT_STORE:
    case IR_MEMCPY:
    case IR_MEMSET:
    case IR_ADJACENT_BYTE_PASS:
    case IR_BYTE_SUM:
    case IR_BITFIELD_SET:
    case IR_CALL:
    case IR_VA_START:
    case IR_RESULT_ADDR:
    case IR_INLINE_ASM:
    case IR_INLINE_MARK:
    case IR_DIVMOD_REM:
    case IR_SWITCH:
    case IR_RET:
    case IR_UNREACHABLE:
        return 0;

    case IR_LOAD:
        return !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));

    default:
        return 1;
    }
}

// Finds the record pointer the header tests: p itself or a header ptr_add of p, maybe through ptr_to_int
static int reduction_tested_pointer(const IrFunc *f, IrValId v, IrValId p, IrBlockId hdr, int32_t *offset,
                                    IrValId *next)
{
    const IrInst *def = f->values[v].is_param ? NULL : f->values[v].def_inst;

    if (def && def->op == IR_PTR_TO_INT && def->block_id == hdr) {
        v = def->ops[0];
        def = f->values[v].is_param ? NULL : f->values[v].def_inst;
    }

    if (v == p) {
        *offset = 0;
        *next = IR_VAL_NONE;
        return 1;
    }

    if (def && def->op == IR_PTR_ADD && def->op_count == 1u && def->ops[0] == p && def->block_id == hdr) {
        *offset = def->u.ptr_add.imm_offset;
        *next = v;
        return 1;
    }

    return 0;
}

#define REDUCTION_LANES 4u
#define REDUCTION_GROWTH_LIMIT 128u // The expansion cap the affine unroller also uses
#define REDUCTION_MAX_BLOCKS 16u
#define REDUCTION_MAX_PARAMS 8u
#define REDUCTION_MAX_INSTS 64u

// A top-tested loop that only reads records and folds them into carried values, such as running minimums and
// maximums, handles four records per end test. Each copy reads its record at a fixed offset from the group pointer
// and hands its carried values to the next copy. The original loop finishes the records left over
static int unroll_pointer_reduction_loop(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    const IrInst *test;
    const IrInst *back;
    const IrInst *cmp;
    IrValId p = IR_VAL_NONE;
    IrValId end_val = IR_VAL_NONE;
    IrValId tested_next = IR_VAL_NONE;
    IrValId init_args[REDUCTION_MAX_PARAMS];
    IrBlockId body_entry;
    IrBlockId body_ids[REDUCTION_MAX_BLOCKS];
    uint32_t body_count = 0;
    uint32_t pointer_index = 0;
    uint32_t param_count;
    uint32_t insts = 0;
    uint32_t lane_bytes = 0;
    uint32_t setup_bytes;
    uint32_t lanes;
    int32_t tested_offset = 0;
    int32_t stride = 0;
    int body_on_true;

    if (lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE || lp->block_count < 2u ||
        lp->block_count > REDUCTION_MAX_BLOCKS) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];
    param_count = hdr->param_count;
    test = hdr->last;
    back = latch->last;

    // The header only tests for the end, and is entered from the preheader and the latch
    if (hdr->id == latch->id || hdr->pred_count != 2u || param_count < 2u || param_count > REDUCTION_MAX_PARAMS ||
        !pre->last || pre->last->op != IR_BR || pre->last->u.br.target != hdr->id ||
        pre->last->u.br.args.count != param_count || !test || test->op != IR_COND_BR ||
        test->u.cond_br.true_args.count != 0u || test->u.cond_br.false_args.count != 0u || !back ||
        back->op != IR_BR || back->u.br.target != hdr->id || back->u.br.args.count != param_count) {
        return 0;
    }

    body_on_true = lp->in_loop[test->u.cond_br.true_target] ? 1 : 0;

    if (body_on_true == (lp->in_loop[test->u.cond_br.false_target] ? 1 : 0)) {
        return 0;
    }

    body_entry = body_on_true ? test->u.cond_br.true_target : test->u.cond_br.false_target;

    if (body_entry == hdr->id || f->blocks[body_entry]->param_count != 0u ||
        f->blocks[body_entry]->pred_count != 1u) {
        return 0;
    }

    // The pointer is the one header parameter that the latch advances by a constant stride
    for (uint32_t i = 0; i < param_count; ++i) {
        IrValId arg = back->u.br.args.items[i];
        const IrInst *def = f->values[arg].is_param ? NULL : f->values[arg].def_inst;

        if (def && def->op == IR_PTR_ADD && def->op_count == 1u && def->ops[0] == hdr->params[i] &&
            f->values[hdr->params[i]].type == IR_PTR16) {
            if (p != IR_VAL_NONE) {
                return 0;
            }

            p = hdr->params[i];
            pointer_index = i;
            stride = def->u.ptr_add.imm_offset;
        }
    }

    if (p == IR_VAL_NONE || stride < 2 || stride > 16) {
        return 0;
    }

    // The test compares that pointer, or the next one, with an end fixed outside the loop
    {
        const IrValue *cv = &f->values[test->ops[0]];

        cmp = cv->is_param ? NULL : cv->def_inst;

        if (!cmp || cmp->op != IR_CMP || cmp->block_id != hdr->id ||
            cmp->u.cmp.pred != (body_on_true ? IR_CMP_NE : IR_CMP_EQ)) {
            return 0;
        }
    }

    for (uint32_t side = 0; side < 2u; ++side) {
        IrValId other = cmp->ops[side ^ 1u];

        if (reduction_tested_pointer(f, cmp->ops[side], p, hdr->id, &tested_offset, &tested_next) &&
            val_defined_outside_loop(f, other, lp->in_loop) && ir_type_bytes(f->values[other].type) == 2u) {
            end_val = other;
            break;
        }
    }

    if (end_val == IR_VAL_NONE || (tested_offset != 0 && tested_offset != stride)) {
        return 0;
    }

    // Nothing else lives in the header
    for (const IrInst *inst = hdr->first; inst; inst = inst->next) {
        if (inst != test && inst != cmp && (tested_next == IR_VAL_NONE || inst->result != tested_next) &&
            !(inst->op == IR_PTR_TO_INT && ir_inst_uses_value(cmp, inst->result))) {
            return 0;
        }
    }

    // A small read-only body whose branches stay in the loop
    for (uint32_t k = 0; k < lp->block_count; ++k) {
        IrBlockId bid = lp->blocks[k];
        const IrBlock *b = f->blocks[bid];

        if (bid == hdr->id) {
            continue;
        }

        body_ids[body_count++] = bid;

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            if (!reduction_op_ok(inst) || ++insts > REDUCTION_MAX_INSTS) {
                return 0;
            }

            // Rough bytes per copy: a load, a test and branch, a store for each value an update passes on, and
            // a few bytes for other work. The latch's jump back and constant offsets cost nothing
            if (inst->op == IR_LOAD) {
                lane_bytes += 3u;
            } else if (inst->op == IR_COND_BR) {
                lane_bytes += 4u;
            } else if (inst->op == IR_BR) {
                lane_bytes += inst == back ? 0u : 2u * inst->u.br.args.count;
            } else if (inst->op != IR_CMP && inst->op != IR_CONST && inst->op != IR_PTR_ADD) {
                lane_bytes += 3u;
            }

            if (inst->op == IR_BR && !lp->in_loop[inst->u.br.target]) {
                return 0;
            }

            if (inst->op == IR_COND_BR &&
                (!lp->in_loop[inst->u.cond_br.true_target] || !lp->in_loop[inst->u.cond_br.false_target])) {
                return 0;
            }

            // Only the next pointer crosses from the header into the body
            for (const IrInst *h = hdr->first; h; h = h->next) {
                if (h->result != IR_VAL_NONE && h->result != tested_next && ir_inst_uses_value(inst, h->result)) {
                    return 0;
                }
            }
        }
    }

    // After the loop, only the header's parameters may be read
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        if (lp->in_loop[bi]) {
            continue;
        }

        for (const IrInst *u = f->blocks[bi]->first; u; u = u->next) {
            for (uint32_t k = 0; k < lp->block_count; ++k) {
                const IrBlock *b = f->blocks[lp->blocks[k]];

                for (const IrInst *inst = b->first; inst; inst = inst->next) {
                    if (inst->result != IR_VAL_NONE && ir_inst_uses_value(u, inst->result)) {
                        return 0;
                    }
                }

                if (b->id == hdr->id) {
                    continue;
                }

                for (uint32_t pi = 0; pi < b->param_count; ++pi) {
                    if (ir_inst_uses_value(u, b->params[pi])) {
                        return 0;
                    }
                }
            }
        }
    }

    // The entry tests, the group step and the moves into the group's homes come once. Use four lanes when they
    // fit the growth cap, else two
    setup_bytes = 32u + 8u * (param_count - 1u);

    if (setup_bytes + (REDUCTION_LANES - 1u) * lane_bytes <= REDUCTION_GROWTH_LIMIT) {
        lanes = REDUCTION_LANES;
    } else if (setup_bytes + lane_bytes <= REDUCTION_GROWTH_LIMIT) {
        lanes = 2u;
    } else {
        return 0;
    }

    for (uint32_t i = 0; i < param_count; ++i) {
        init_args[i] = pre->last->u.br.args.items[i];
    }

    // A short table rarely repays the group's entry test
    {
        IrValId init_p = init_args[pointer_index];
        const IrInst *base = f->values[init_p].is_param ? NULL : f->values[init_p].def_inst;

        if (base && base->op == IR_SYM_ADDR && base->u.sym.sym && base->u.sym.sym->type.array &&
            base->u.sym.offset == 0) {
            unsigned extent = ast_type_width(NULL, base->u.sym.sym->type);

            if (extent && extent < 8u * (unsigned)stride) {
                return 0;
            }
        }
    }

    {
        uint32_t value_limit = f->value_count;
        IrAddrSpace pas = f->values[p].addr_space;
        int32_t lookahead = (int32_t)(lanes - 1u) * stride + tested_offset;
        IrBlock *setup;
        IrBlock *group;
        IrBlock *step;
        IrBlock *entries[REDUCTION_LANES];
        IrValId carried[REDUCTION_MAX_PARAMS];
        IrValId *vmap = calloc(value_limit, sizeof *vmap);
        IrValId end_u16;
        IrValId lookahead_value;
        IrValId limit;
        IrValId gp;

        if (!vmap) {
            return 0;
        }

        setup = ir_func_add_block(f, "reduce_prep");
        group = ir_func_add_block(f, "reduce_group");
        step = ir_func_add_block(f, "reduce_latch");

        // The group block takes the pointer and the carried values. Later lanes have one predecessor each, so they
        // read the previous lane's values directly, which lets each carried value keep one home
        entries[0] = group;

        for (uint32_t lane = 1; lane < lanes; ++lane) {
            entries[lane] = ir_func_add_block(f, "reduce_lane");
        }

        for (uint32_t i = 0; i < param_count; ++i) {
            carried[i] = ir_block_add_param(f, group, f->values[hdr->params[i]].type,
                                            f->values[hdr->params[i]].addr_space);
        }

        gp = carried[pointer_index];

        // Groups need the lookahead before the end, without the limit wrapping below zero
        ir_block_remove(pre, pre->last);

        if (f->values[end_val].type == IR_U16) {
            end_u16 = end_val;
        } else {
            end_u16 = ir_build_cast(f, pre, IR_PTR_TO_INT, IR_U16, AS_NONE, end_val)->result;
        }

        lookahead_value = ir_build_const(f, pre, IR_U16, (uint64_t)lookahead)->result;
        ir_build_cond_br(f, pre, ir_build_cmp(f, pre, IR_CMP_UGE, end_u16, lookahead_value)->result,
                         setup->id, NULL, 0u, hdr->id, init_args, param_count);

        // Enter a group only while its last tested pointer is still below the end
        {
            IrValId start = ir_build_cast(f, setup, IR_PTR_TO_INT, IR_U16, AS_NONE,
                                          init_args[pointer_index])->result;

            limit = ir_build_binary(f, setup, IR_SUB, IR_U16, end_u16, lookahead_value)->result;
            ir_build_cond_br(f, setup, ir_build_cmp(f, setup, IR_CMP_ULT, start, limit)->result,
                             group->id, init_args, param_count, hdr->id, init_args, param_count);
        }

        for (uint32_t lane = 0; lane < lanes; ++lane) {
            IrBlock *clones[REDUCTION_MAX_BLOCKS];
            IrInst *copies[REDUCTION_MAX_INSTS];
            uint32_t copy_count = 0;
            IrValId lane_pointer = gp;

            memset(vmap, 0, value_limit * sizeof *vmap);

            if (lane != 0u) {
                lane_pointer = ir_build_ptr_add(f, entries[lane], IR_PTR16, pas, gp, IR_VAL_NONE,
                                                (int32_t)lane * stride, 1u, IR_MEM_NOWRAP)->result;
            }

            for (uint32_t i = 0; i < param_count; ++i) {
                vmap[hdr->params[i]] = i == pointer_index ? lane_pointer : carried[i];
            }

            if (tested_next != IR_VAL_NONE) {
                vmap[tested_next] = ir_build_ptr_add(f, entries[lane], IR_PTR16, pas, lane_pointer, IR_VAL_NONE,
                                                     stride, 1u, IR_MEM_NOWRAP)->result;
            }

            for (uint32_t k = 0; k < body_count; ++k) {
                const IrBlock *src = f->blocks[body_ids[k]];

                clones[k] = ir_func_add_block(f, "reduce_body");

                for (uint32_t pi = 0; pi < src->param_count; ++pi) {
                    IrValId old = src->params[pi];

                    vmap[old] = ir_block_add_param(f, clones[k], f->values[old].type, f->values[old].addr_space);
                }
            }

            // Copy every instruction first, then remap operands once all of the lane's values exist
            for (uint32_t k = 0; k < body_count; ++k) {
                for (const IrInst *si = f->blocks[body_ids[k]]->first; si; si = si->next) {
                    IrInst *cp = ir_inst_create(f, si->op, si->type, si->addr_space);

                    cp->op_count = si->op_count;
                    cp->u = si->u;

                    for (uint32_t oi = 0; oi < si->op_count; ++oi) {
                        cp->ops[oi] = si->ops[oi];
                    }

                    ir_block_append(clones[k], cp);

                    if (cp->result != IR_VAL_NONE) {
                        f->values[cp->result].def_block = clones[k]->id;
                        f->values[cp->result].known = f->values[si->result].known;
                        vmap[si->result] = cp->result;
                    }

                    copies[copy_count++] = cp;
                }
            }

            for (uint32_t c = 0; c < copy_count; ++c) {
                IrInst *cp = copies[c];
                uint32_t edges = cp->op == IR_BR ? 1u : cp->op == IR_COND_BR ? 2u : 0u;

                for (uint32_t oi = 0; oi < cp->op_count; ++oi) {
                    IrValId v = cp->ops[oi];

                    if (v < value_limit && vmap[v] != IR_VAL_NONE) {
                        cp->ops[oi] = vmap[v];
                    }
                }

                for (uint32_t e = 0; e < edges; ++e) {
                    IrBlockId *target = cp->op == IR_BR ? &cp->u.br.target :
                                        e == 0u ? &cp->u.cond_br.true_target : &cp->u.cond_br.false_target;
                    IrValList *args = cp->op == IR_BR ? &cp->u.br.args :
                                      e == 0u ? &cp->u.cond_br.true_args : &cp->u.cond_br.false_args;
                    IrValList old = *args;
                    int to_header = *target == hdr->id;

                    memset(args, 0, sizeof *args);

                    // The edge back to the header moves on to the next lane, or to the group's end test
                    if (to_header) {
                        *target = lane + 1u < lanes ? entries[lane + 1u]->id : step->id;
                        continue;
                    }

                    for (uint32_t k = 0; k < body_count; ++k) {
                        if (body_ids[k] == *target) {
                            *target = clones[k]->id;
                            break;
                        }
                    }

                    for (uint32_t ai = 0; ai < old.count; ++ai) {
                        IrValId v = old.items[ai];

                        ir_vallist_push(f, args, v < value_limit && vmap[v] != IR_VAL_NONE ? vmap[v] : v);
                    }
                }
            }

            for (uint32_t k = 0; k < body_count; ++k) {
                if (body_ids[k] == body_entry) {
                    ir_build_br(f, entries[lane], clones[k]->id, NULL, 0u);
                    break;
                }
            }

            // The values this lane's latch would carry around the loop feed the next lane
            for (uint32_t i = 0; i < param_count; ++i) {
                IrValId v = back->u.br.args.items[i];

                if (i != pointer_index) {
                    carried[i] = v < value_limit && vmap[v] != IR_VAL_NONE ? vmap[v] : v;
                }
            }
        }

        free(vmap);

        // Advance a whole group, then repeat it or leave the rest to the original loop
        {
            IrValId next = ir_build_ptr_add(f, step, IR_PTR16, pas, gp, IR_VAL_NONE,
                                            (int32_t)lanes * stride, 1u, IR_MEM_NOWRAP)->result;
            IrValId next_u16 = ir_build_cast(f, step, IR_PTR_TO_INT, IR_U16, AS_NONE, next)->result;
            IrValId args[REDUCTION_MAX_PARAMS];

            for (uint32_t i = 0; i < param_count; ++i) {
                args[i] = i == pointer_index ? next : carried[i];
            }

            ir_build_cond_br(f, step, ir_build_cmp(f, step, IR_CMP_ULT, next_u16, limit)->result,
                             group->id, args, param_count, hdr->id, args, param_count);
        }
    }

    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

typedef struct {
    const Symbol *sym;
    int32_t lo;
    int32_t hi;
    int is_write;
    IrValId ptr;
    uint32_t bytes;
} LoopMemEff;

static int collect_loop_mem_effects(const IrFunc *f, const LoopInfo *lp, IrValId iv,
                                    int32_t iv_hi, LoopMemEff *effs, uint32_t *out_count)
{
    uint32_t k;
    uint32_t cnt = 0;

    for (k = 0; k < lp->block_count; ++k) {
        const IrInst *inst;

        for (inst = f->blocks[lp->blocks[k]]->first; inst; inst = inst->next) {
            int is_write = 0;
            IrValId ptr;
            uint32_t bytes;
            const Symbol *sym;
            int32_t lo = 0;
            int32_t hi = 0;
            const IrValue *pv;

            if (inst->op == IR_CALL || inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
                inst->op == IR_INLINE_ASM || inst->op == IR_BITFIELD_GET || inst->op == IR_BITFIELD_SET ||
                inst->op == IR_SLOT_STORE || inst->op == IR_SLOT_LOAD) {
                return 0;
            }

            if (inst->op == IR_LOAD) {
                if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    return 0;
                }

                ptr = inst->ops[0];
                bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                                 : ir_type_bytes(inst->type);
            } else if (inst->op == IR_STORE) {
                if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    return 0;
                }

                is_write = 1;
                ptr = inst->ops[0];
                bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                                 : ir_type_bytes(f->values[inst->ops[1]].type);
            } else {
                continue;
            }

            sym = resolve_loop_sym_root(f, ptr);

            if (!sym || cnt >= 32u) {
                return 0;
            }

            // Compute conservative byte range [lo, hi] within sym
            lo = 0;
            hi = (sym->type.array && sym->type.array != ~0u)
                     ? (int32_t)(sym->type.array * 4u)
                     : 65535;
            pv = &f->values[ptr];

            if (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_SYM_ADDR) {
                lo = pv->def_inst->u.sym.offset;
                hi = lo + (int32_t)bytes - 1;
            } else if (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_PTR_ADD &&
                       pv->def_inst->op_count == 2u) {
                const IrInst *pa = pv->def_inst;
                const IrValue *bv = &f->values[pa->ops[0]];

                if (!bv->is_param && bv->def_inst && bv->def_inst->op == IR_SYM_ADDR) {
                    int32_t base_off = bv->def_inst->u.sym.offset + pa->u.ptr_add.imm_offset;
                    IrOp cop = IR_NOP;
                    IrType it = IR_VOID;

                    if (match_iv_index(f, pa->ops[1], iv, &cop, &it) && iv_hi >= 0) {
                        lo = base_off;
                        hi = base_off + iv_hi * (int32_t)pa->u.ptr_add.scale + (int32_t)bytes - 1;
                    } else {
                        const IrValue *ivv = &f->values[pa->ops[1]];

                        if (ivv->known.valid && ivv->known.umax <= 32767u) {
                            lo = base_off + (int32_t)ivv->known.umin * (int32_t)pa->u.ptr_add.scale;
                            hi = base_off + (int32_t)ivv->known.umax * (int32_t)pa->u.ptr_add.scale +
                                 (int32_t)bytes - 1;
                        } else if (base_off > 0 && !ir_type_is_signed(ivv->type)) {
                            lo = base_off;
                            hi = 65535;
                        }
                    }
                }
            }

            effs[cnt].ptr = ptr;
            effs[cnt].bytes = bytes;
            effs[cnt].sym = sym;
            effs[cnt].lo = lo;
            effs[cnt].hi = hi;
            effs[cnt].is_write = is_write;
            ++cnt;
        }
    }

    *out_count = cnt;
    return 1;
}

static int infer_iv_max_from_arrays(const IrFunc *f, const LoopInfo *lp, IrValId iv)
{
    int32_t best = 65535;
    uint32_t k;

    for (k = 0; k < lp->block_count; ++k) {
        const IrInst *inst;

        for (inst = f->blocks[lp->blocks[k]]->first; inst; inst = inst->next) {
            if (inst->op == IR_PTR_ADD && inst->op_count == 2u && inst->u.ptr_add.scale == 1u &&
                inst->u.ptr_add.imm_offset == 0) {
                IrOp cop = IR_NOP;
                IrType it = IR_VOID;
                const IrValue *bv = &f->values[inst->ops[0]];

                if (match_iv_index(f, inst->ops[1], iv, &cop, &it) &&
                    !bv->is_param && bv->def_inst && bv->def_inst->op == IR_SYM_ADDR &&
                    bv->def_inst->u.sym.sym && bv->def_inst->u.sym.sym->type.array &&
                    bv->def_inst->u.sym.sym->type.array != ~0u &&
                    bv->def_inst->u.sym.offset == 0) {
                    int32_t lim = (int32_t)bv->def_inst->u.sym.sym->type.array - 1;

                    if (lim >= 0 && lim < best) {
                        best = lim;
                    }
                }
            }
        }
    }

    return best;
}

static int match_simple_counted_loop(const IrFunc *f, const LoopInfo *lp, int allow_signed, int latch_direction,
                                     IrValId *out_iv, IrValId *out_init, IrValId *out_lim,
                                     IrBlockId *out_body, IrBlockId *out_exit)
{
    const IrBlock *hdr;
    const IrBlock *pre;
    const IrBlock *latch;
    const IrValList *pre_args;
    const IrValList *latch_args;
    IrValId iv;
    IrValId next_v;
    const IrValue *nv;
    const IrValue *cv;
    const IrInst *cmp;
    int32_t step = 0;
    uint32_t k;

    if (lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE || lp->block_count < 2u) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    if (hdr->id == latch->id || hdr->pred_count != 2u || hdr->param_count != 1u ||
        (latch->param_count && !latch_direction) || !hdr->last || hdr->last->op != IR_COND_BR ||
        hdr->last->u.cond_br.true_args.count != 0u ||
        hdr->last->u.cond_br.false_args.count != 0u ||
        !latch->last || latch->last->op != IR_BR || latch->last->u.br.target != hdr->id) {
        return 0;
    }

    pre_args = get_edge_args((IrBlock *)pre, hdr->id);
    latch_args = get_edge_args((IrBlock *)latch, hdr->id);

    if (!pre_args || !latch_args || pre_args->count != 1u || latch_args->count != 1u) {
        return 0;
    }

    iv = hdr->params[0];
    next_v = latch_args->items[0];
    nv = &f->values[next_v];

    if (ir_type_bytes(f->values[iv].type) != 2u || nv->is_param || !nv->def_inst ||
        nv->def_inst->block_id != latch->id || nv->def_inst->op != (latch_direction < 0 ? IR_SUB : IR_ADD) ||
        nv->def_inst->ops[0] != iv || !is_const_i16(f, nv->def_inst->ops[1], &step) ||
        step != 1) {
        return 0;
    }

    if (!latch_direction) {
        const IrInst *li;

        for (li = latch->first; li && li != latch->last; li = li->next) {
            if (li != nv->def_inst && li->op != IR_CONST) {
                return 0;
            }
        }
    }

    cv = &f->values[hdr->last->ops[0]];

    {
        IrValId cmp_lhs = cv->def_inst ? cv->def_inst->ops[0] : IR_VAL_NONE;

        if (cmp_lhs != iv && cmp_lhs < f->value_count && !f->values[cmp_lhs].is_param) {
            const IrInst *ci = f->values[cmp_lhs].def_inst;

            if (ci && ci->op == IR_ZEXT && ci->op_count == 1u &&
                ir_type_bytes(f->values[cmp_lhs].type) == 2u && ci->ops[0] == iv) {
                cmp_lhs = iv;
            }
        }

        if (cv->is_param || !cv->def_inst || cv->def_inst->block_id != hdr->id ||
            cv->def_inst->op != IR_CMP ||
            (cv->def_inst->u.cmp.pred != (latch_direction < 0 ? IR_CMP_UGT : IR_CMP_ULT) &&
             !(allow_signed && cv->def_inst->u.cmp.pred == (latch_direction < 0 ? IR_CMP_SGT : IR_CMP_SLT))) ||
            cmp_lhs != iv ||
            !lp->in_loop[hdr->last->u.cond_br.true_target] ||
            lp->in_loop[hdr->last->u.cond_br.false_target]) {
            return 0;
        }
    }

    cmp = cv->def_inst;

    // Require no early exits from non-header loop blocks
    for (k = 0; k < lp->block_count; ++k) {
        IrBlockId bid = lp->blocks[k];
        const IrBlock *b = f->blocks[bid];

        if (bid == hdr->id) {
            continue;
        }

        if (b->last) {
            if (b->last->op == IR_BR) {
                if (!lp->in_loop[b->last->u.br.target]) {
                    return 0;
                }
            } else if (b->last->op == IR_COND_BR) {
                if (!lp->in_loop[b->last->u.cond_br.true_target] ||
                    !lp->in_loop[b->last->u.cond_br.false_target]) {
                    return 0;
                }
            } else {
                return 0;
            }
        }
    }

    *out_iv = iv;
    *out_init = pre_args->items[0];
    *out_lim = cmp->ops[1];
    *out_body = hdr->last->u.cond_br.true_target;
    *out_exit = hdr->last->u.cond_br.false_target;
    return 1;
}

static IrValId const_before_branch(IrFunc *f, IrBlock *block, IrType type, uint16_t bits)
{
    IrInst *inst = ir_inst_create(f, IR_CONST, type, AS_NONE);

    inst->u.imm.u64 = bits;
    ir_block_insert_before(block, block->last, inst);
    f->values[inst->result].def_block = block->id;
    return inst->result;
}


// Add invariant biases once rather than subtracting each bias inside the loop
static void combine_product_biases(IrFunc *f, const LoopInfo *loop, IrBlock *pre)
{
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *block = f->blocks[loop->blocks[i]];

        for (IrInst *sum = block->first; sum; sum = sum->next) {
            IrInst *left;
            IrInst *right;
            IrValId a, b, c, d;

            if (sum->op != IR_ADD || sum->type != IR_I16 ||
                f->values[sum->ops[0]].use_count != 1u || f->values[sum->ops[1]].use_count != 1u) {
                continue;
            }

            left = f->values[sum->ops[0]].def_inst;
            right = f->values[sum->ops[1]].def_inst;

            if (!left || !right || left->op != IR_SUB || right->op != IR_SUB ||
                left->type != IR_I16 || right->type != IR_I16 ||
                left->block_id != block->id || right->block_id != block->id) {
                continue;
            }

            a = left->ops[0];
            b = left->ops[1];
            c = right->ops[0];
            d = right->ops[1];

            if (!ir_block_dominates(f, f->values[b].def_block, pre->id) ||
                !ir_block_dominates(f, f->values[d].def_block, pre->id)) {
                continue;
            }

            sum->op = IR_SUB;
            sum->ops[0] = insert_count_op(f, block, sum, IR_ADD, IR_I16, a, c);
            sum->ops[1] = insert_count_op(f, pre, pre->last, IR_ADD, IR_U16, b, d);
            ir_block_remove(block, left);
            ir_block_remove(block, right);
        }
    }
}

// Start a sum of hardware products with its loop-invariant negative bias
static void seed_product_sums(IrFunc *f, const LoopInfo *loop, IrBlock *pre)
{
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *block = f->blocks[loop->blocks[i]];

        for (IrInst *sub = block->first; sub;) {
            IrInst *next = sub->next;

            if (sub->op == IR_SUB && sub->type == IR_I16 &&
                val_defined_outside_loop(f, sub->ops[1], loop->in_loop) &&
                ir_block_dominates(f, f->values[sub->ops[1]].def_block, pre->id)) {
                IrInst *parent = sub;
                IrValId first = sub->ops[0];
                IrInst *product = f->values[first].def_inst;

                while (product && product->block_id == block->id &&
                       f->values[first].use_count == 1u && product->op == IR_ADD &&
                       product->type == IR_I16) {
                    const IrInst *right = f->values[product->ops[1]].def_inst;

                    if (!right || right->op != IR_PACKED_MUL || right->block_id != block->id) {
                        break;
                    }

                    parent = product;
                    first = product->ops[0];
                    product = f->values[first].def_inst;
                }

                if (product && product->op == IR_PACKED_MUL && product->block_id == block->id &&
                    f->values[first].use_count == 1u) {
                    IrValId bias = insert_count_op(f, pre, pre->last, IR_NEG, IR_U16, sub->ops[1], IR_VAL_NONE);

                    if (parent == sub) {
                        sub->op = IR_ADD;
                        sub->ops[1] = bias;
                    } else {
                        parent->ops[0] = insert_count_op(f, block, product->next, IR_ADD, IR_I16, first, bias);
                        ir_func_replace_all_uses(f, sub->result, sub->ops[0]);
                        ir_block_remove(block, sub);
                        ir_func_recompute_uses(f);
                    }
                }
            }

            sub = next;
        }
    }
}

// Bias products may overwrite the multiplier before the loop's first original product
static int can_multiply_bias_before_loop(const IrFunc *f, const LoopInfo *loop)
{
    for (uint32_t i = 0; i < loop->block_count; ++i) {
        const IrBlock *block = f->blocks[loop->blocks[i]];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL || inst->op == IR_INLINE_ASM || inst->op == IR_MEMCPY ||
                inst->op == IR_MEMSET || inst->op == IR_BYTE_SUM || inst->op == IR_ADJACENT_BYTE_PASS ||
                inst->op == IR_BITFIELD_GET || inst->op == IR_BITFIELD_SET) {
                return 0;
            }

            if ((inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) &&
                (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                return 0;
            }

            if (inst->op == IR_LOAD || inst->op == IR_STORE) {
                IrAddrSpace space = f->values[inst->ops[0]].addr_space;

                if ((inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                    (space != AS_ROM && space != AS_NEAR && space != AS_STACK &&
                     space != AS_DP && space != AS_LORAM && space != AS_HIRAM)) {
                    return 0;
                }
            }
        }
    }

    return 1;
}

// Compute the same bias without changing the math registers before the loop
static IrValId pack_coefficient_in_software(IrFunc *f, IrBlock *pre, IrValId coefficient,
                                            int high_lane, IrValId *bias)
{
    IrValId c15 = const_before_branch(f, pre, IR_I16, 15);
    IrValId c7 = const_before_branch(f, pre, IR_U16, 7);
    IrValId c8 = const_before_branch(f, pre, IR_U16, 8);
    IrValId c128 = const_before_branch(f, pre, IR_U16, 128);
    IrValId sign = insert_count_op(f, pre, pre->last, IR_ASHR, IR_I16, coefficient, c15);
    IrValId magnitude = insert_count_op(f, pre, pre->last, IR_XOR, IR_I16, coefficient, sign);
    IrValId magnitude_byte, mask, correction, packed;

    magnitude = insert_count_op(f, pre, pre->last, IR_SUB, IR_I16, magnitude, sign);
    magnitude_byte = insert_count_op(f, pre, pre->last, IR_TRUNC, IR_U8, magnitude, IR_VAL_NONE);
    magnitude = insert_count_op(f, pre, pre->last, IR_ZEXT, IR_U16, magnitude_byte, IR_VAL_NONE);
    mask = insert_count_op(f, pre, pre->last, IR_XOR, IR_U16, sign, c128);
    mask = insert_count_op(f, pre, pre->last, IR_TRUNC, IR_U8, mask, IR_VAL_NONE);
    mask = insert_count_op(f, pre, pre->last, IR_ZEXT, IR_U16, mask, IR_VAL_NONE);

    packed = insert_count_op(f, pre, pre->last, IR_SHL, IR_U16, high_lane ? mask : magnitude, c8);
    packed = insert_count_op(f, pre, pre->last, IR_OR, IR_U16, packed, high_lane ? magnitude : mask);

    correction = insert_count_op(f, pre, pre->last, IR_AND, IR_U16, magnitude, sign);
    *bias = insert_count_op(f, pre, pre->last, IR_SHL, IR_U16, magnitude, c7);
    *bias = insert_count_op(f, pre, pre->last, IR_SUB, IR_U16, *bias, correction);
    return packed;
}

// Encode the signed byte so the loop can use one unsigned hardware product
static int pack_invariant_signed_products(IrFunc *f, const LoopInfo *loop)
{
    IrValId index, initial, limit;
    IrValId zero = IR_VAL_NONE;
    IrBlockId body, exit;
    IrBlock *pre;
    int32_t first, last;
    int hardware_bias;
    int changed = 0;

    if (f->is_interrupt ||
        !match_simple_counted_loop(f, loop, 1, 1, &index, &initial, &limit, &body, &exit) ||
        !is_const_i16(f, initial, &first) || !is_const_i16(f, limit, &last) ||
        first < 0 || last - first < 16) {
        return 0;
    }

    pre = f->blocks[loop->preheader];
    hardware_bias = can_multiply_bias_before_loop(f, loop);

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *block = f->blocks[loop->blocks[i]];

        if (!ir_block_dominates(f, block->id, loop->latch)) {
            continue;
        }

        for (IrInst *mul = block->first; mul; mul = mul->next) {
            IrValId sample, coefficient;
            const IrValue *v, *c;
            const IrInst *sample_def, *sample_load, *sample_address;
            int high_lane;
            IrValId raw_sample, packed, product, bias, lane;

            if (mul->op != IR_MUL || mul->type != IR_I16) {
                continue;
            }

            sample = mul->ops[0];
            coefficient = mul->ops[1];

            if (f->values[sample].def_block >= f->block_count ||
                !loop->in_loop[f->values[sample].def_block]) {
                sample = mul->ops[1];
                coefficient = mul->ops[0];
            }

            v = &f->values[sample];
            c = &f->values[coefficient];
            sample_def = v->def_inst;

            if (v->def_block >= f->block_count || c->def_block >= f->block_count ||
                !loop->in_loop[v->def_block] || loop->in_loop[c->def_block] ||
                !ir_block_dominates(f, c->def_block, pre->id) ||
                !v->known.valid || !v->known.signed_valid ||
                v->known.min < -128 || v->known.max > 127 ||
                !c->known.valid || !c->known.signed_valid ||
                c->known.min < -255 || c->known.max > 255 ||
                c->known.min >= 0 || (c->def_inst && c->def_inst->op == IR_CONST)) {
                continue;
            }

            if (sample_def && sample_def->op == IR_SEXT &&
                ir_type_bytes(f->values[sample_def->ops[0]].type) == 1u) {
                raw_sample = sample_def->ops[0];
            } else {
                raw_sample = insert_count_op(f, block, mul, IR_TRUNC, IR_U8, sample, IR_VAL_NONE);
            }

            // Fetch a ROM member with the preceding byte when it can go straight into the high lane
            sample_load = f->values[raw_sample].def_inst;
            sample_address = sample_load && sample_load->op == IR_LOAD ?
                             f->values[sample_load->ops[0]].def_inst : NULL;
            high_lane = sample_address && sample_address->op == IR_PTR_ADD &&
                        sample_address->addr_space == AS_ROM && sample_address->u.ptr_add.imm_offset > 0;

            // The two multiplier registers can be written together with one word store
            lane = const_before_branch(f, pre, IR_U16, (uint16_t)high_lane);

            if (hardware_bias && f->values[coefficient].type == IR_I16) {
                packed = insert_count_op(f, pre, pre->last, IR_PACK_MUL_COEFF, IR_U16, coefficient, lane);

                // A zero sample gives exactly the bias introduced by the encoding
                if (zero == IR_VAL_NONE) {
                    zero = const_before_branch(f, pre, IR_U8, 0);
                }

                bias = insert_count_op(f, pre, pre->last, IR_PACKED_MUL, IR_U16, zero, packed);
                f->values[bias].def_inst->ops[2] = lane;
                f->values[bias].def_inst->op_count = 3u;
            } else {
                packed = pack_coefficient_in_software(f, pre, coefficient, high_lane, &bias);
            }

            product = insert_count_op(f, block, mul, IR_PACKED_MUL, IR_U16, raw_sample, packed);
            f->values[product].def_inst->ops[2] = lane;
            f->values[product].def_inst->op_count = 3u;
            mul->op = IR_SUB;
            mul->ops[0] = product;
            mul->ops[1] = bias;
            changed = 1;
        }
    }

    if (changed) {
        combine_product_biases(f, loop, pre);
        seed_product_sums(f, loop, pre);
    }

    return changed;
}

// A bounded wide induction value is initial + step * iteration. Compare the iteration directly
static int compress_wide_counter(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrInst *guard = counted_loop_guard(f, loop);
    IrBlock *pre;
    IrValList *entry, *back;
    IrValId counter, next;
    uint32_t position, uses = 1u;
    const IrInst *start, *delta, *limit;
    IrInst *advance;
    uint64_t initial, step, bound, trips;
    int rotated = !guard && latch->last && latch->last->op == IR_COND_BR &&
                  latch->last->u.cond_br.true_target == head->id &&
                  !loop->in_loop[latch->last->u.cond_br.false_target];

    if (rotated) {
        guard = f->values[latch->last->ops[0]].def_inst;
    }

    if (!guard || guard->op != IR_CMP || guard->u.cmp.pred != IR_CMP_ULT ||
        loop->preheader == IR_BLOCK_NONE ||
        loop->latch_count != 1u || head->pred_count != 2u) {
        return 0;
    }

    counter = guard->ops[0];

    if (rotated) {
        const IrInst *step_def = f->values[counter].def_inst;

        if (!step_def || step_def->op != IR_ADD) {
            return 0;
        }

        counter = step_def->ops[0];
    }

    if (f->values[counter].type != IR_U32 || !f->values[counter].is_param ||
        f->values[counter].def_block != head->id) {
        return 0;
    }

    pre = f->blocks[loop->preheader];
    entry = get_edge_args(pre, head->id);
    back = get_edge_args(latch, head->id);
    position = f->values[counter].def_param_index;

    if (!entry || !back || position >= entry->count || position >= back->count) {
        return 0;
    }

    next = back->items[position];
    start = f->values[entry->items[position]].def_inst;
    limit = f->values[guard->ops[1]].def_inst;
    advance = f->values[next].def_inst;

    if (!start || start->op != IR_CONST || !limit || limit->op != IR_CONST ||
        !advance || advance->op != IR_ADD || advance->ops[0] != counter ||
        advance->block_id != latch->id || (rotated && guard->ops[0] != next)) {
        return 0;
    }

    delta = f->values[advance->ops[1]].def_inst;

    if (!delta || delta->op != IR_CONST || !(uint32_t)delta->u.imm.u64) {
        return 0;
    }

    initial = (uint32_t)start->u.imm.u64;
    bound = (uint32_t)limit->u.imm.u64;
    step = (uint32_t)delta->u.imm.u64;
    trips = bound > initial ? (bound - initial + step - 1u) / step : 0u;

    if (!trips || trips > (rotated ? 65536u : UINT16_MAX) ||
        initial + trips * step > UINT32_MAX) {
        return 0;
    }

    for (uint32_t k = 0; k < loop->block_count; ++k) {
        for (const IrInst *inst = f->blocks[loop->blocks[k]]->first; inst; inst = inst->next) {
            if (inst == advance || !ir_inst_uses_value(inst, counter)) {
                continue;
            }

            if (inst->op != IR_CMP || inst->ops[0] != counter ||
                (inst->u.cmp.pred != IR_CMP_ULT && inst->u.cmp.pred != IR_CMP_UGE) ||
                !f->values[inst->ops[1]].def_inst ||
                f->values[inst->ops[1]].def_inst->op != IR_CONST) {
                return 0;
            }

            ++uses;
        }
    }

    ir_func_recompute_uses(f);

    if (f->values[counter].use_count != uses || f->values[next].use_count != 1u + (uint32_t)rotated) {
        return 0;
    }

    for (uint32_t k = 0; k < loop->block_count; ++k) {
        IrBlock *block = f->blocks[loop->blocks[k]];

        for (IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_CMP && (inst->ops[0] == counter || inst == guard)) {
                uint64_t threshold = (uint32_t)f->values[inst->ops[1]].def_inst->u.imm.u64;
                uint64_t cutoff = threshold > initial ? (threshold - initial + step - 1u) / step : 0u;

                if (inst == guard && trips == 65536u) {
                    inst->u.cmp.pred = IR_CMP_NE;
                    inst->ops[1] = const_before_branch(f, pre, IR_U16, 0);
                } else if (!cutoff || cutoff > trips || (rotated && cutoff == trips && inst != guard)) {
                    uint64_t truth = (inst->u.cmp.pred == IR_CMP_UGE) == !cutoff;

                    inst->op = IR_CONST;
                    inst->op_count = 0;
                    inst->u.imm.u64 = truth;
                } else {
                    inst->ops[1] = const_before_branch(f, pre, IR_U16, (uint16_t)cutoff);
                }
            }
        }
    }

    entry->items[position] = const_before_branch(f, pre, IR_U16, 0);
    advance->ops[1] = const_before_branch(f, pre, IR_U16, 1);
    advance->type = IR_U16;
    f->values[counter].type = IR_U16;
    f->values[next].type = IR_U16;
    memset(&f->values[counter].known, 0, sizeof f->values[counter].known);
    memset(&f->values[next].known, 0, sizeof f->values[next].known);
    return 1;
}

int ir_compress_wide_counters(IrFunc *f)
{
    LoopInfo *loops = NULL;
    uint32_t count = 0;
    int changed = 0;

    for (IrValId v = 1; v < f->value_count; ++v) {
        if (f->values[v].is_param && f->values[v].type == IR_U32) {
            collect_natural_loops(f, &loops, &count);
            break;
        }
    }

    for (uint32_t i = 0; i < count; ++i) {
        IrBlock *head = f->blocks[loops[i].header];

        if (head->pred_count != 2u) {
            continue;
        }

        loops[i].preheader = head->preds[head->preds[0] == loops[i].latch ? 1u : 0u];
        changed |= compress_wide_counter(f, &loops[i]);
    }

    free_loop_infos(loops, count);
    return changed;
}

// Bias a private countdown once so the word decrement sets the exit flags directly
static int bias_word_countdown(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrInst *branch = latch->last;
    IrInst *cmp;
    IrInst *step;
    IrBlock *pre;
    IrValList *enter;
    IrValList *back;
    IrValue *count;
    IrValId one, zero;
    uint32_t index;
    int32_t bits;

    if (loop->latch_count != 1u || loop->preheader == IR_BLOCK_NONE || head->pred_count != 2u ||
        !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != head->id ||
        loop->in_loop[branch->u.cond_br.false_target]) {
        return 0;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP || cmp->u.cmp.pred != IR_CMP_NE || cmp->block_id != latch->id ||
        !is_const_i16(f, cmp->ops[1], &bits) || bits != 1) {
        return 0;
    }

    step = f->values[cmp->ops[0]].def_inst;

    if (!step || step->op != IR_SUB || step->type != IR_U16 || step->block_id != latch->id ||
        step->ops[1] != cmp->ops[1]) {
        return 0;
    }

    count = &f->values[step->ops[0]];

    if (!count->is_param || count->def_block != head->id) {
        return 0;
    }

    index = count->def_param_index;
    pre = f->blocks[loop->preheader];
    enter = get_edge_args(pre, head->id);
    back = get_edge_args(latch, head->id);
    ir_func_recompute_uses(f);

    if (!enter || !back || index >= enter->count || index >= back->count || back->items[index] != step->result ||
        count->use_count != 1u || f->values[step->result].use_count != 2u ||
        f->values[cmp->result].use_count != 1u) {
        return 0;
    }

    one = const_before_branch(f, pre, IR_U16, 1u);
    zero = const_before_branch(f, pre, IR_U16, 0u);
    enter->items[index] = insert_count_op(f, pre, pre->last, IR_SUB, IR_U16, enter->items[index], one);
    cmp->ops[1] = zero;
    memset(&f->values[step->ops[0]].known, 0, sizeof f->values[step->ops[0]].known);
    memset(&f->values[step->result].known, 0, sizeof f->values[step->result].known);
    return 1;
}

// A zero byte count takes 256 iterations. Widen it once so each iteration can use a word decrement
static int widen_byte_countdown(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *header = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrBlock *pre, *exit;
    IrInst *branch = latch->last;
    IrInst *cmp;
    IrInst *step;
    IrValId count, initial, wide_one, wide_zero, exit_count = IR_VAL_NONE;
    IrValList *enter, *back;
    uint32_t index, count_uses = 1, step_uses = 2;
    int32_t bits;

    if (loop->latch_count != 1u || loop->preheader == IR_BLOCK_NONE || header->pred_count != 2u ||
        !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != header->id ||
        loop->in_loop[branch->u.cond_br.false_target]) {
        return 0;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || (cmp->op != IR_BOOL &&
        (cmp->op != IR_CMP || (cmp->u.cmp.pred != IR_CMP_NE && cmp->u.cmp.pred != IR_CMP_UGT) ||
         !is_const_i16(f, cmp->ops[1], &bits) || bits != 0))) {
        return 0;
    }

    step = f->values[cmp->ops[0]].def_inst;

    if (!step || step->op != IR_SUB || step->type != IR_U8 || step->block_id != latch->id ||
        !is_const_i16(f, step->ops[1], &bits) || bits != 1) {
        return 0;
    }

    count = step->ops[0];

    if (!f->values[count].is_param || f->values[count].def_block != header->id) {
        return 0;
    }

    index = f->values[count].def_param_index;
    pre = f->blocks[loop->preheader];
    enter = get_edge_args(pre, header->id);
    back = get_edge_args(latch, header->id);

    if (!enter || !back || index >= enter->count || index >= back->count || back->items[index] != step->result) {
        return 0;
    }

    // Count uses on exit edges. Other uses inside the loop would need a byte mask on every trip
    exit = f->blocks[branch->u.cond_br.false_target];

    for (uint32_t k = 0; k < branch->u.cond_br.false_args.count; ++k) {
        if (branch->u.cond_br.false_args.items[k] != step->result) {
            continue;
        }

        if (exit_count != IR_VAL_NONE) {
            return 0;
        }

        exit_count = exit->params[k];

        for (uint32_t j = 0; j < exit->pred_count; ++j) {
            const IrValList *args = get_edge_args(f->blocks[exit->preds[j]], exit->id);

            if (!args || k >= args->count) {
                return 0;
            }

            if (args->items[k] == count) {
                ++count_uses;
            } else if (args->items[k] == step->result) {
                ++step_uses;
            } else {
                return 0;
            }
        }
    }

    ir_func_recompute_uses(f);

    if (f->values[count].use_count != count_uses || f->values[step->result].use_count != step_uses) {
        return 0;
    }

    initial = enter->items[index];
    wide_one = const_before_branch(f, pre, IR_U16, 1);
    wide_zero = const_before_branch(f, pre, IR_U16, 0);

    if (is_const_i16(f, initial, &bits)) {
        enter->items[index] = const_before_branch(f, pre, IR_U16, bits ? (uint16_t)bits : 256u);
    } else {
        // In byte arithmetic, subtracting one maps zero to 255. The final word addition maps it to 256
        IrValId byte_one = const_before_branch(f, pre, IR_U8, 1);
        IrValId minus_one = insert_count_op(f, pre, pre->last, IR_SUB, IR_U8, initial, byte_one);
        IrValId extended = insert_count_op(f, pre, pre->last, IR_ZEXT, IR_U16, minus_one, IR_VAL_NONE);

        enter->items[index] = insert_count_op(f, pre, pre->last, IR_ADD, IR_U16, extended, wide_one);
    }

    f->values[count].type = IR_U16;
    memset(&f->values[count].known, 0, sizeof f->values[count].known);
    step->ops[1] = wide_one;
    step->type = IR_U16;
    f->values[step->result].type = IR_U16;
    memset(&f->values[step->result].known, 0, sizeof f->values[step->result].known);

    if (exit_count != IR_VAL_NONE) {
        IrValId narrow = insert_count_op(f, exit, exit->first, IR_TRUNC, IR_U8, exit_count, IR_VAL_NONE);

        ir_func_replace_all_uses(f, exit_count, narrow);
        f->values[narrow].def_inst->ops[0] = exit_count;
        f->values[exit_count].type = IR_U16;
        memset(&f->values[exit_count].known, 0, sizeof f->values[exit_count].known);
    }

    cmp->ops[0] = step->result;
    if (cmp->op == IR_CMP) {
        cmp->ops[1] = wide_zero;
        cmp->u.cmp.pred = IR_CMP_NE;
    }

    return 1;
}

typedef struct {
    IrInst *load;
    IrInst *store;
    uint16_t offset;
} LoopField;

// Keep up to two disjoint words of one object in registers until this loop exits
static int carry_updated_fields(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *body = f->blocks[loop->header];
    IrInst *branch = body->last;
    IrBlock *pre, *exit;
    IrValList *enter, *back;
    const Symbol *object = NULL;
    IrInst *exit_start;
    LoopField fields[2] = {0};
    unsigned count = 0;
    IrInst *inst;

    if (loop->header != loop->latch || loop->preheader == IR_BLOCK_NONE ||
        body->pred_count != 2u || !branch || branch->op != IR_COND_BR || body->succ_count != 2u) {
        return 0;
    }

    pre = f->blocks[loop->preheader];
    exit = f->blocks[branch->u.cond_br.true_target == body->id
                   ? branch->u.cond_br.false_target : branch->u.cond_br.true_target];
    enter = get_edge_args(pre, body->id);
    back = get_edge_args(body, body->id);

    if (exit->pred_count != 1u || !enter || !back || pre->last->op != IR_BR) {
        return 0;
    }

    for (inst = body->first; inst != branch; inst = inst->next) {
        const IrInst *addr;
        unsigned i;

        if (is_licm_safe(inst)) {
            continue;
        }

        if ((inst->op != IR_LOAD && inst->op != IR_STORE) || inst->u.mem.access_bytes != 2u ||
            (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
            return 0;
        }

        addr = f->values[inst->ops[0]].def_inst;

        if (!addr || addr->op != IR_SYM_ADDR || !addr->u.sym.sym || addr->addr_space != AS_NEAR ||
            addr->block_id == body->id || (object && addr->u.sym.sym != object)) {
            return 0;
        }

        object = addr->u.sym.sym;

        for (i = 0; i < count; ++i) {
            uint16_t delta = (uint16_t)((uint32_t)addr->u.sym.offset - fields[i].offset);

            if (delta == 0u) {
                break;
            }

            if (delta == 1u || delta == UINT16_MAX) {
                return 0;
            }
        }

        if (inst->op == IR_LOAD) {
            if (i != count || count == 2u || (inst->type != IR_U16 && inst->type != IR_I16)) {
                return 0;
            }

            fields[count].load = inst;
            fields[count].offset = (uint16_t)addr->u.sym.offset;
            ++count;
        } else {
            if (i == count || fields[i].store || fields[i].load->ops[0] != inst->ops[0] ||
                f->values[inst->ops[1]].type != fields[i].load->type) {
                return 0;
            }

            fields[i].store = inst;
        }
    }

    if (!count || !fields[0].store || (count == 2u && !fields[1].store)) {
        return 0;
    }

    exit_start = exit->first;

    for (unsigned i = 0; i < count; ++i) {
        IrInst *load = fields[i].load;
        IrInst *store = fields[i].store;
        IrValId carried = ir_block_add_param(f, body, load->type, AS_NONE);

        ir_func_replace_all_uses(f, load->result, carried);
        ir_block_remove(body, load);
        ir_block_insert_before(pre, pre->last, load);
        f->values[load->result].def_block = pre->id;
        ir_vallist_push(f, enter, load->result);
        ir_vallist_push(f, back, store->ops[1]);
        ir_block_remove(body, store);
        ir_block_insert_before(exit, exit_start, store);
    }

    return 1;
}


// Repeat a short load/update/store body in its original memory order and count groups of iterations
static int unroll_counted_update(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *body = f->blocks[loop->header];
    IrBlock *pre;
    IrInst *branch = body->last;
    IrInst *load, *update, *store, *step, *test;
    IrValList *enter;
    IrType type;
    int32_t trips, one;
    uint32_t factor;

    if (loop->latch != loop->header || loop->preheader == IR_BLOCK_NONE || body->pred_count != 2u ||
        body->param_count != 1u || body->inst_count != 6u || branch->op != IR_COND_BR ||
        branch->u.cond_br.true_target != body->id || branch->u.cond_br.true_args.count != 1u ||
        branch->u.cond_br.false_args.count != 0u) {
        return 0;
    }

    load = body->first;
    update = load->next;
    store = update->next;
    step = store->next;
    test = step->next;
    type = f->values[body->params[0]].type;
    pre = f->blocks[loop->preheader];
    enter = get_edge_args(pre, body->id);

    int is_ne_zero = 0;

    if (test->op == IR_BOOL && test->ops[0] == step->result) {
        is_ne_zero = 1;
    } else if (test->op == IR_CMP && test->u.cmp.pred == IR_CMP_NE &&
               test->ops[0] == step->result) {
        int32_t z = 1;

        if (is_const_i16(f, test->ops[1], &z) && z == 0) {
            is_ne_zero = 1;
        }
    }

    if (!enter || enter->count != 1u || (type != IR_U8 && type != IR_U16) ||
        !is_const_i16(f, enter->items[0], &trips) ||
        load->op != IR_LOAD || (update->op != IR_ADD && update->op != IR_SUB) ||
        update->ops[0] != load->result || !is_const_i16(f, update->ops[1], &one) || one != 1 ||
        store->op != IR_STORE || store->ops[0] != load->ops[0] || store->ops[1] != update->result ||
        (step->op != IR_SUB && !(step->op == IR_ADD && trips == 0)) ||
        step->ops[0] != body->params[0] || !is_const_i16(f, step->ops[1], &one) || one != 1 ||
        !is_ne_zero || branch->ops[0] != test->result ||
        branch->u.cond_br.true_args.items[0] != step->result) {
        return 0;
    }

    if (trips == 0) {
        trips = type == IR_U8 ? 256 : 65536;
    }

    if (trips < 16 || trips % 4 != 0) {
        return 0;
    }

    ir_func_recompute_uses(f);

    if (f->values[load->result].use_count != 1u || f->values[update->result].use_count != 1u ||
        f->values[body->params[0]].use_count != 1u || f->values[step->result].use_count != 2u ||
        f->values[test->result].use_count != 1u) {
        return 0;
    }

    // Sixteen near word updates still fit a short back edge; amortize their size across long loops
    factor = trips >= 256 && trips % 16 == 0 && load->u.mem.access_bytes == 2u &&
             f->values[load->ops[0]].addr_space == AS_NEAR && f->values[load->ops[0]].def_inst &&
             f->values[load->ops[0]].def_inst->op == IR_SYM_ADDR ? 16u : 4u;
    step->op = IR_SUB;
    enter->items[0] = const_before_branch(f, pre, type, (uint16_t)(trips / factor));

    for (uint32_t i = 1; i < factor; ++i) {
        const IrInst *body_ops[] = {load, update, store};
        IrValId old[2], fresh[2];
        uint32_t n = 0;

        for (uint32_t j = 0; j < 3u; ++j) {
            const IrInst *inst = body_ops[j];
            IrInst *copy = ir_inst_create(f, inst->op, inst->type, inst->addr_space);

            copy->u = inst->u;
            copy->op_count = inst->op_count;

            for (uint32_t k = 0; k < inst->op_count; ++k) {
                copy->ops[k] = remap_val(inst->ops[k], old, fresh, n);
            }

            ir_block_insert_before(body, step, copy);

            if (copy->result != IR_VAL_NONE) {
                f->values[copy->result].def_block = body->id;
                old[n] = inst->result;
                fresh[n++] = copy->result;
            }

        }
    }

    return 1;
}

// Intersect the loop range with the guard that leads to useful work
static int intersect_loop_guard(const IrFunc *f, const IrInst *cmp, IrValId iv, int keep_true,
                                int signed_loop, int32_t *first, int32_t *end)
{
    int32_t value;
    int upper;
    int inclusive;
    int signed_cmp;
    IrCmpPred pred;

    if (!cmp || cmp->op != IR_CMP || cmp->ops[0] != iv ||
        !is_const_i16(f, cmp->ops[1], &value)) {
        return 0;
    }

    pred = cmp->u.cmp.pred;

    if (pred == IR_CMP_EQ || pred == IR_CMP_NE) {
        return 0;
    }

    signed_cmp = pred >= IR_CMP_SLT;

    if (signed_cmp != signed_loop) {
        return 0;
    }

    value = signed_cmp ? (int16_t)value : (uint16_t)value;
    upper = pred == IR_CMP_ULT || pred == IR_CMP_ULE ||
            pred == IR_CMP_SLT || pred == IR_CMP_SLE;
    inclusive = pred == IR_CMP_ULE || pred == IR_CMP_UGE ||
                pred == IR_CMP_SLE || pred == IR_CMP_SGE;

    if (!keep_true) {
        upper = !upper;
        inclusive = !inclusive;
    }

    if (upper) {
        int32_t stop = value + inclusive;

        if (stop < *end) {
            *end = stop;
        }
    } else {
        int32_t start = value + !inclusive;

        if (start > *first) {
            *first = start;
        }
    }

    return 1;
}

typedef struct {
    IrSlotId slot;
    int32_t offset;
    uint32_t stride;
} LocalPointerSeries;

static int local_pointer_series(const IrFunc *f, IrValId value, IrValId iv, LocalPointerSeries *series)
{
    const IrInst *address = f->values[value].def_inst;
    const IrInst *base;
    int64_t offset;

    if (!address || address->op != IR_PTR_ADD || address->type != IR_PTR16 ||
        address->op_count != 2u || address->ops[1] != iv) {
        return 0;
    }

    base = f->values[address->ops[0]].def_inst;

    if (!base || base->op != IR_SLOT_ADDR) {
        return 0;
    }

    offset = (int64_t)base->u.slot.offset + address->u.ptr_add.imm_offset;

    if (offset < 0 || offset > UINT16_MAX) {
        return 0;
    }

    series->slot = base->u.slot.slot_id;
    series->offset = (int32_t)offset;
    series->stride = address->u.ptr_add.scale;
    return 1;
}

static int table_entry_offset(const IrFunc *f, const IrInst *load, const LocalPointerSeries *table,
                              int32_t count, const LocalPointerSeries *data, int32_t *offset)
{
    const IrInst *address = f->values[load->ops[0]].def_inst;
    int32_t relative;

    if (!address || address->op != IR_SLOT_ADDR || address->u.slot.slot_id != table->slot ||
        load->type != IR_PTR16 || load->u.mem.access_bytes != 2u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    if (address->u.slot.offset < table->offset) {
        return 0;
    }

    relative = address->u.slot.offset - table->offset;

    if (relative % 2 || relative / 2 >= count) {
        return 0;
    }

    *offset = data->offset + (relative / 2) * data->stride;
    return 1;
}

// On the normal exit, both the final index and the failed comparison can be used as data
static IrValId fixed_loop_exit_values(IrFunc *f, const LoopInfo *loop, uint32_t original_blocks,
                                      IrValId iv, IrValId limit, int32_t end)
{
    IrBlock *header = f->blocks[loop->header];
    IrValId guard = header->last->ops[0];
    IrValId done = const_before_branch(f, header, IR_I1, 0);
    uint32_t bi;

    if (f->values[iv].type != f->values[limit].type) {
        limit = const_before_branch(f, header, f->values[iv].type, (uint16_t)end);
    }

    for (bi = 0; bi < original_blocks; ++bi) {
        if (!loop->in_loop[bi]) {
            ir_block_replace_uses(f->blocks[bi], iv, limit);
            ir_block_replace_uses(f->blocks[bi], guard, done);
        }
    }

    return done;
}

// Replace reads of private pointer-table entries with their known destinations
static int simplify_local_pointer_table(IrFunc *f, const LoopInfo *loop)
{
    IrValId iv, init, limit;
    IrBlockId body_id, exit_id;
    IrBlock *header, *body, *exit;
    IrInst *inst, *store = NULL;
    LocalPointerSeries table, data;
    int32_t first, count, offset;
    uint32_t bi, reads = 0, address_uses = 0;

    if (loop->block_count != 2u ||
        !match_simple_counted_loop(f, loop, 1, 1, &iv, &init, &limit, &body_id, &exit_id) ||
        body_id != loop->latch || !is_const_i16(f, init, &first) || first != 0 ||
        !is_const_i16(f, limit, &count) || count <= 0 || count > INT16_MAX) {
        return 0;
    }

    header = f->blocks[loop->header];
    body = f->blocks[body_id];
    exit = f->blocks[exit_id];

    if (exit->pred_count != 1u) {
        return 0;
    }

    for (inst = header->first; inst != header->last; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_SLOT_ADDR && inst->result != header->last->ops[0]) {
            return 0;
        }
    }

    for (inst = body->first; inst != body->last; inst = inst->next) {
        if (inst->op == IR_STORE && !store) {
            store = inst;
        } else if (inst->op != IR_ADD && inst->op != IR_CONST && inst->op != IR_SLOT_ADDR &&
                   inst->op != IR_PTR_ADD) {
            return 0;
        }
    }

    if (!store || store->u.mem.access_bytes != 2u ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !local_pointer_series(f, store->ops[0], iv, &table) || table.stride != 2u ||
        !local_pointer_series(f, store->ops[1], iv, &data) || table.slot == data.slot ||
        f->slots[table.slot].is_param || f->slots[table.slot].is_volatile ||
        (uint32_t)table.offset + (uint32_t)count * 2u > f->slots[table.slot].size ||
        (uint64_t)data.offset + (uint64_t)(count - 1) * data.stride > UINT16_MAX ||
        (uint64_t)data.offset + (uint64_t)(count - 1) * data.stride > f->slots[data.slot].size) {
        return 0;
    }

    ir_func_recompute_uses(f);

    if (f->values[store->ops[0]].use_count != 1u) {
        return 0;
    }

    // Count every use of a table address, including call arguments and branch arguments
    for (bi = 0; bi < f->block_count; ++bi) {
        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM ||
                ((inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) &&
                 inst->u.slot.slot_id == table.slot)) {
                return 0;
            }

            if (inst->op == IR_SLOT_ADDR && inst->u.slot.slot_id == table.slot) {
                address_uses += f->values[inst->result].use_count;
            } else if (bi == exit_id && inst->op == IR_LOAD &&
                       table_entry_offset(f, inst, &table, count, &data, &offset)) {
                ++reads;
            }
        }
    }

    if (!reads || address_uses != 1u + reads) {
        return 0;
    }

    for (inst = exit->first; inst; inst = inst->next) {
        if (inst->op == IR_LOAD && table_entry_offset(f, inst, &table, count, &data, &offset)) {
            inst->op = IR_SLOT_ADDR;
            inst->op_count = 0;
            inst->addr_space = AS_STACK;
            inst->u.slot.slot_id = data.slot;
            inst->u.slot.offset = offset;
            inst->u.slot.mem_flags = 0;
            f->values[inst->result].addr_space = AS_STACK;
        }
    }

    header->last->ops[0] = fixed_loop_exit_values(f, loop, f->block_count, iv, limit, count);
    return 1;
}

// Expand small fixed local initializers so constant propagation can resolve their offsets and values
static int unroll_local_array_fill(IrFunc *f, const LoopInfo *loop)
{
    IrValId original[24], copies[24];
    IrValId iv, init, limit;
    IrBlockId body_id, exit_id;
    IrBlock *header, *body;
    IrInst *inst;
    int32_t start, end, iteration;
    int direction = 1;
    unsigned stores = 0;
    unsigned trips;
    IrSlotId slots[24];
    IrInst *writes[12][24];
    int independent = 1;

    if (loop->block_count != 2u) {
        return 0;
    }

    if (!match_simple_counted_loop(f, loop, 1, direction, &iv, &init, &limit, &body_id, &exit_id)) {
        direction = -1;

        if (!match_simple_counted_loop(f, loop, 1, direction, &iv, &init, &limit, &body_id, &exit_id)) {
            return 0;
        }
    }

    header = f->blocks[loop->header];
    body = f->blocks[body_id];

    if (body_id != loop->latch || !is_const_i16(f, init, &start) || !is_const_i16(f, limit, &end) ||
        body->inst_count >= 24u) {
        return 0;
    }

    // Interpret the bounds with the comparison's signedness, including descending loops through zero
    if (f->values[header->last->ops[0]].def_inst->u.cmp.pred >= IR_CMP_SLT) {
        start = (int16_t)start;
        end = (int16_t)end;
    } else {
        start = (uint16_t)start;
        end = (uint16_t)end;
    }

    if ((end - start) * direction < 2 || (end - start) * direction > 12) {
        return 0;
    }

    trips = (unsigned)((end - start) * direction);

    for (inst = header->first; inst != header->last; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_SLOT_ADDR && inst->result != header->last->ops[0]) {
            return 0;
        }
    }

    for (inst = body->first; inst != body->last; inst = inst->next) {
        if (inst->op == IR_STORE) {
            const IrInst *address = f->values[inst->ops[0]].def_inst;
            const IrInst *base = address && address->op == IR_PTR_ADD ? f->values[address->ops[0]].def_inst : NULL;

            if (!base || base->op != IR_SLOT_ADDR || !ir_type_is_int(f->values[inst->ops[1]].type) ||
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                return 0;
            }

            slots[stores] = base->u.slot.slot_id;

            if (independent) {
                LocalPointerSeries series;
                int32_t low = direction > 0 ? start : end + 1;
                int32_t high = direction > 0 ? end - 1 : start;
                unsigned j;

                if (low < 0 || !local_pointer_series(f, inst->ops[0], iv, &series) ||
                    series.stride < inst->u.mem.access_bytes ||
                    (uint64_t)series.offset + (uint64_t)high * series.stride + inst->u.mem.access_bytes >
                    f->slots[slots[stores]].size) {
                    independent = 0;
                }

                for (j = 0; j < stores; ++j) {
                    if (slots[j] == slots[stores]) {
                        independent = 0;
                    }
                }
            }

            ++stores;
        } else if (inst->op != IR_CONST && inst->op != IR_ADD && inst->op != IR_SUB &&
                   inst->op != IR_PTR_ADD && inst->op != IR_SLOT_ADDR && inst->op != IR_TRUNC &&
                   inst->op != IR_ZEXT && inst->op != IR_SEXT) {
            return 0;
        }
    }

    if (!stores) {
        return 0;
    }

    original[0] = iv;

    for (iteration = start; iteration != end; iteration += direction) {
        uint32_t values = 1u;
        unsigned store_index = 0;

        copies[0] = const_before_branch(f, header, f->values[iv].type, (uint16_t)iteration);

        for (inst = body->first; inst != body->last; inst = inst->next) {
            IrInst *copy = ir_inst_create(f, inst->op, inst->type, inst->addr_space);
            uint32_t operand;

            copy->u = inst->u;
            copy->op_count = inst->op_count;

            for (operand = 0; operand < inst->op_count; ++operand) {
                copy->ops[operand] = remap_val(inst->ops[operand], original, copies, values);
            }

            ir_block_insert_before(header, header->last, copy);

            if (copy->op == IR_STORE && independent) {
                writes[(iteration - start) * direction][store_index++] = copy;
            }

            if (copy->result != IR_VAL_NONE) {
                f->values[copy->result].def_block = header->id;
                original[values] = inst->result;
                copies[values++] = copy->result;
            }
        }
    }

    // Independent arrays can be filled together by width and address for fewer mode changes
    if (independent && stores > 1u) {
        unsigned stream, n;

        for (stream = 0; stream < stores; ++stream) {
            for (n = 0; n < trips; ++n) {
                IrInst *write = writes[direction > 0 ? n : trips - 1u - n][stream];

                ir_block_remove(header, write);
                ir_block_insert_before(header, header->last, write);
            }
        }
    }

    header->last->ops[0] = fixed_loop_exit_values(f, loop, f->block_count, iv, limit, end);
    return 1;
}

typedef struct {
    IrBlock *block[48];
    IrValId originals[512];
    IrValId values[512];
    uint32_t count;
} ScanIteration;

static IrValList scan_arguments(IrFunc *f, IrValList args, const ScanIteration *copy)
{
    IrValList result;
    uint32_t i;

    memset(&result, 0, sizeof result);

    for (i = 0; i < args.count; ++i) {
        ir_vallist_push(f, &result, remap_val(args.items[i], copy->originals, copy->values, copy->count));
    }

    return result;
}

static IrBlockId scan_target(const LoopInfo *loop, const ScanIteration *copy, IrBlockId original)
{
    uint32_t i;

    for (i = 0; i < loop->block_count; ++i) {
        if (loop->blocks[i] == original) {
            return copy->block[i]->id;
        }
    }

    return loop->header == IR_BLOCK_NONE ? original : IR_BLOCK_NONE;
}

// Copy one iteration, including its conditional calls or stores and the values passed down each edge
static IrBlockId copy_scan_iteration(IrFunc *f, const LoopInfo *loop, IrValId iv, IrValId iteration,
                                     IrBlockId first, IrBlockId exit_id, IrInst **tail,
                                     ScanIteration *mapping)
{
    ScanIteration copy = {0};
    uint32_t i;

    copy.originals[0] = iv;
    copy.values[0] = iteration;
    copy.count = 1u;

    for (i = 0; i < loop->block_count; ++i) {
        IrBlock *original = f->blocks[loop->blocks[i]];
        IrBlock *block;
        const IrInst *inst;
        uint32_t j;

        if (original->id == loop->header) {
            continue;
        }

        block = ir_func_add_block(f, original->name);
        copy.block[i] = block;

        if (loop->header == IR_BLOCK_NONE) {
            block->loop_depth = original->loop_depth;
        }

        for (j = 0; j < original->param_count; ++j) {
            IrValId id = original->params[j];

            copy.originals[copy.count] = id;
            copy.values[copy.count++] = ir_block_add_param(f, block, f->values[id].type, f->values[id].addr_space);
        }

        for (inst = original->first; inst; inst = inst->next) {
            IrInst *clone = ir_inst_create(f, inst->op, inst->type, inst->addr_space);

            clone->u = inst->u;
            clone->op_count = inst->op_count;
            ir_block_append(block, clone);

            if (clone->result != IR_VAL_NONE) {
                copy.originals[copy.count] = inst->result;
                copy.values[copy.count++] = clone->result;
                f->values[clone->result].def_block = block->id;
            }
        }
    }

    for (i = 0; i < loop->block_count; ++i) {
        IrBlock *original = f->blocks[loop->blocks[i]];
        const IrInst *inst;
        IrInst *clone;

        if (original->id == loop->header) {
            continue;
        }

        clone = copy.block[i]->first;

        for (inst = original->first; inst; inst = inst->next, clone = clone->next) {
            uint32_t j;

            for (j = 0; j < inst->op_count; ++j) {
                clone->ops[j] = remap_val(inst->ops[j], copy.originals, copy.values, copy.count);
            }

            if (inst->op == IR_BR) {
                if (original->id == loop->latch) {
                    clone->u.br.target = exit_id;
                    memset(&clone->u.br.args, 0, sizeof clone->u.br.args);
                    *tail = clone;
                } else {
                    clone->u.br.target = scan_target(loop, &copy, inst->u.br.target);
                    clone->u.br.args = scan_arguments(f, inst->u.br.args, &copy);
                }
            } else if (inst->op == IR_COND_BR) {
                clone->u.cond_br.true_target = scan_target(loop, &copy, inst->u.cond_br.true_target);
                clone->u.cond_br.false_target = scan_target(loop, &copy, inst->u.cond_br.false_target);
                clone->u.cond_br.true_args = scan_arguments(f, inst->u.cond_br.true_args, &copy);
                clone->u.cond_br.false_args = scan_arguments(f, inst->u.cond_br.false_args, &copy);
            } else if (inst->op == IR_CALL) {
                clone->u.call.callee_val = remap_val(inst->u.call.callee_val, copy.originals, copy.values, copy.count);
                clone->u.call.sret_ptr = remap_val(inst->u.call.sret_ptr, copy.originals, copy.values, copy.count);
                clone->u.call.args = scan_arguments(f, inst->u.call.args, &copy);
            }
        }
    }

    if (mapping) {
        *mapping = copy;
    }

    return scan_target(loop, &copy, first);
}

typedef struct {
    IrBlock *test;
    IrBlock *store;
    IrInst *read_address;
    IrInst *write_address;
} NearByteGuard;

static IrInst *near_guard_address(const IrFunc *f, IrValId address)
{
    IrInst *add = f->values[address].def_inst;

    if (!add || add->op != IR_PTR_ADD || add->type != IR_PTR16 ||
        add->addr_space != AS_NEAR || add->op_count != 1u ||
        add->u.ptr_add.imm_offset < -64 || add->u.ptr_add.imm_offset > 64) {
        return NULL;
    }

    return add;
}

static IrBlock *match_near_byte_guard(IrFunc *f, IrBlock *test, NearByteGuard *guard,
                                     int allow_prefix)
{
    IrInst *branch = test->last;
    IrInst *cond, *load, *address, *write;
    IrBlock *store, *join;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.false_args.count) {
        return NULL;
    }

    cond = f->values[branch->ops[0]].def_inst;

    if (!cond || cond->op != IR_BOOL || cond->block_id != test->id) {
        return NULL;
    }

    load = f->values[cond->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->block_id != test->id ||
        load->u.mem.access_bytes != 1u || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return NULL;
    }

    address = near_guard_address(f, load->ops[0]);
    store = f->blocks[branch->u.cond_br.false_target];
    join = f->blocks[branch->u.cond_br.true_target];

    if (!address || address->block_id != test->id ||
        (test->first != address &&
         !(allow_prefix && test->first->op == IR_PTR_ADD && test->first->next == address)) ||
        address->next != load || load->next != cond || cond->next != branch ||
        store == test || join == test || store == join || store->pred_count != 1u ||
        !store->last || store->last->op != IR_BR || store->last->u.br.target != join->id) {
        return NULL;
    }

    write = store->first;

    if (write && write->op == IR_PTR_ADD) {
        write = write->next;
    }

    if (!write || write->op != IR_STORE || write->u.mem.access_bytes != 1u ||
        (write->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return NULL;
    }

    guard->write_address = near_guard_address(f, write->ops[0]);

    if (!guard->write_address || guard->write_address->ops[0] != address->ops[0] ||
        guard->write_address->u.ptr_add.imm_offset != address->u.ptr_add.imm_offset ||
        (guard->write_address != address && guard->write_address != store->first)) {
        return NULL;
    }

    guard->test = test;
    guard->store = store;
    guard->read_address = address;
    return join;
}

static int guard_region_values_local(const IrFunc *f, const LoopInfo *region, const IrInst *start,
                                     unsigned value_limit, int divide)
{
    uint32_t b, total = 0;

    for (b = 0; b < region->block_count; ++b) {
        const IrBlock *block = f->blocks[region->blocks[b]];
        const IrInst *inst;
        uint32_t other;

        const IrInst *first = start && b == 0 ? start : block->first;
        uint32_t params = start && b == 0 ? 0 : block->param_count;

        total += params;

        for (inst = first; inst; inst = inst->next) {
            switch (inst->op) {
            case IR_PTR_ADD: case IR_LOAD: case IR_STORE: case IR_BOOL:
            case IR_ADD: case IR_SUB: case IR_AND: case IR_CONST: case IR_BR: case IR_COND_BR:
                break;
            case IR_CMP: case IR_TRUNC: case IR_ZEXT: case IR_LSHR: case IR_OR: case IR_INLINE_MARK:
            case IR_PTR_TO_INT:
                if (start || divide)
                    break;

                return 0;
            case IR_UDIV: case IR_DIVMOD_REM: case IR_SHL: case IR_MUL:
                if (divide)
                    break;

                return 0;
            default:
                return 0;
            }

            total += inst->result != IR_VAL_NONE;
        }

        for (other = 0; other < f->block_count; ++other) {
            const IrInst *use;
            uint32_t p;

            uint32_t member;

            for (member = 0; member < region->block_count; ++member) {
                if (region->blocks[member] == other) {
                    break;
                }
            }

            if (member != region->block_count) {
                continue;
            }

            for (use = f->blocks[other]->first; use; use = use->next) {
                for (p = 0; p < params; ++p) {
                    if (ir_inst_uses_value(use, block->params[p])) {
                        return 0;
                    }
                }

                for (inst = first; inst; inst = inst->next) {
                    if (inst->result != IR_VAL_NONE && ir_inst_uses_value(use, inst->result)) {
                        return 0;
                    }
                }
            }
        }
    }

    return total < value_limit;
}

static int zero_quotient_prefix_stop(const IrFunc *f, const IrInst *divide, IrValId index,
                                     IrValId quotient, int32_t initial, int32_t *stop)
{
    const IrInst *divisor = f->values[divide->ops[1]].def_inst;
    const IrInst *sum = f->values[divide->ops[0]].def_inst;
    const IrInst *double_index;
    int32_t one;

    if (!divisor || divisor->op != IR_SUB || divisor->type != IR_U16 ||
        !is_const_i16(f, divisor->ops[1], &one) || one != 1 ||
        !sum || sum->op != IR_ADD || sum->type != IR_U16 || initial > 32767) {
        return 0;
    }

    double_index = f->values[divisor->ops[0]].def_inst;
    if (!double_index || double_index->op != IR_SHL || double_index->type != IR_U16 || double_index->ops[0] != index ||
        !is_const_i16(f, double_index->ops[1], &one) || one != 1) {
        return 0;
    }

    for (uint32_t side = 0; side < 2u; ++side) {
        const IrInst *product = f->values[sum->ops[side]].def_inst;
        const IrKnown *bound = &f->values[sum->ops[1u - side]].known;

        if (product && product->op == IR_MUL && product->type == IR_U16 &&
            ((product->ops[0] == quotient && product->ops[1] == index) ||
             (product->ops[1] == quotient && product->ops[0] == index)) &&
            bound->valid && bound->umax < UINT16_MAX) {
            *stop = (int32_t)((bound->umax + 1u) / 2u);
            return *stop > 0 && initial - *stop >= 16;
        }
    }

    return 0;
}

static int split_zero_quotient_prefix(IrFunc *f, IrBlock *loop)
{
    IrInst *branch = loop->last;
    const IrInst *compare, *step, *divide, *carry;
    IrBlock *pre, *fast;
    IrBlockId region_block = loop->id;
    IrBlockId pre_id, fast_id;
    IrValList *start, *back;
    IrValId index, quotient, zero, fast_next, fast_dividend, fast_quotient, fast_remainder;
    IrValId fast_args[2], slow_args[2];
    uint32_t position, carried;
    int32_t one, initial, stop;
    LoopInfo region = {0};
    ScanIteration mapping;

    if (loop->pred_count != 2u || loop->param_count != 2u || loop->inst_count > 40u ||
        !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != loop->id ||
        branch->u.cond_br.false_target == loop->id) {
        return 0;
    }

    compare = f->values[branch->ops[0]].def_inst;
    if (!compare || compare->op != IR_CMP || compare->u.cmp.pred != IR_CMP_NE ||
        !is_const_i16(f, compare->ops[1], &one) || one != 0) {
        return 0;
    }

    step = f->values[compare->ops[0]].def_inst;
    if (!step || step->op != IR_SUB || step->type != IR_U16 || step->block_id != loop->id ||
        !is_const_i16(f, step->ops[1], &one) || one != 1) {
        return 0;
    }

    index = step->ops[0];
    if (!f->values[index].is_param || f->values[index].type != IR_U16 ||
        f->values[index].def_block != loop->id) {
        return 0;
    }

    position = f->values[index].def_param_index;
    carried = 1u - position;
    quotient = loop->params[carried];
    pre_id = loop->preds[0] == loop->id ? loop->preds[1] : loop->preds[0];
    pre = f->blocks[pre_id];

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != loop->id) {
        return 0;
    }

    start = &pre->last->u.br.args;
    back = &branch->u.cond_br.true_args;
    zero = start->items[carried];

    if (f->values[quotient].type != IR_U16 || back->items[position] != step->result ||
        !is_const_i16(f, zero, &one) || one != 0 ||
        !is_const_i16(f, start->items[position], &initial) || initial <= 0) {
        return 0;
    }

    carry = f->values[back->items[carried]].def_inst;
    if (!carry || carry->op != IR_AND || carry->block_id != loop->id ||
        !is_const_i16(f, carry->ops[1], &one)) {
        return 0;
    }

    divide = f->values[carry->ops[0]].def_inst;
    if (!divide || divide->op != IR_UDIV || divide->type != IR_U16 || divide->block_id != loop->id ||
        !divide->next || divide->next->op != IR_DIVMOD_REM || divide->next->ops[0] != divide->result ||
        !zero_quotient_prefix_stop(f, divide, index, quotient, initial, &stop)) {
        return 0;
    }

    for (const IrInst *inst = loop->first; inst != branch; inst = inst->next) {
        if (ir_op_has_side_effect(inst->op) && inst->op != IR_STORE && inst->op != IR_INLINE_MARK) {
            return 0;
        }
    }

    // The dividend cannot reach the divisor while the index is above stop and the quotient is zero
    region.header = region.latch = IR_BLOCK_NONE;
    region.blocks = &region_block;
    region.block_count = 1u;
    fast_id = copy_scan_iteration(f, &region, IR_VAL_NONE, IR_VAL_NONE, loop->id, IR_BLOCK_NONE, NULL, &mapping);
    fast = f->blocks[fast_id];
    fast_next = remap_val(step->result, mapping.originals, mapping.values, mapping.count);
    fast_dividend = remap_val(divide->ops[0], mapping.originals, mapping.values, mapping.count);
    fast_quotient = remap_val(divide->result, mapping.originals, mapping.values, mapping.count);
    fast_remainder = remap_val(divide->next->result, mapping.originals, mapping.values, mapping.count);

    ir_func_replace_all_uses(f, fast->params[carried], zero);
    ir_func_replace_all_uses(f, fast_remainder, fast_dividend);
    ir_block_remove(fast, f->values[fast_remainder].def_inst);
    ir_func_replace_all_uses(f, fast_quotient, zero);
    ir_block_remove(fast, f->values[fast_quotient].def_inst);

    IrValId limit = const_before_branch(f, pre, IR_U16, (uint16_t)stop);
    ir_block_remove(fast, fast->last);
    IrValId keep_going = ir_build_cmp(f, fast, IR_CMP_UGT, fast_next, limit)->result;

    fast_args[position] = fast_next;
    slow_args[position] = limit;
    fast_args[carried] = slow_args[carried] = zero;
    ir_build_cond_br(f, fast, keep_going, fast_id, fast_args, 2u, loop->id, slow_args, 2u);
    pre->last->u.br.target = fast_id;
    return 1;
}

int ir_split_zero_quotient_prefix(IrFunc *f)
{
    ir_func_rebuild_cfg(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        if (split_zero_quotient_prefix(f, f->blocks[i])) {
            return 1;
        }
    }

    return 0;
}

static int version_word_divide_loop(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *pre = NULL;
    IrValId divisor = IR_VAL_NONE;
    IrValList incoming;
    LoopInfo region;
    IrBlockId fast;
    IrInst *limit;
    IrInst *fits;

    if (loop->block_count > 4u || loop->latch_count != 1u || head->pred_count != 2u) {
        return 0;
    }

    for (uint32_t i = 0; i < head->pred_count; ++i) {
        IrBlockId pred = head->preds[i];

        if (!loop->in_loop[pred]) {
            pre = f->blocks[pred];
        }
    }

    if (!pre || !pre->last || pre->last->op != IR_BR || pre->last->u.br.target != head->id) {
        return 0;
    }

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        const IrBlock *block = f->blocks[loop->blocks[i]];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            const IrInst *scaled;

            if (inst->op != IR_UDIV) {
                continue;
            }

            // A shifted invariant can use the byte divider for every trip on the fast side
            scaled = f->values[inst->ops[1]].def_inst;
            if (divisor != IR_VAL_NONE || inst->type != IR_U16 || !inst->next ||
                inst->next->op != IR_DIVMOD_REM || inst->next->ops[0] != inst->result ||
                !scaled || scaled->op != IR_LSHR || loop->in_loop[scaled->block_id] ||
                !f->values[inst->ops[1]].known.valid || f->values[inst->ops[1]].known.umin > 255u ||
                ir_unsigned_max_at(f, inst->ops[1], block->id) <= 255u) {
                return 0;
            }

            divisor = inst->ops[1];
        }
    }

    if (divisor == IR_VAL_NONE || !guard_region_values_local(f, loop, NULL, 48u, 1)) {
        return 0;
    }

    incoming = pre->last->u.br.args;
    region = *loop;
    // Keep both the back edge and each exit intact in the cloned loop
    region.header = region.latch = IR_BLOCK_NONE;
    fast = copy_scan_iteration(f, &region, IR_VAL_NONE, IR_VAL_NONE, head->id, IR_BLOCK_NONE, NULL, NULL);
    ir_block_remove(pre, pre->last);
    limit = ir_build_const(f, pre, IR_U16, 256u);
    fits = ir_build_cmp(f, pre, IR_CMP_ULT, divisor, limit->result);
    ir_build_cond_br(f, pre, fits->result, fast, incoming.items, incoming.count,
                     head->id, incoming.items, incoming.count);
    return 1;
}

int ir_version_word_divide_loops(IrFunc *f)
{
    LoopInfo *loops = NULL;
    uint32_t count = 0;
    int changed = 0;

    collect_natural_loops(f, &loops, &count);

    for (uint32_t i = 0; i < count && !changed; ++i) {
        changed = version_word_divide_loop(f, &loops[i]);
    }

    free_loop_infos(loops, count);
    return changed;
}

static int region_has_block(const LoopInfo *region, IrBlockId block);

// A base use the biased fast copy can rewrite: a byte load straight from it or a nearby offset
static int near_head_base_use(const IrInst *inst, IrValId base, int32_t min, int32_t max)
{
    uint32_t i;

    if (inst->op == IR_LOAD && inst->ops[0] == base) {
        return inst->u.mem.access_bytes == 1u;
    }

    if (inst->op == IR_PTR_ADD && inst->ops[0] == base) {
        return inst->op_count == 1u && inst->u.ptr_add.imm_offset >= min &&
               inst->u.ptr_add.imm_offset <= max;
    }

    for (i = 0; i < inst->op_count; ++i) {
        if (inst->ops[i] == base) {
            return 0;
        }
    }

    return !ir_inst_uses_value(inst, base);
}

// The tail of the block before the guards that reads the base cell and tests it, which the
// dispatch can run ahead of so the bias add happens while the accumulator is still 16-bit
static IrInst *near_guard_head(const IrFunc *f, const IrBlock *pred, const IrBlock *entry,
                               const LoopInfo *region, IrValId base, int32_t min, int32_t max)
{
    const IrInst *base_def = f->values[base].def_inst;
    const IrInst *branch = pred->last;
    IrInst *head;
    const IrInst *inst;
    uint32_t count = 0;
    int reads_base = 0;
    IrBlockId outside;
    uint32_t other;

    if (!base_def || base_def->block_id != pred->id || !base_def->next || !branch ||
        branch->op != IR_COND_BR || pred->cold) {
        return NULL;
    }

    outside = branch->u.cond_br.true_target == entry->id ? branch->u.cond_br.false_target :
              branch->u.cond_br.false_target == entry->id ? branch->u.cond_br.true_target :
              IR_BLOCK_NONE;

    if (outside == IR_BLOCK_NONE || outside == entry->id || region_has_block(region, outside)) {
        return NULL;
    }

    head = base_def->next;

    for (inst = head; inst; inst = inst->next) {
        switch (inst->op) {
        case IR_LOAD:
            if (inst->u.mem.access_bytes != 1u || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                return NULL;
            }

            reads_base |= inst->ops[0] == base;
            break;
        case IR_PTR_ADD: case IR_ADD: case IR_SUB: case IR_AND: case IR_CONST:
        case IR_TRUNC: case IR_ZEXT: case IR_CMP: case IR_BOOL: case IR_COND_BR:
            break;
        default:
            return NULL;
        }

        if (!near_head_base_use(inst, base, min, max) || ++count > 16u) {
            return NULL;
        }
    }

    if (!reads_base) {
        return NULL;
    }

    // Each copy gets its own values, so nothing past the guards may read the originals
    for (other = 0; other < f->block_count; ++other) {
        const IrInst *use;

        if (other == pred->id || region_has_block(region, other)) {
            continue;
        }

        for (use = f->blocks[other]->first; use; use = use->next) {
            for (inst = head; inst; inst = inst->next) {
                if (inst->result != IR_VAL_NONE && ir_inst_uses_value(use, inst->result)) {
                    return NULL;
                }
            }
        }
    }

    return head;
}

// Move the head and everything after it into a block of its own
static IrBlock *split_near_guard_head(IrFunc *f, IrBlock *pred, IrInst *head)
{
    IrBlock *tail = ir_func_add_block(f, "near_guard_head");

    tail->loop_depth = pred->loop_depth;

    while (head) {
        IrInst *next = head->next;

        ir_block_remove(pred, head);
        ir_block_append(tail, head);

        if (head->result != IR_VAL_NONE) {
            f->values[head->result].def_block = tail->id;
        }

        head = next;
    }

    ir_build_br(f, pred, tail->id, NULL, 0);
    return tail;
}

// Point the head's base reads at the biased base in the fast copy or the rebuilt one on the wrap path
static void rebase_near_guard_head(IrFunc *f, IrBlock *block, IrValId base, IrValId replacement,
                                   int32_t shift, uint32_t flags)
{
    IrInst *inst;

    for (inst = block->first; inst; inst = inst->next) {
        if (inst->op == IR_PTR_ADD && inst->ops[0] == base) {
            inst->ops[0] = replacement;
            inst->u.ptr_add.imm_offset += shift;
            inst->u.ptr_add.flags |= flags;
        } else if (inst->op == IR_LOAD && inst->ops[0] == base) {
            IrInst *address = ir_build_ptr_add(f, block, IR_PTR16, AS_NEAR, replacement,
                                               IR_VAL_NONE, shift, 1u, flags);

            ir_block_remove(block, address);
            ir_block_insert_before(block, inst, address);
            inst->ops[0] = address->result;
        }
    }
}

int ir_version_near_byte_guards(IrFunc *f)
{
    const uint32_t guard_count = 4u;
    uint32_t id;

    ir_func_rebuild_cfg(f);

    for (id = 0; id < f->block_count; ++id) {
        IrBlock *entry = f->blocks[id];
        IrBlock *next = entry;
        NearByteGuard guards[4];
        IrBlockId members[8];
        LoopInfo region = {0};
        IrValId base = IR_VAL_NONE;
        int32_t min = 64, max = -64;
        uint32_t i;

        if (!entry->loop_depth || entry->cold || entry->param_count || entry->pred_count != 1u) {
            continue;
        }

        for (i = 0; i < guard_count; ++i) {
            IrBlock *join = match_near_byte_guard(f, next, &guards[i], i == 0);
            IrInst *address;
            int32_t offset;
            uint32_t earlier;

            if (!join || (i && next->pred_count != 2u)) {
                break;
            }

            for (earlier = 0; earlier < i * 2u; ++earlier) {
                if (members[earlier] == next->id || members[earlier] == guards[i].store->id ||
                    members[earlier] == join->id) {
                    break;
                }
            }

            if (earlier != i * 2u) {
                break;
            }

            address = guards[i].read_address;
            offset = address->u.ptr_add.imm_offset;

            if (i && base != address->ops[0]) {
                break;
            }

            base = address->ops[0];

            if (offset < min) {
                min = offset;
            }

            if (offset > max) {
                max = offset;
            }

            members[i * 2u] = next->id;
            members[i * 2u + 1u] = guards[i].store->id;
            next = join;
        }

        if (i != guard_count || min >= 0 || max <= 0) {
            continue;
        }

        region.blocks = members;
        region.block_count = guard_count * 2u;
        region.header = IR_BLOCK_NONE;
        region.latch = IR_BLOCK_NONE;

        IrInst *first_read = guards[0].read_address;
        IrInst *prefix = entry->first == first_read ? NULL : entry->first;

        if (!guard_region_values_local(f, &region, NULL, 64u, 0)) {
            continue;
        }

        IrInst *base_addr = f->values[base].def_inst;

        if (base_addr && base_addr->op == IR_PTR_ADD && base_addr->addr_space == AS_NEAR) {
            // The byte read preceding the guard can use the same index register as the field accesses
            base_addr->u.ptr_add.flags |= IR_MEM_PREFER_Y;

            if (base_addr->op_count == 2u) {
                IrInst *index = f->values[base_addr->ops[1]].def_inst;

                if (index && index->op == IR_LOAD && index->u.mem.access_bytes == 2u) {
                    IrInst *read_addr = f->values[index->ops[0]].def_inst;

                    if (read_addr && read_addr->op == IR_PTR_ADD && read_addr->addr_space == AS_NEAR) {
                        read_addr->u.ptr_add.flags |= IR_MEM_PREFER_Y;
                    }
                }
            }
        }

        IrBlock *pred = f->blocks[entry->preds[0]];
        IrInst *head = near_guard_head(f, pred, entry, &region, base, min, max);
        IrBlockId start = entry->id;
        IrBlockId head_members[9];
        LoopInfo copied = region;
        ScanIteration mapping;

        // Test the bias before the cell read too, so the fast copy reads it at a fixed offset
        if (head) {
            IrBlock *tail = split_near_guard_head(f, pred, head);

            head_members[0] = tail->id;
            memcpy(head_members + 1, members, sizeof members);
            copied.blocks = head_members;
            copied.block_count = guard_count * 2u + 1u;
            start = tail->id;
        }

        IrBlock *dispatch = ir_func_add_block(f, "near_guard_dispatch");
        IrBlock *cold = ir_func_add_block(f, "near_guard_wrap");
        IrBlockId fast = copy_scan_iteration(f, &copied, IR_VAL_NONE, IR_VAL_NONE,
                                             start, next->id, NULL, &mapping);
        IrInst *biased;

        // With the head moved, only the bias reads the base, so add the bias into its own sum
        if (head && base_addr && base_addr->op == IR_PTR_ADD && base_addr->type == IR_PTR16 &&
            base_addr->addr_space == AS_NEAR && base_addr->op_count == 2u) {
            biased = ir_build_ptr_add(f, dispatch, IR_PTR16, AS_NEAR, base_addr->ops[0],
                                      base_addr->ops[1], base_addr->u.ptr_add.imm_offset + min,
                                      base_addr->u.ptr_add.scale, 0);
        } else {
            biased = ir_build_ptr_add(f, dispatch, IR_PTR16, AS_NEAR, base, IR_VAL_NONE, min, 1u, 0);
        }

        IrInst *unbiased = ir_build_ptr_add(f, cold, IR_PTR16, AS_NEAR,
                                           biased->result, IR_VAL_NONE, -min, 1u, 0);
        IrInst *offset = ir_build_cast(f, dispatch, IR_PTR_TO_INT, IR_U16, AS_NONE, biased->result);
        IrInst *limit = ir_build_const(f, dispatch, IR_U16, UINT16_MAX - (max - min));
        IrInst *check = ir_build_cmp(f, dispatch, IR_CMP_ULE, offset->result, limit->result);

        dispatch->loop_depth = entry->loop_depth;
        cold->loop_depth = entry->loop_depth;
        cold->cold = 1;
        ir_build_cond_br(f, dispatch, check->result, fast, NULL, 0, cold->id, NULL, 0);
        ir_build_br(f, cold, start, NULL, 0);
        redirect_edge(pred, start, dispatch->id);

        if (head) {
            IrBlock *original = f->blocks[start];

            original->cold = 1;
            rebase_near_guard_head(f, mapping.block[0], base, biased->result, -min,
                                   IR_MEM_NOWRAP | IR_MEM_PREFER_Y);
            rebase_near_guard_head(f, original, base, unbiased->result, 0, IR_MEM_PREFER_Y);
            fast = mapping.block[1]->id;
        }

        for (i = 0; i < guard_count; ++i) {
            IrBlock *test = f->blocks[fast];
            IrInst *read_address = !i && prefix ? test->first->next : test->first;
            IrInst *branch = test->last;

            // Only the wrapping path needs the original cursor again
            guards[i].test->cold = 1;
            guards[i].store->cold = 1;
            guards[i].read_address->ops[0] = unbiased->result;
            guards[i].write_address->ops[0] = unbiased->result;
            guards[i].read_address->u.ptr_add.flags |= IR_MEM_PREFER_Y;
            guards[i].write_address->u.ptr_add.flags |= IR_MEM_PREFER_Y;
            read_address->ops[0] = biased->result;
            read_address->u.ptr_add.imm_offset -= min;
            read_address->u.ptr_add.flags |= IR_MEM_NOWRAP | IR_MEM_PREFER_Y;

            if (guards[i].write_address != guards[i].read_address) {
                IrInst *write_address = f->blocks[branch->u.cond_br.false_target]->first;

                write_address->ops[0] = biased->result;
                write_address->u.ptr_add.imm_offset -= min;
                write_address->u.ptr_add.flags |= IR_MEM_NOWRAP | IR_MEM_PREFER_Y;
            }

            fast = branch->u.cond_br.true_target;
        }

        ir_func_rebuild_cfg(f);
        ir_func_compute_doms(f);
        ir_func_recompute_uses(f);
        return 1;
    }

    return 0;
}

static int region_has_block(const LoopInfo *region, IrBlockId block)
{
    for (uint32_t i = 0; i < region->block_count; ++i) {
        if (region->blocks[i] == block)
            return 1;
    }

    return 0;
}

// Collect one iteration's same-depth region, leaving the latch and nested loops shared
enum { NEAR_INDEX_REGION_BLOCKS = 16, NEAR_INDEX_REGION_VALUES = 128 };

static int collect_index_region(const IrFunc *f, const IrBlock *entry, LoopInfo *region)
{
    region->blocks[0] = entry->id;
    region->block_count = 1;

    for (uint32_t i = 0; i < region->block_count; ++i) {
        const IrBlock *block = f->blocks[region->blocks[i]];

        for (uint32_t j = 0; j < block->succ_count; ++j) {
            const IrBlock *next = f->blocks[block->succs[j]];
            int latch = 0;

            for (uint32_t k = 0; k < next->succ_count; ++k) {
                latch |= next->succs[k] == entry->id;
            }

            if (latch || next->loop_depth != entry->loop_depth ||
                region_has_block(region, next->id) || !ir_block_dominates(f, entry->id, next->id)) {
                continue;
            }

            if (region->block_count == NEAR_INDEX_REGION_BLOCKS)
                return 0;

            region->blocks[region->block_count++] = next->id;
        }
    }

    for (uint32_t i = 1; i < region->block_count; ++i) {
        const IrBlock *block = f->blocks[region->blocks[i]];

        for (uint32_t j = 0; j < block->pred_count; ++j) {
            if (!region_has_block(region, block->preds[j]))
                return 0;
        }
    }

    return 1;
}

// Find the index shared by an address and the constant difference from it
static const IrInst *near_region_index_symbol(const IrFunc *f, const IrInst *address, IrValId root,
                                               int32_t *displacement)
{
    const IrInst *symbol;
    int32_t offset = 0;

    if (!address || address->op != IR_PTR_ADD || address->type != IR_PTR16 ||
        address->addr_space != AS_NEAR || address->op_count != 2u ||
        address->u.ptr_add.scale != 1u || address->u.ptr_add.imm_offset < -255 ||
        address->u.ptr_add.imm_offset > 255) {
        return NULL;
    }

    symbol = f->values[address->ops[0]].def_inst;

    if (!symbol || symbol->op != IR_SYM_ADDR || symbol->addr_space != AS_NEAR ||
        symbol->u.sym.offset < 0 || !symbol->u.sym.sym) {
        return NULL;
    }

    if (address->ops[1] != root) {
        const IrInst *index = f->values[address->ops[1]].def_inst;

        if (!index || (index->op != IR_ADD && index->op != IR_SUB) || index->type != IR_U16 ||
            index->ops[0] != root || !is_const_i16(f, index->ops[1], &offset) ||
            offset < -255 || offset > 255) {
            return NULL;
        }

        if (index->op == IR_SUB) {
            offset = -offset;
        }
    }

    *displacement = address->u.ptr_add.imm_offset + offset;
    return symbol;
}

typedef struct {
    IrValId address;
    int32_t displacement;
} NearRegionAccess;

static unsigned bounded_index_region(const IrFunc *f, const Parser *p, const LoopInfo *region,
                                     const IrInst *index, NearRegionAccess *accesses,
                                     int32_t *lower, int32_t *upper)
{
    unsigned count = 0;
    unsigned loads = 0;

    *lower = 0;
    *upper = UINT16_MAX;

    for (uint32_t i = 0; i < region->block_count; ++i) {
        const IrBlock *block = f->blocks[region->blocks[i]];

        for (const IrInst *mem = i == 0 ? index->next : block->first; mem; mem = mem->next) {
            const IrInst *address;
            const IrInst *base;
            uint32_t size;
            int32_t displacement, offset, last;

            if (mem->op != IR_LOAD && mem->op != IR_STORE) {
                continue;
            }

            address = f->values[mem->ops[0]].def_inst;
            base = near_region_index_symbol(f, address, index->result, &displacement);

            if (!base || !region_has_block(region, address->block_id)) {
                continue;
            }

            size = ast_type_width(p, base->u.sym.sym->type);

            if (!size || size > UINT16_MAX || base->u.sym.offset >= (int32_t)size ||
                count == NEAR_INDEX_REGION_VALUES || (mem->u.mem.flags & IR_MEM_MMIO)) {
                return 0;
            }

            offset = base->u.sym.offset + displacement;
            last = (int32_t)size - offset - mem->u.mem.access_bytes;

            if (offset < -*lower) {
                *lower = -offset;
            }

            if (last < *upper) {
                *upper = last;
            }

            accesses[count].address = address->result;
            accesses[count].displacement = displacement;
            ++count;
            loads += mem->op == IR_LOAD && !(mem->u.mem.flags & IR_MEM_VOLATILE);
        }
    }

    // Larger copies need enough indexed reads to pay for the guard and extra code
    return *lower < *upper && loads >= (region->block_count > 8u ? 8u : 5u) ? count : 0;
}

// After sharing the address index, compute a stored offset only on the edge that uses it
static void sink_near_index_store_values(IrFunc *f, const ScanIteration *copy, uint32_t blocks, IrValId root)
{
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < blocks; ++i) {
        IrBlock *from = copy->block[i];

        for (IrInst *inst = from->first, *next; inst; inst = next) {
            int32_t delta;

            next = inst->next;

            if ((inst->op != IR_ADD && inst->op != IR_SUB) || inst->type != IR_U16 ||
                inst->ops[0] != root || f->values[inst->result].use_count != 1u ||
                !is_const_i16(f, inst->ops[1], &delta)) {
                continue;
            }

            for (uint32_t j = 0; j < blocks; ++j) {
                IrBlock *to = copy->block[j];

                if (from == to) {
                    continue;
                }

                for (IrInst *store = to->first; store; store = store->next) {
                    if (store->op == IR_STORE && store->ops[1] == inst->result) {
                        ir_block_remove(from, inst);
                        ir_block_insert_before(to, store, inst);
                        f->values[inst->result].def_block = to->id;
                        break;
                    }
                }
            }
        }
    }
}

// A second large body also makes the original loop's short branches harder to reach
static int near_version_fits(const IrFunc *f, const LoopInfo *region)
{
    unsigned cost = 0;

    for (uint32_t i = 0; i < region->block_count; ++i) {
        for (const IrInst *inst = f->blocks[region->blocks[i]]->first; inst; inst = inst->next) {
            if (inst->op != IR_CONST && inst->op != IR_SYM_ADDR) {
                cost += inst->op == IR_LOAD || inst->op == IR_STORE ? 2u : 1u;
            }

            if (cost > 96u) {
                return 0;
            }
        }
    }

    return 1;
}

static int version_near_index_region(IrFunc *f, const Parser *p, IrBlock *entry, IrInst *index,
                                     LoopInfo *region)
{
    NearRegionAccess accesses[NEAR_INDEX_REGION_VALUES];
    int32_t lower, upper;
    const unsigned count = bounded_index_region(f, p, region, index, accesses, &lower, &upper);
    IrBlock *wrap;
    ScanIteration copy;
    IrBlockId fast;
    IrValId cursor, limit, check;

    if (!count || !near_version_fits(f, region) ||
        !guard_region_values_local(f, region, index->next, NEAR_INDEX_REGION_VALUES, 0)) {
        return 0;
    }

    wrap = ir_func_add_block(f, "index_wrap");
    wrap->loop_depth = entry->loop_depth;

    while (index->next) {
        IrInst *inst = index->next;

        ir_block_remove(entry, inst);
        ir_block_append(wrap, inst);

        if (inst->result != IR_VAL_NONE) {
            f->values[inst->result].def_block = wrap->id;
        }
    }

    region->blocks[0] = wrap->id;
    fast = copy_scan_iteration(f, region, IR_VAL_NONE, IR_VAL_NONE, wrap->id, IR_BLOCK_NONE, NULL, &copy);
    cursor = index->result;

    if (lower) {
        IrValId origin = ir_build_const(f, entry, IR_U16, (uint16_t)lower)->result;

        cursor = ir_build_binary(f, entry, IR_SUB, IR_U16, cursor, origin)->result;
    }

    // Unsigned subtraction puts indices below the window beyond its upper end
    limit = ir_build_const(f, entry, IR_U16, (uint16_t)(upper - lower))->result;
    check = ir_build_cmp(f, entry, IR_CMP_ULE, cursor, limit)->result;
    ir_build_cond_br(f, entry, check, fast, NULL, 0, wrap->id, NULL, 0);

    for (unsigned j = 0; j < count; ++j) {
        IrValId id = remap_val(accesses[j].address, copy.originals, copy.values, copy.count);
        IrInst *address = f->values[id].def_inst;

        address->ops[1] = cursor;
        address->u.ptr_add.imm_offset = accesses[j].displacement + lower;
        address->u.ptr_add.flags |= IR_MEM_IN_OBJECT;
    }

    for (uint32_t j = 0; j < region->block_count; ++j) {
        f->blocks[region->blocks[j]]->cold = 1;
    }

    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);
    ir_dce(f);
    sink_near_index_store_values(f, &copy, region->block_count, index->result);
    return 1;
}

int ir_version_near_index_regions(IrFunc *f, const Parser *p)
{
    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *entry = f->blocks[i];
        IrBlockId members[NEAR_INDEX_REGION_BLOCKS];
        LoopInfo region = {0};

        if (!entry->loop_depth || entry->cold || !entry->first) {
            continue;
        }

        region.blocks = members;
        region.header = IR_BLOCK_NONE;
        region.latch = IR_BLOCK_NONE;

        if (!collect_index_region(f, entry, &region)) {
            continue;
        }

        for (IrInst *index = entry->first; index && index != entry->last; index = index->next) {
            if (index->op == IR_LOAD && index->type == IR_U16 &&
                !(index->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                version_near_index_region(f, p, entry, index, &region)) {
                return 1;
            }
        }
    }

    return 0;
}


static int is_lane_step(const IrFunc *f, IrValId value, IrValId param, int32_t stride)
{
    const IrInst *def = f->values[value].def_inst;

    return def && def->op == IR_PTR_ADD && def->op_count == 1u && def->ops[0] == param &&
           def->u.ptr_add.imm_offset == stride;
}

// The value is the lane advanced by one stride, directly or through a join whose every
// incoming edge advanced it (like *o++ on both sides of an if)
static int steps_lane(const IrFunc *f, IrValId value, IrValId param, int32_t stride)
{
    const IrValue *v = &f->values[value];
    IrBlock *join;

    if (is_lane_step(f, value, param, stride)) {
        return 1;
    }

    if (!v->is_param || v->def_block == IR_BLOCK_NONE) {
        return 0;
    }

    join = f->blocks[v->def_block];

    if (!join->pred_count) {
        return 0;
    }

    for (uint32_t i = 0; i < join->pred_count; ++i) {
        const IrValList *args = get_edge_args(f->blocks[join->preds[i]], join->id);

        if (!args || args->count <= v->def_param_index ||
            !is_lane_step(f, args->items[v->def_param_index], param, stride)) {
            return 0;
        }
    }

    return 1;
}

// Match a pointer that either advances by the head stride or holds on each back edge.
// It starts at a named near or low-RAM object, which 16-bit indexed addressing reaches
static int parallel_near_lane(const IrFunc *f, const IrBlock *head, const IrBlock *pre,
                              uint32_t lane, uint32_t first, int32_t stride)
{
    IrValId param = head->params[lane];

    if (f->values[param].type != IR_PTR16 || f->values[param].addr_space != AS_NEAR)
        return 0;

    for (uint32_t i = 0; i < head->pred_count; ++i) {
        IrBlock *pred = f->blocks[head->preds[i]];
        const IrValList *args = get_edge_args(pred, head->id);
        IrValId value = args->items[lane];
        const IrInst *def = f->values[value].def_inst;

        if (pred == pre) {
            if (!def || def->op != IR_SYM_ADDR || def->u.sym.offset < 0 ||
                !def->u.sym.sym || (def->addr_space != AS_NEAR && def->addr_space != AS_LORAM))
                return 0;
        } else if (args->items[first] == head->params[first]) {
            if (value != param)
                return 0;
        } else if (!steps_lane(f, value, param, stride)) {
            return 0;
        }
    }

    return 1;
}

// The copied loop may return live header values through its one normal exit
static int parallel_loop_live_outs(const IrFunc *f, const LoopInfo *loop, const IrBlock *head,
                                   uint8_t *live)
{
    uint8_t defined[512] = {0};
    IrValId ids[512];
    unsigned count = 0;

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        const IrBlock *b = f->blocks[loop->blocks[i]];

        for (uint32_t k = 0; k < b->param_count; ++k) {
            if (count == 511u)
                return 0;

            defined[count] = b == head ? (uint8_t)(k + 1u) : 0;
            ids[count++] = b->params[k];
        }

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_SWITCH || inst->op == IR_INLINE_ASM || inst->op == IR_RET)
                return 0;

            if (inst->result != IR_VAL_NONE) {
                if (count == 511u)
                    return 0;

                ids[count++] = inst->result;
            }
        }
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        if (loop->in_loop[i])
            continue;

        for (const IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            for (unsigned k = 0; k < count; ++k) {
                if (ir_inst_uses_value(inst, ids[k])) {
                    if (!defined[k])
                        return 0;

                    live[defined[k] - 1u] = 1;
                }
            }
        }
    }

    return 1;
}

// Follow advances and hold edges back to the loop's incoming index
static int ring_advances(const IrFunc *f, const LoopInfo *loop, IrValId start,
                         IrValId value, int32_t mask, unsigned depth)
{
    const IrValue *v = &f->values[value];
    const IrInst *step = v->def_inst;
    int32_t constant;

    if (value == start)
        return 0;

    if (!depth || v->type != IR_U16 || v->def_block >= f->block_count ||
        !loop->in_loop[v->def_block])
        return -1;

    if (v->is_param) {
        IrBlock *join = f->blocks[v->def_block];
        unsigned slot = 0;
        int maximum = 0;

        while (slot < join->param_count && join->params[slot] != value) {
            ++slot;
        }

        if (slot == join->param_count || join->id == loop->header || !join->pred_count)
            return -1;

        for (unsigned i = 0; i < join->pred_count; ++i) {
            const IrValList *edge = get_edge_args(f->blocks[join->preds[i]], join->id);
            int advances;

            if (!edge || slot >= edge->count)
                return -1;

            advances = ring_advances(f, loop, start, edge->items[slot], mask, depth - 1);

            if (advances < 0)
                return -1;

            if (advances > maximum)
                maximum = advances;
        }

        return maximum;
    }

    if (!step || step->op != IR_AND ||
        !is_const_i16(f, step->ops[1], &constant) || constant != mask)
        return -1;

    step = f->values[step->ops[0]].def_inst;

    if (!step || step->op != IR_ADD ||
        !is_const_i16(f, step->ops[1], &constant) || constant != 1)
        return -1;

    int advances = ring_advances(f, loop, start, step->ops[0], mask, depth - 1);
    return advances < 0 ? -1 : advances + 1;
}

static const IrInst *ring_word_address(const IrFunc *f, const IrInst *access)
{
    const IrInst *address = f->values[access->ops[0]].def_inst;

    if (access->u.mem.access_bytes != 2u || access->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO) ||
        !address || address->op != IR_PTR_ADD || address->addr_space != AS_NEAR ||
        address->op_count != 2u || address->u.ptr_add.scale != 2u || address->u.ptr_add.imm_offset)
        return NULL;

    return address;
}

static IrValId ring_raw_cursor(IrFunc *f, IrBlock *block, IrInst *before,
                               IrValId cursor, IrValId base, IrValId one)
{
    IrValId address = insert_count_op(f, block, before, IR_PTR_TO_INT, IR_U16, cursor, IR_VAL_NONE);
    IrValId origin = insert_count_op(f, block, before, IR_PTR_TO_INT, IR_U16, base, IR_VAL_NONE);
    IrValId offset = insert_count_op(f, block, before, IR_SUB, IR_U16, address, origin);
    return insert_count_op(f, block, before, IR_LSHR, IR_U16, offset, one);
}

static void set_ring_cursor_types(IrFunc *f, IrValId id)
{
    f->values[id].type = IR_PTR16;
    f->values[id].addr_space = AS_NEAR;
    memset(&f->values[id].known, 0, sizeof f->values[id].known);
}

static int copy_bounded_word_ring(IrFunc *f, IrBlock *entry, IrBlock *head, IrValId base,
                                  unsigned read, unsigned write, unsigned mask, unsigned budget)
{
    uint32_t old_blocks = f->block_count;
    IrBlockId members[48];
    LoopInfo region = {0};
    IrValList initial = entry->last->u.br.args;
    uint8_t *in_region;
    uint8_t live[16] = {0};
    int valid = 1;
    ScanIteration copy;
    IrValId aliased[48] = {0};
    IrValId aliases[48];
    unsigned alias_count = 0;
    unsigned maximum = 0;
    uint32_t old_values = f->value_count;
    uint8_t *cursors;

    if (!ir_block_dominates(f, f->values[base].def_block, entry->id))
        return 0;

    in_region = calloc(old_blocks, sizeof *in_region);
    cursors = calloc(old_values, sizeof *cursors);

    if (!in_region || !cursors) {
        free(in_region);
        free(cursors);
        return 0;
    }

    region.blocks = members;
    region.in_loop = in_region;
    region.header = IR_BLOCK_NONE;
    region.latch = IR_BLOCK_NONE;

    for (IrBlockId id = 0; id < old_blocks; ++id) {
        const IrInst *branch = f->blocks[id]->last;

        if (!ir_block_dominates(f, head->id, id))
            continue;

        // Share the return block when its inputs are already carried by edge arguments
        if (branch && branch->op == IR_RET)
            continue;

        if (region.block_count == sizeof members / sizeof members[0]) {
            valid = 0;
            break;
        }

        in_region[id] = 1;
        members[region.block_count++] = id;

        if (!branch || (branch->op != IR_BR && branch->op != IR_COND_BR) ||
            (branch->op == IR_COND_BR && branch->u.cond_br.true_target == branch->u.cond_br.false_target)) {
            valid = 0;
            break;
        }

        for (const IrInst *inst = f->blocks[id]->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL) {
                valid = 0;
                break;
            }
        }
    }

    if (valid && !parallel_loop_live_outs(f, &region, head, live))
        valid = 0;

    for (unsigned i = 0; i < head->param_count; ++i) {
        if (live[i])
            valid = 0;
    }

    if (!valid) {
        free(in_region);
        free(cursors);
        return 0;
    }

    region.header = head->id;

    for (IrValId id = 1; id < old_values; ++id) {
        int advances = ring_advances(f, &region, head->params[write], id, mask, 12);

        if (advances >= 0) {
            cursors[id] = 1;
            if ((unsigned)advances > maximum)
                maximum = (unsigned)advances;
        }
    }

    // The read index becomes a second cursor when it cannot wrap within the budget either, so
    // each pop reads through the cursor and the empty test compares two cursors
    unsigned read_maximum = 0;
    int read_cursor = 1;

    for (IrValId id = 1; id < old_values && read_cursor; ++id) {
        int advances = ring_advances(f, &region, head->params[read], id, mask, 12);

        if (advances < 0)
            continue;

        if (cursors[id]) {
            read_cursor = 0;
        } else if ((unsigned)advances > read_maximum) {
            read_maximum = (unsigned)advances;
        }
    }

    if (!read_maximum || read_maximum * budget > mask)
        read_cursor = 0;

    for (IrValId id = 1; id < old_values && read_cursor; ++id) {
        if (ring_advances(f, &region, head->params[read], id, mask, 12) >= 0)
            cursors[id] = 2;
    }

    region.header = IR_BLOCK_NONE;
    free(in_region);

    if (!maximum || maximum * budget > mask) {
        free(cursors);
        return 0;
    }

    unsigned limit = mask - maximum * budget;
    unsigned read_limit = read_cursor ? mask - read_maximum * budget : mask;
    IrBlockId fast = copy_scan_iteration(f, &region, IR_VAL_NONE, IR_VAL_NONE,
                                         head->id, IR_BLOCK_NONE, NULL, &copy);
    IrBlock *guard = ir_func_add_block(f, "word_ring_guard");
    IrBlock *tail_guard = ir_func_add_block(f, "word_ring_tail_guard");
    IrBlock *setup = ir_func_add_block(f, "word_ring_setup");
    IrInst *read_max = ir_build_const(f, guard, IR_U16, read_limit);
    IrInst *write_max = ir_build_const(f, tail_guard, IR_U16, limit);
    IrInst *read_fits = ir_build_cmp(f, guard, IR_CMP_ULE, initial.items[read], read_max->result);
    IrInst *write_fits = ir_build_cmp(f, tail_guard, IR_CMP_ULE, initial.items[write], write_max->result);
    IrValId one = ir_build_const(f, guard, IR_U16, 1)->result;
    IrValId start = ir_build_ptr_add(f, setup, IR_PTR16, AS_NEAR, base, initial.items[write],
                                    0, 2, IR_MEM_NOWRAP)->result;
    IrValId fast_args[16];

    memcpy(fast_args, initial.items, initial.count * sizeof *fast_args);
    fast_args[write] = start;

    if (read_cursor) {
        fast_args[read] = ir_build_ptr_add(f, setup, IR_PTR16, AS_NEAR, base, initial.items[read],
                                           0, 2, IR_MEM_NOWRAP)->result;
    }

    for (uint32_t i = 1; i < copy.count; ++i) {
        if (cursors[copy.originals[i]])
            set_ring_cursor_types(f, copy.values[i]);
    }

    for (unsigned i = 0; i < region.block_count; ++i) {
        IrBlock *old = f->blocks[members[i]];
        IrBlock *block = copy.block[i];
        const IrInst *original = old->first;
        IrInst *inst = block->first;

        for (; original; original = original->next, inst = inst->next) {
            IrBlockId edges[2];
            unsigned edge_count = 0;

            if (original->result != IR_VAL_NONE && cursors[original->result]) {
                IrValId previous = f->values[original->ops[0]].def_inst->ops[0];
                inst->op = IR_PTR_ADD;
                inst->type = IR_PTR16;
                inst->addr_space = AS_NEAR;
                inst->ops[0] = remap_val(previous, copy.originals, copy.values, copy.count);
                inst->op_count = 1u;
                memset(&inst->u, 0, sizeof inst->u);
                inst->u.ptr_add.imm_offset = 2;
                inst->u.ptr_add.scale = 1;
                continue;
            }

            if (original->op == IR_PTR_ADD && original->op_count == 2u &&
                original->ops[0] == base && cursors[original->ops[1]] &&
                original->u.ptr_add.scale == 2u && !original->u.ptr_add.imm_offset) {
                inst->ops[0] = inst->ops[1];
                inst->op_count = 1u;
                inst->u.ptr_add.scale = 1;
                if (alias_count < sizeof aliased / sizeof aliased[0]) {
                    aliased[alias_count] = inst->result;
                    aliases[alias_count++] = inst->ops[0];
                }
                continue;
            }

            if (original->op == IR_CMP && (original->u.cmp.pred == IR_CMP_EQ ||
                original->u.cmp.pred == IR_CMP_NE)) {
                unsigned side = cursors[original->ops[0]] ? 0u : 1u;

                // Two cursors into the same ring meet exactly when their indices do
                if (cursors[original->ops[0]] && cursors[original->ops[1]]) {
                    for (unsigned j = 0; j < 2u; ++j) {
                        inst->ops[j] = insert_count_op(f, block, inst, IR_PTR_TO_INT, IR_U16,
                                                       inst->ops[j], IR_VAL_NONE);
                    }

                    continue;
                }

                if (cursors[original->ops[side]] && original->ops[1u - side] == head->params[read]) {
                    IrInst *address = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, AS_NEAR);
                    address->ops[0] = base;
                    address->ops[1] = inst->ops[1u - side];
                    address->op_count = 2u;
                    address->u.ptr_add.scale = 2;
                    ir_block_insert_before(block, inst, address);
                    f->values[address->result].def_block = block->id;
                    inst->ops[side] = insert_count_op(f, block, inst, IR_PTR_TO_INT, IR_U16,
                                                      inst->ops[side], IR_VAL_NONE);
                    inst->ops[1u - side] = insert_count_op(f, block, inst, IR_PTR_TO_INT, IR_U16,
                                                           address->result, IR_VAL_NONE);
                    continue;
                }
            }

            for (unsigned j = 0; j < original->op_count; ++j) {
                if (cursors[original->ops[j]])
                    inst->ops[j] = ring_raw_cursor(f, block, inst, inst->ops[j], base, one);
            }

            if (original->op == IR_BR) {
                edges[edge_count++] = original->u.br.target;
            } else if (original->op == IR_COND_BR) {
                edges[edge_count++] = original->u.cond_br.true_target;
                edges[edge_count++] = original->u.cond_br.false_target;
            }

            for (unsigned j = 0; j < edge_count; ++j) {
                IrBlock *target = f->blocks[edges[j]];
                const IrValList *args = get_edge_args(old, target->id);
                IrValList *cloned = get_edge_args(block, scan_target(&region, &copy, target->id));

                for (unsigned k = 0; k < args->count; ++k) {
                    if (cursors[args->items[k]] && !cursors[target->params[k]])
                        cloned->items[k] = ring_raw_cursor(f, block, inst, cloned->items[k], base, one);
                }
            }
        }
    }

    free(cursors);

    for (unsigned j = 0; j < alias_count; ++j) {
        for (unsigned i = 0; i < region.block_count; ++i) {
            ir_block_replace_uses(copy.block[i], aliased[j], aliases[j]);
        }
    }

    guard->loop_depth = entry->loop_depth;
    tail_guard->loop_depth = entry->loop_depth;
    entry->last->u.br.target = guard->id;
    entry->last->u.br.args = (IrValList){0};
    ir_build_cond_br(f, guard, read_fits->result, tail_guard->id, NULL, 0,
                     head->id, initial.items, initial.count);
    ir_build_cond_br(f, tail_guard, write_fits->result, setup->id, NULL, 0,
                     head->id, initial.items, initial.count);
    ir_build_br(f, setup, fast, fast_args, initial.count);

    for (unsigned i = 0; i < region.block_count; ++i) {
        f->blocks[members[i]]->cold = 1;
    }

    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);
    ir_dce(f);
    return 1;
}

int ir_version_bounded_word_rings(IrFunc *f)
{
    LoopInfo *loops = NULL;
    uint32_t count = 0;
    int changed = 0;

    collect_natural_loops(f, &loops, &count);

    for (uint32_t i = 0; i < count && !changed; ++i) {
        const LoopInfo *loop = &loops[i];
        IrBlock *head = f->blocks[loop->header];
        IrBlock *latch = f->blocks[loop->latch];
        const IrInst *test;
        const IrValList *back;
        const IrValList *enter = NULL;
        IrBlock *entry = NULL;
        IrValId counter;
        int32_t budget, decrement;

        if (head->pred_count != 2u || head->param_count > 16u ||
            loop->latch_count != 1u || loop->block_count > 24u ||
            !latch->last || latch->last->op != IR_COND_BR)
            continue;

        if (latch->last->u.cond_br.true_target != head->id)
            continue;

        back = get_edge_args(latch, head->id);
        test = f->values[latch->last->ops[0]].def_inst;

        if (!back || back->count != head->param_count || !test || test->op != IR_BOOL)
            continue;

        test = f->values[test->ops[0]].def_inst;

        if (!test || test->op != IR_SUB ||
            !is_const_i16(f, test->ops[1], &decrement) || decrement != 1)
            continue;

        counter = test->ops[0];

        for (unsigned j = 0; j < head->pred_count; ++j) {
            IrBlock *pred = f->blocks[head->preds[j]];

            if (!loop->in_loop[pred->id] && pred->last && pred->last->op == IR_BR) {
                enter = get_edge_args(pred, head->id);
                entry = pred;
            }
        }

        if (!enter || enter->count != head->param_count)
            continue;

        unsigned slot = 0;

        while (slot < head->param_count && head->params[slot] != counter) {
            ++slot;
        }

        if (slot == head->param_count || back->items[slot] != test->result ||
            !is_const_i16(f, enter->items[slot], &budget) || budget < 2 || budget > 16)
            continue;

        for (unsigned j = 0; j < head->param_count && !changed; ++j) {
            const IrInst *mask = f->values[back->items[j]].def_inst;
            int32_t bound;

            // A masked index that advances once on every iteration gives the ring size
            if (!mask || mask->op != IR_AND || !is_const_i16(f, mask->ops[1], &bound) ||
                bound < 3 || bound > 32767 || (bound & (bound + 1)) ||
                ring_advances(f, loop, head->params[j], back->items[j], bound, 12) != 1)
                continue;

            for (unsigned k = 0; k < head->param_count && !changed; ++k) {
                if (k != j) {
                    int advances = ring_advances(f, loop, head->params[k], back->items[k], bound, 12);

                    IrValId root = IR_VAL_NONE;
                    unsigned stores = 0;

                    if (advances <= 0 || advances * budget > bound)
                        continue;

                    for (unsigned b = 0; b < loop->block_count; ++b) {
                        const IrBlock *member = f->blocks[loop->blocks[b]];

                        for (const IrInst *inst = member->first; inst; inst = inst->next) {
                            if (inst->op != IR_LOAD)
                                continue;

                            const IrInst *address = ring_word_address(f, inst);
                            const IrInst *base = address ? f->values[address->ops[0]].def_inst : NULL;

                            if (base && base->op == IR_SYM_ADDR && base->u.sym.sym && !base->u.sym.offset &&
                                address->ops[1] == head->params[j] &&
                                ast_type_width(f->parser, base->u.sym.sym->type) >= 2u * (bound + 1u)) {
                                root = base->result;
                            }
                        }
                    }

                    if (root == IR_VAL_NONE)
                        continue;

                    for (unsigned b = 0; b < loop->block_count; ++b) {
                        const IrBlock *member = f->blocks[loop->blocks[b]];

                        for (const IrInst *inst = member->first; inst; inst = inst->next) {
                            if (inst->op != IR_STORE)
                                continue;

                            const IrInst *address = ring_word_address(f, inst);

                            if (address && address->ops[0] == root &&
                                ring_advances(f, loop, head->params[k], address->ops[1], bound, 12) >= 0)
                                ++stores;
                        }
                    }

                    if (stores && stores <= (unsigned)advances) {
                        changed = copy_bounded_word_ring(f, entry, head, root, j, k, bound, budget);
                    }
                }
            }
        }
    }

    free_loop_infos(loops, count);
    return changed;
}

static int is_parallel_lane(const uint32_t *lanes, uint32_t count, uint32_t param)
{
    for (uint32_t i = 0; i < count; ++i) {
        if (lanes[i] == param) {
            return 1;
        }
    }

    return 0;
}

// The fast loop's param index whose pointer the exit test compares with the first lane
static int end_pointer_param(const IrFunc *f, const IrBlock *fast, const IrInst *cmp,
                             IrValId root, IrValId off, uint32_t *out)
{
    for (int side = 0; side < 2; ++side) {
        const IrInst *cursor = f->values[cmp->ops[side]].def_inst;
        const IrInst *end = f->values[cmp->ops[1 - side]].def_inst;
        const IrInst *lane = cursor && cursor->op == IR_PTR_TO_INT ? f->values[cursor->ops[0]].def_inst : NULL;

        if (!lane || lane->op != IR_PTR_ADD || lane->op_count != 2u || lane->ops[0] != root ||
            lane->ops[1] != off || lane->u.ptr_add.imm_offset || !end || end->op != IR_PTR_TO_INT) {
            continue;
        }

        for (uint32_t i = 0; i + 1u < fast->param_count; ++i) {
            if (fast->params[i] == end->ops[0]) {
                *out = i;
                return 1;
            }
        }
    }

    return 0;
}

// Turn the fast loop's "lane != end" test into "offset < last offset + 1". That limit (the end's
// distance from the first lane's object, less one stride, plus one) is worked out only on the
// edges where the end changes, and each of those edges also checks it against the bound. Inside
// the loop the offset then can't pass the bound, so the per-pass bound guard goes away. A "below"
// test leaves the carry clear in the body, ready for its adds. The loop leaves when the offset
// reaches the end, and an offset that passes it without meeting it, or an empty loop whose limit
// wraps, continues in the plain loop like the old guard did
static void carry_end_offset(IrFunc *f, IrBlock *fast, IrBlock *guard, IrBlockId head,
                             const uint32_t *kept_from, uint32_t params, const uint32_t *lanes,
                             uint32_t lane_count, const IrValId *roots, uint32_t bound,
                             int32_t stride)
{
    enum { MAX_EDGES = 8 };
    IrInst *branch = fast->last;
    IrInst *cmp = f->values[branch->ops[0]].def_inst;
    IrValId off = fast->params[fast->param_count - 1u];
    IrBlock *edges[MAX_EDGES];
    uint32_t edge_count = 0;
    uint32_t end_index;
    IrValId last_off;
    IrBlockId body = guard->last->u.cond_br.true_target;
    IrValList exit_args = branch->u.cond_br.false_args;
    IrBlockId exit_id = branch->u.cond_br.false_target;

    if (!cmp || cmp->op != IR_CMP || cmp->u.cmp.pred != IR_CMP_NE || bound >= UINT16_MAX || stride < 1 ||
        !end_pointer_param(f, fast, cmp, roots[0], off, &end_index)) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        if (!b->last || b == fast) {
            continue;
        }

        if (b->last->op == IR_COND_BR &&
            (b->last->u.cond_br.true_target == fast->id || b->last->u.cond_br.false_target == fast->id)) {
            return;
        }

        if (b->last->op == IR_BR && b->last->u.br.target == fast->id) {
            if (edge_count == MAX_EDGES || b->last->u.br.args.count != fast->param_count) {
                return;
            }

            edges[edge_count++] = b;
        }
    }

    // Every edge in either checks the last offset against the bound or passes it on unchanged
    last_off = ir_block_add_param(f, fast, IR_U16, AS_NONE);
    f->values[last_off].known.valid = 1;
    f->values[last_off].known.umin = 0;
    f->values[last_off].known.umax = bound + 1u;
    f->values[last_off].known.zero_mask = UINT32_MAX ^ UINT16_MAX;

    for (uint32_t e = 0; e < edge_count; ++e) {
        IrBlock *from = edges[e];
        IrValList *args = &from->last->u.br.args;
        IrValId end = args->items[end_index];
        IrValId step = args->items[fast->param_count - 2u];
        IrBlock *check;
        IrBlock *cold;
        IrValId fallback[32];
        IrValId fast_args[32];
        uint32_t fast_count = args->count;

        // The end holds on this edge, so its checked distance holds too
        if (end == fast->params[end_index]) {
            ir_vallist_push(f, args, last_off);
            continue;
        }

        check = ir_func_add_block(f, "end_offset_check");
        cold = ir_func_add_block(f, "end_offset_wrap");
        check->loop_depth = from->loop_depth;
        cold->loop_depth = from->loop_depth;
        cold->cold = 1;
        memcpy(fast_args, args->items, fast_count * sizeof fast_args[0]);

        // The end's distance from one byte before the first lane's second element is the last
        // element's offset plus one
        const IrInst *root = f->values[roots[0]].def_inst;
        IrInst *second = ir_inst_create(f, IR_SYM_ADDR, root->type, root->addr_space);

        second->u = root->u;
        second->u.sym.offset += stride - 1;
        ir_block_append(check, second);
        f->values[second->result].def_block = check->id;
        IrInst *end_word = ir_build_cast(f, check, IR_PTR_TO_INT, IR_U16, AS_NONE, end);
        IrInst *second_word = ir_build_cast(f, check, IR_PTR_TO_INT, IR_U16, AS_NONE, second->result);
        IrInst *last = ir_build_binary(f, check, IR_SUB, IR_U16, end_word->result, second_word->result);
        IrInst *limit = ir_build_const(f, check, IR_U16, bound + 1u);
        IrInst *fits = ir_build_cmp(f, check, IR_CMP_ULE, last->result, limit->result);

        fast_args[fast_count++] = last->result;
        ir_build_cond_br(f, check, fits->result, fast->id, fast_args, fast_count, cold->id, NULL, 0);

        // A distance that doesn't fit continues in the plain loop from the same place
        for (uint32_t i = 0; i < params; ++i) {
            fallback[i] = IR_VAL_NONE;
        }

        for (uint32_t k = 0; k + 1u < fast->param_count - 1u; ++k) {
            fallback[kept_from[k]] = args->items[k];
        }

        for (uint32_t i = 0; i < lane_count; ++i) {
            IrInst *addr = ir_build_ptr_add(f, cold, IR_PTR16, AS_NEAR, roots[i], step, 0, 1, 0);

            fallback[lanes[i]] = addr->result;
        }

        ir_build_br(f, cold, head, fallback, params);
        from->last->u.br.target = check->id;
        args->count = 0;
    }

    // Hot test first: in range runs the body, then equal leaves, and anything past the end
    // continues in the plain loop. The leaving test runs once per call, so it is laid out
    // away from the body
    guard->cold = 1;

    IrInst *below = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);

    below->ops[0] = off;
    below->ops[1] = last_off;
    below->op_count = 2u;
    below->u.cmp.pred = IR_CMP_ULT;
    ir_block_insert_before(fast, branch, below);
    f->values[below->result].def_block = fast->id;
    branch->ops[0] = below->result;
    branch->u.cond_br.true_target = body;
    branch->u.cond_br.false_target = guard->id;
    branch->u.cond_br.false_args.count = 0;

    IrBlockId wrap = guard->last->u.cond_br.false_target;

    while (guard->first) {
        ir_block_remove(guard, guard->first);
    }

    IrInst *hop = ir_build_const(f, guard, IR_U16, (uint16_t)(stride - 1));
    IrInst *end_off = ir_build_binary(f, guard, IR_ADD, IR_U16, last_off, hop->result);
    IrInst *done = ir_build_cmp(f, guard, IR_CMP_EQ, off, end_off->result);

    ir_build_cond_br(f, guard, done->result, exit_id, exit_args.items, exit_args.count, wrap, NULL, 0);
}

static int version_parallel_near_loop(IrFunc *f, const Parser *p, LoopInfo *loop)
{
    enum { MAX_PARAMS = 16 };
    IrBlock *head = f->blocks[loop->header];
    IrBlock *pre;
    IrBlock *exit;
    IrInst *branch = head->last;
    IrInst *cmp;
    IrInst *cursor;
    IrValList initial;
    enum { MAX_LANES = 4 };
    IrValId roots[MAX_LANES];
    uint32_t lanes[MAX_LANES], first, count = 1;
    uint32_t bound = UINT16_MAX;
    int32_t stride = 0;
    uint8_t live[MAX_PARAMS] = {0};
    uint32_t old_blocks = f->block_count;
    uint32_t params = head->param_count;

    if (loop->preheader == IR_BLOCK_NONE || loop->block_count > 48u ||
        loop->block_count < 4u || params < 3u || params > MAX_PARAMS ||
        !branch || branch->op != IR_COND_BR ||
        !loop->in_loop[branch->u.cond_br.true_target] ||
        loop->in_loop[branch->u.cond_br.false_target] ||
        branch->u.cond_br.true_args.count || branch->u.cond_br.false_args.count)
        return 0;

    exit = f->blocks[branch->u.cond_br.false_target];
    pre = f->blocks[loop->preheader];
    cmp = f->values[branch->ops[0]].def_inst;
    cursor = cmp && cmp->op == IR_CMP && cmp->u.cmp.pred == IR_CMP_NE
        ? f->values[cmp->ops[0]].def_inst : NULL;

    if (!cursor || cursor->op != IR_PTR_TO_INT || exit->pred_count != 1u ||
        exit->param_count || !pre->last || pre->last->op != IR_BR)
        return 0;

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *member = f->blocks[loop->blocks[i]];

        for (uint32_t j = 0; j < member->succ_count; ++j) {
            if (!loop->in_loop[member->succs[j]] &&
                (member != head || member->succs[j] != exit->id))
                return 0;
        }
    }

    for (first = 0; first < params && head->params[first] != cursor->ops[0]; ++first) {
    }

    if (first == params)
        return 0;

    for (uint32_t i = 0; i < head->pred_count; ++i) {
        IrBlock *pred = f->blocks[head->preds[i]];
        const IrValList *args;
        const IrInst *step;

        if (!pred->last || pred->last->op != IR_BR || pred->last->u.br.target != head->id ||
            pred->last->u.br.args.count != params || (pred != pre && !loop->in_loop[pred->id]))
            return 0;

        args = &pred->last->u.br.args;

        if (pred == pre || args->items[first] == head->params[first])
            continue;

        step = f->values[args->items[first]].def_inst;

        if (!step || step->op != IR_PTR_ADD || step->op_count != 1 ||
            step->ops[0] != head->params[first] || step->u.ptr_add.imm_offset < 2 ||
            step->u.ptr_add.imm_offset > 8 || (stride && stride != step->u.ptr_add.imm_offset))
            return 0;

        stride = step->u.ptr_add.imm_offset;
    }

    if (!stride || !parallel_near_lane(f, head, pre, first, first, stride))
        return 0;

    lanes[0] = first;
    initial = pre->last->u.br.args;

    for (uint32_t i = 0; i < params && count < MAX_LANES; ++i) {
        if (i != first && parallel_near_lane(f, head, pre, i, first, stride)) {
            lanes[count++] = i;
        }
    }

    if (count < 3u || !near_version_fits(f, loop) || !parallel_loop_live_outs(f, loop, head, live))
        return 0;

    for (uint32_t i = 0; i < count; ++i) {
        const IrInst *base;
        uint32_t size;

        if (live[lanes[i]])
            return 0;

        roots[i] = initial.items[lanes[i]];
        base = f->values[roots[i]].def_inst;
        size = ast_type_width(p, base->u.sym.sym->type);

        // A lane that starts partway into its object has that much less room
        if (size < (uint32_t)base->u.sym.offset + (uint32_t)stride || size > UINT16_MAX)
            return 0;

        size -= (uint32_t)base->u.sym.offset;

        if (size - stride < bound)
            bound = size - stride;
    }

    LoopInfo region = *loop;
    ScanIteration copy;
    region.header = IR_BLOCK_NONE;
    region.latch = IR_BLOCK_NONE;
    IrBlockId fast_id = copy_scan_iteration(f, &region, IR_VAL_NONE, IR_VAL_NONE,
                                            head->id, IR_BLOCK_NONE, NULL, &copy);
    IrBlock *fast = f->blocks[fast_id];
    IrValId fast_params[MAX_PARAMS];
    memcpy(fast_params, fast->params, params * sizeof fast_params[0]);
    IrValId off = ir_block_add_param(f, fast, IR_U16, AS_NONE);
    f->values[off].known.valid = 1;
    f->values[off].known.umax = UINT16_MAX;
    f->values[off].known.zero_mask = UINT32_MAX ^ UINT16_MAX;
    IrBlock *guard = ir_func_add_block(f, "shared_offset_guard");
    IrBlock *wrap = ir_func_add_block(f, "shared_offset_wrap");
    IrValId fallback[MAX_PARAMS];
    IrValList live_cold = {0}, live_fast = {0};
    uint32_t body = fast->last->u.cond_br.true_target;
    IrValId hop = const_before_branch(f, pre, IR_U16, (uint16_t)stride);
    IrValId zero = const_before_branch(f, pre, IR_U16, 0);

    memcpy(fallback, fast_params, params * sizeof fallback[0]);

    for (uint32_t i = 0; i < count; ++i) {
        IrValId lane = fast_params[lanes[i]];
        IrInst *addr = ir_build_ptr_add(f, wrap, IR_PTR16, AS_NEAR, roots[i], off, 0, 1, 0);
        IrInst *base = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, AS_NEAR);

        fallback[lanes[i]] = addr->result;
        base->ops[0] = roots[i];
        base->ops[1] = off;
        base->op_count = 2u;
        base->u.ptr_add.scale = 1u;
        ir_block_insert_before(fast, fast->first, base);
        f->values[base->result].def_block = fast->id;

        for (uint32_t j = 0; j < loop->block_count; ++j) {
            IrBlock *b = copy.block[j];

            for (IrInst *inst = b->first; inst; inst = inst->next) {
                if (inst->op == IR_PTR_ADD && inst->op_count == 1 && inst->ops[0] == lane) {
                    inst->ops[0] = roots[i];
                    inst->ops[1] = off;
                    inst->op_count = 2;
                    inst->u.ptr_add.scale = 1u;
                }
            }

            ir_block_replace_uses(b, lane, base->result);
        }
    }

    for (uint32_t i = 0; i < params; ++i) {
        if (!live[i])
            continue;

        IrValId out = ir_block_add_param(f, exit, f->values[head->params[i]].type,
                                        f->values[head->params[i]].addr_space);

        for (uint32_t j = 0; j < old_blocks; ++j) {
            if (!loop->in_loop[j])
                ir_block_replace_uses(f->blocks[j], head->params[i], out);
        }

        ir_vallist_push(f, &live_cold, head->params[i]);
        ir_vallist_push(f, &live_fast, fast_params[i]);
    }

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *old = f->blocks[loop->blocks[i]];

        if (old->last->op == IR_BR && old->last->u.br.target == head->id) {
            IrBlock *b = copy.block[i];
            IrValList *args = &b->last->u.br.args;
            IrValId next = off;
            uint32_t retained = 0;

            if (old->last->u.br.args.items[first] != head->params[first])
                next = insert_count_op(f, b, b->last, IR_ADD, IR_U16, off, hop);

            for (uint32_t j = 0; j < params; ++j) {
                if (!is_parallel_lane(lanes, count, j))
                    args->items[retained++] = args->items[j];
            }

            args->items[retained++] = next;
            args->count = retained;
        }

        old->cold = 1;
    }

    IrValList start = {0};
    uint32_t kept = 0;
    uint32_t kept_from[MAX_PARAMS];

    for (uint32_t i = 0; i < params; ++i) {
        if (!is_parallel_lane(lanes, count, i)) {
            ir_vallist_push(f, &start, initial.items[i]);
            kept_from[kept] = i;
            fast->params[kept++] = fast_params[i];
        }
    }

    ir_vallist_push(f, &start, zero);
    fast->params[kept++] = off;
    fast->param_count = kept;
    pre->last->u.br.target = fast_id;
    pre->last->u.br.args = start;
    branch->u.cond_br.false_args = live_cold;
    fast->last->u.cond_br.false_args = live_fast;
    fast->last->u.cond_br.true_target = guard->id;
    guard->loop_depth = head->loop_depth;
    wrap->loop_depth = head->loop_depth;
    wrap->cold = 1;
    IrInst *limit = ir_build_const(f, guard, IR_U16, bound);
    IrInst *fits = ir_build_cmp(f, guard, IR_CMP_ULE, off, limit->result);
    ir_build_cond_br(f, guard, fits->result, body, NULL, 0, wrap->id, NULL, 0);
    ir_build_br(f, wrap, head->id, fallback, params);
    carry_end_offset(f, fast, guard, head->id, kept_from, params, lanes, count, roots, bound, stride);
    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);
    ir_dce(f);
    return 1;
}

int ir_version_parallel_near_loops(IrFunc *f, const Parser *p)
{
    LoopInfo *loops = NULL;
    uint32_t count = 0;
    int changed = 0;

    collect_natural_loops(f, &loops, &count);

    for (uint32_t i = 0; i < count && !changed; ++i) {
        IrBlock *head = f->blocks[loops[i].header];

        for (uint32_t j = 0; j < head->pred_count; ++j) {
            IrBlockId pred = head->preds[j];

            if (!loops[i].in_loop[pred]) {
                if (loops[i].preheader != IR_BLOCK_NONE) {
                    loops[i].preheader = IR_BLOCK_NONE;
                    break;
                }

                loops[i].preheader = pred;
            }
        }

        changed = version_parallel_near_loop(f, p, &loops[i]);
    }

    free_loop_infos(loops, count);
    return changed;
}

static int unroll_small_indexed_scan(IrFunc *f, const LoopInfo *loop)
{
    IrValId iv, init, limit;
    IrBlockId body, exit_id, first = IR_BLOCK_NONE;
    IrBlock *header = f->blocks[loop->header];
    IrInst *last = NULL;
    const IrInst *inst;
    uint32_t bi, size = 1u, original_blocks = f->block_count;
    int32_t start, end, n;
    int indexed = 0, direction = 1;

    if (loop->block_count < 3u || loop->block_count > 5u) {
        return 0;
    }

    if (!match_simple_counted_loop(f, loop, 1, direction, &iv, &init, &limit, &body, &exit_id)) {
        direction = -1;

        if (!match_simple_counted_loop(f, loop, 1, direction, &iv, &init, &limit, &body, &exit_id)) {
            return 0;
        }
    }

    if (!is_const_i16(f, init, &start) || !is_const_i16(f, limit, &end)) {
        return 0;
    }

    if (f->values[header->last->ops[0]].def_inst->u.cmp.pred >= IR_CMP_SLT) {
        start = (int16_t)start;
        end = (int16_t)end;
    } else {
        start = (uint16_t)start;
        end = (uint16_t)end;
    }

    if ((end - start) * direction < 2 || (end - start) * direction > 8) {
        return 0;
    }

    for (inst = header->first; inst != header->last; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_SLOT_ADDR && inst->result != header->last->ops[0]) {
            return 0;
        }
    }

    for (bi = 0; bi < loop->block_count; ++bi) {
        const IrBlock *block = f->blocks[loop->blocks[bi]];

        if (block == header) {
            continue;
        }

        for (uint32_t k = 0; k < block->pred_count; ++k) {
            if (!loop->in_loop[block->preds[k]]) {
                return 0;
            }
        }

        for (uint32_t k = 0; k < block->succ_count; ++k) {
            if (!loop->in_loop[block->succs[k]] ||
                (block->succs[k] == loop->header && block->id != loop->latch)) {
                return 0;
            }
        }

        size += block->param_count + block->inst_count;

        if (size > 32u) {
            return 0;
        }

        for (inst = block->first; inst; inst = inst->next) {
            switch (inst->op) {
            case IR_PTR_ADD:
                if (inst->op_count == 2u && inst->ops[1] == iv) {
                    const IrInst *base = f->values[inst->ops[0]].def_inst;

                    indexed |= base && (base->op == IR_SLOT_ADDR || base->op == IR_SYM_ADDR);
                }

                break;
            case IR_CONST: case IR_SLOT_ADDR: case IR_SYM_ADDR: case IR_LOAD: case IR_STORE:
            case IR_ZEXT: case IR_SEXT: case IR_TRUNC:
            case IR_CMP: case IR_ADD: case IR_SUB: case IR_CALL: case IR_BR: case IR_COND_BR:
                break;
            default:
                return 0;
            }
        }
    }

    if (!indexed || size * (uint32_t)((end - start) * direction) > 96u) {
        return 0;
    }

    for (n = start; n != end; n += direction) {
        IrValId iteration = const_before_branch(f, header, f->values[iv].type, (uint16_t)n);
        IrInst *next_tail = NULL;
        IrBlockId next = copy_scan_iteration(f, loop, iv, iteration, body, exit_id, &next_tail, NULL);

        if (last) {
            last->u.br.target = next;
        } else {
            first = next;
        }

        last = next_tail;
    }

    fixed_loop_exit_values(f, loop, original_blocks, iv, limit, end);
    header->last->op = IR_BR;
    header->last->op_count = 0;
    memset(&header->last->u.br, 0, sizeof header->last->u.br);
    header->last->u.br.target = first;
    return 1;
}

static int clip_counted_loop(IrFunc *f, const LoopInfo *lp)
{
    IrValId iv, init, limit;
    IrBlockId body, exit_id;
    IrBlock *hdr;
    IrBlock *pre;
    IrInst *guard;
    const IrInst *inst;
    int32_t first, end, original_end;
    IrType type;
    int signed_loop;
    int changed = 0;

    if (!match_simple_counted_loop(f, lp, 1, 0, &iv, &init, &limit, &body, &exit_id) ||
        !is_const_i16(f, init, &first) || !is_const_i16(f, limit, &end)) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    guard = counted_loop_guard(f, lp);
    type = f->values[iv].type;
    signed_loop = guard->u.cmp.pred == IR_CMP_SLT;
    first = signed_loop ? (int16_t)first : (uint16_t)first;
    end = signed_loop ? (int16_t)end : (uint16_t)end;
    original_end = end;

    if ((type != IR_I16 && type != IR_U16) || first >= end) {
        return 0;
    }

    // A skipped iteration must have no effects in its header or in its guard
    for (inst = hdr->first; inst != hdr->last; inst = inst->next) {
        if (inst != guard && inst->op != IR_CONST) {
            return 0;
        }
    }

    while (body != lp->latch) {
        IrBlock *block = f->blocks[body];
        IrInst *term = block->last;
        IrInst *cmp;
        int keep_true;

        if (block->pred_count != 1u || !term || term->op != IR_COND_BR ||
            (term->u.cond_br.true_target == lp->latch) ==
                (term->u.cond_br.false_target == lp->latch)) {
            break;
        }

        cmp = f->values[term->ops[0]].def_inst;
        keep_true = term->u.cond_br.false_target == lp->latch;

        for (inst = block->first; inst != term; inst = inst->next) {
            if (inst != cmp && inst->op != IR_CONST) {
                break;
            }
        }

        if (inst != term || !intersect_loop_guard(f, cmp, iv, keep_true, signed_loop,
                                                  &first, &end)) {
            break;
        }

        term->ops[0] = const_before_branch(f, pre, IR_I1, (uint16_t)keep_true);
        body = keep_true ? term->u.cond_br.true_target : term->u.cond_br.false_target;
        changed = 1;
    }

    if (!changed) {
        return 0;
    }

    if (first >= end) {
        first = original_end;
        end = original_end;
    }

    get_edge_args(pre, hdr->id)->items[0] = const_before_branch(f, pre, type, (uint16_t)first);

    if (end != original_end) {
        uint32_t bi;

        // The original final index is visible to every user after the unique normal exit
        for (bi = 0; bi < f->block_count; ++bi) {
            if (!lp->in_loop[bi]) {
                ir_block_replace_uses(f->blocks[bi], iv, limit);
            }
        }

        guard->ops[1] = const_before_branch(f, pre, type, (uint16_t)end);
    }

    return 1;
}

typedef struct {
    IrBlock *test;
    IrBlock *action;
} GuardedScan;

// Recognize an if with just one action inside the counted loop
static int match_guarded_scan(const IrFunc *f, const LoopInfo *loop, IrBlockId body, GuardedScan *scan)
{
    IrBlock *test = f->blocks[body];
    const IrInst *branch = test->last;
    IrBlock *action;

    if (loop->block_count != 4u || test->param_count || !branch || branch->op != IR_COND_BR ||
        branch->u.cond_br.false_target != loop->latch || branch->u.cond_br.true_target == loop->latch ||
        branch->u.cond_br.true_args.count || branch->u.cond_br.false_args.count) {
        return 0;
    }

    action = f->blocks[branch->u.cond_br.true_target];

    if (action->param_count || action->pred_count != 1u || !action->last ||
        action->last->op != IR_BR || action->last->u.br.target != loop->latch ||
        action->last->u.br.args.count) {
        return 0;
    }

    // When the actions share their test, its instructions can only read memory or compute values
    for (const IrInst *inst = test->first; inst != branch; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_SYM_ADDR && inst->op != IR_PTR_ADD &&
            inst->op != IR_LOAD && inst->op != IR_CMP && inst->op != IR_ZEXT &&
            inst->op != IR_SEXT && inst->op != IR_TRUNC && inst->op != IR_BOOL) {
            return 0;
        }
    }

    scan->test = test;
    scan->action = action;
    return 1;
}

// The second action moves to the first loop and keeps its own local values and the shared index
static int scan_values_stay_local(const IrFunc *f, const LoopInfo *loop, const GuardedScan *scan, IrValId iv)
{
    for (IrValId v = 1; v < f->value_count; ++v) {
        IrBlockId defined = f->values[v].def_block;

        if (defined == IR_BLOCK_NONE || !loop->in_loop[defined]) {
            continue;
        }

        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            if (loop->in_loop[bi] && (bi != scan->action->id || v == iv || defined == bi)) {
                continue;
            }

            for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
                if (ir_inst_uses_value(inst, v)) {
                    return 0;
                }
            }
        }
    }

    return 1;
}

static int fusion_range(const IrFunc *f, IrValId value, IrValId iv, uint32_t iv_hi,
                        unsigned depth, uint32_t *low, uint32_t *high)
{
    const IrInst *def;
    uint32_t lo, hi;
    int32_t amount;

    if (value == iv) {
        *low = 0;
        *high = iv_hi;
        return 1;
    }

    def = f->values[value].def_inst;

    if (!depth || !def || def->op_count != 2u || def->type != IR_U16 ||
        !is_const_i16(f, def->ops[1], &amount) || amount < 0 ||
        !fusion_range(f, def->ops[0], iv, iv_hi, depth - 1u, &lo, &hi)) {
        return 0;
    }

    if (def->op == IR_ADD && hi + (uint32_t)amount <= 65535u) {
        *low = lo + (uint32_t)amount;
        *high = hi + (uint32_t)amount;
    } else if (def->op == IR_SHL && amount < 16 && hi <= (65535u >> amount)) {
        *low = lo << amount;
        *high = hi << amount;
    } else if (def->op == IR_LSHR && amount < 16) {
        *low = lo >> amount;
        *high = hi >> amount;
    } else {
        return 0;
    }

    return 1;
}

static int scan_offset_range(const IrFunc *f, const LoopMemEff *effect, IrValId iv, uint32_t last,
                             uint32_t *low, uint32_t *high)
{
    const IrInst *addr = f->values[effect->ptr].def_inst;
    const IrInst *base;
    uint32_t lo = 0, hi = 0;
    uint32_t scale = 0;
    int64_t offset, end;

    if (!addr) {
        return 0;
    }

    if (addr->op == IR_PTR_ADD && addr->op_count == 2u) {
        base = f->values[addr->ops[0]].def_inst;

        if (!base || base->op != IR_SYM_ADDR ||
            !fusion_range(f, addr->ops[1], iv, last, 4, &lo, &hi)) {
            return 0;
        }

        offset = (int64_t)base->u.sym.offset + addr->u.ptr_add.imm_offset;
        scale = addr->u.ptr_add.scale;
    } else if (addr->op == IR_SYM_ADDR) {
        offset = addr->u.sym.offset;
    } else {
        return 0;
    }

    end = offset + (int64_t)hi * scale + effect->bytes - 1;
    offset += (int64_t)lo * scale;

    if (offset < 0 || end < offset || end > 65535) {
        return 0;
    }

    *low = (uint32_t)offset;
    *high = (uint32_t)end;
    return 1;
}

static int scans_disjoint_through(const IrFunc *f, const LoopMemEff *a, unsigned na, IrValId iv_a,
                                  const LoopMemEff *b, unsigned nb, IrValId iv_b, unsigned last)
{
    for (unsigned i = 0; i < na; ++i) {
        for (unsigned j = 0; j < nb; ++j) {
            uint32_t low_a, high_a, low_b, high_b;

            if (a[i].sym != b[j].sym || (!a[i].is_write && !b[j].is_write)) {
                continue;
            }

            if (!scan_offset_range(f, &a[i], iv_a, last, &low_a, &high_a) ||
                !scan_offset_range(f, &b[j], iv_b, last, &low_b, &high_b) ||
                (high_a >= low_b && high_b >= low_a)) {
                return 0;
            }
        }
    }

    return 1;
}

typedef struct {
    const IrInst *load;
    unsigned maximum;
} ScanCounter;

// An indexed append advances its word counter at most once per iteration
static int bounded_scan_access(const IrFunc *f, const LoopMemEff *access, const GuardedScan *scan,
                               IrValId iv, unsigned first, unsigned last, ScanCounter *counter)
{
    const IrInst *addr = f->values[access->ptr].def_inst;
    const IrInst *index;
    const IrInst *base;
    const IrInst *counter_addr;
    uint32_t lo, hi;
    uint32_t size;
    uint32_t appends = last - first + 1u;

    if (!f->parser || !addr) {
        return 0;
    }

    size = ast_type_width(f->parser, access->sym->type);

    if (scan_offset_range(f, access, iv, last, &lo, &hi)) {
        return hi < size;
    }

    if (!scan || addr->op != IR_PTR_ADD || addr->op_count != 2u ||
        addr->u.ptr_add.scale != 1u || addr->u.ptr_add.imm_offset ||
        access->bytes != 1u || size < appends) {
        return 0;
    }

    base = f->values[addr->ops[0]].def_inst;
    index = f->values[addr->ops[1]].def_inst;

    if (!base || base->op != IR_SYM_ADDR || base->u.sym.offset || !index ||
        index->op != IR_LOAD || index->type != IR_U16 || index->block_id != scan->action->id ||
        index->u.mem.access_bytes != 2u || (counter->load && counter->load != index)) {
        return 0;
    }

    counter_addr = f->values[index->ops[0]].def_inst;

    if (!counter_addr || counter_addr->op != IR_SYM_ADDR || !counter_addr->u.sym.sym ||
        counter_addr->u.sym.offset || counter_addr->type != IR_PTR16) {
        return 0;
    }

    counter->load = index;

    if (size - appends < counter->maximum) {
        counter->maximum = size - appends;
    }

    return 1;
}

static int scan_counter_steps_once(const IrFunc *f, const ScanCounter *counter, const GuardedScan *scan)
{
    const IrInst *load = counter->load;
    const Symbol *symbol = resolve_loop_sym_root(f, load->ops[0]);
    int steps = 0;

    for (const IrInst *inst = scan->action->first; inst; inst = inst->next) {
        const IrInst *step;
        int32_t amount;

        if (inst->op != IR_STORE || resolve_loop_sym_root(f, inst->ops[0]) != symbol) {
            continue;
        }

        step = f->values[inst->ops[1]].def_inst;

        if (inst->ops[0] != load->ops[0] || inst->u.mem.access_bytes != 2u ||
            !step || step->op != IR_ADD || step->ops[0] != load->result ||
            !is_const_i16(f, step->ops[1], &amount) || amount != 1) {
            return 0;
        }

        ++steps;
    }

    return steps == 1;
}

static int plain_scan_header(const IrFunc *f, const LoopInfo *loop)
{
    const IrBlock *header = f->blocks[loop->header];
    const IrInst *guard = f->values[header->last->ops[0]].def_inst;

    for (const IrInst *inst = header->first; inst != header->last; inst = inst->next) {
        if (inst != guard && inst->op != IR_CONST) {
            return 0;
        }
    }

    return 1;
}

typedef struct {
    const LoopInfo *loop;
    IrBlockId body;
    IrBlockId exit;
    IrValId iv;
    const LoopMemEff *effects;
    unsigned count;
} FusionInput;

// Share the scan and its predicate. When the ranges may overlap, run the actions on separate passes
static int guard_scan_fusion(IrFunc *f, const FusionInput *left, const FusionInput *right,
                             IrValId initial, IrValId limit, uint32_t last)
{
    const LoopInfo *a = left->loop;
    const LoopInfo *b = right->loop;
    IrBlock *pre = f->blocks[a->preheader];
    IrBlock *between = f->blocks[left->exit];
    GuardedScan scan_a, scan_b;
    const Symbol *written[32];
    unsigned count = 0;
    int32_t constant_start;
    unsigned start = 0;
    IrBlock *pass, *first, *second, *finished;
    IrValId bound, yes, no, run_a, run_b;
    IrValId repeat[2];
    IrInst *guard;
    IrInst *jump = pre->last;
    IrBlock *guard_block = pre;
    ScanCounter counter = { NULL, 65535u };

    if (pre->last->op != IR_BR || between->first != between->last || between->param_count ||
        last >= 65535u ||
        !match_guarded_scan(f, a, left->body, &scan_a) || !match_guarded_scan(f, b, right->body, &scan_b) ||
        !plain_scan_header(f, a) || !plain_scan_header(f, b)) {
        return 0;
    }

    // A runtime start can only shorten the scan from this lower bound
    if (is_const_i16(f, initial, &constant_start)) {
        start = (uint16_t)constant_start;
    }

    while (last > start && !scans_disjoint_through(f, left->effects, left->count, left->iv, right->effects, right->count, right->iv, last)) {
        last /= 2u;
    }

    if (last <= start) {
        return 0;
    }

    for (unsigned i = 0; i < left->count; ++i) {
        if (left->effects[i].is_write) {
            written[count++] = left->effects[i].sym;
        }
    }

    if (!ir_same_read_expression(f, scan_a.test->last->ops[0], scan_b.test->last->ops[0],
                                 written, count, 0, left->iv, right->iv) ||
        !scan_values_stay_local(f, a, &scan_a, left->iv) || !scan_values_stay_local(f, b, &scan_b, right->iv)) {
        return 0;
    }

    for (unsigned i = 0; i < left->count; ++i) {
        if (!bounded_scan_access(f, &left->effects[i], &scan_a, left->iv, start, last, &counter)) {
            return 0;
        }
    }

    for (unsigned i = 0; i < right->count; ++i) {
        if (!bounded_scan_access(f, &right->effects[i], NULL, right->iv, start, last, &counter) ||
            (counter.load && right->effects[i].is_write &&
             right->effects[i].sym == resolve_loop_sym_root(f, counter.load->ops[0]))) {
            return 0;
        }
    }

    if (counter.load && !scan_counter_steps_once(f, &counter, &scan_a)) {
        return 0;
    }

    ir_block_remove(pre, jump);
    bound = ir_build_const(f, pre, f->values[limit].type, (uint16_t)(last + 1u))->result;
    yes = ir_build_const(f, pre, IR_I1, 1u)->result;
    no = ir_build_const(f, pre, IR_I1, 0u)->result;
    guard = ir_build_cmp(f, pre, IR_CMP_ULE, limit, bound);

    pass = ir_func_add_block(f, "scan_pass");
    run_a = ir_block_add_param(f, pass, IR_I1, AS_NONE);
    run_b = ir_block_add_param(f, pass, IR_I1, AS_NONE);
    ir_build_br(f, pass, a->header, &initial, 1u);

    if (counter.load) {
        const IrInst *address = f->values[counter.load->ops[0]].def_inst;
        IrInst *base;
        IrValId value, maximum;
        IrValId slow[2] = { yes, no };

        guard_block = ir_func_add_block(f, "scan_counter_guard");
        ir_build_cond_br(f, pre, guard->result, guard_block->id, NULL, 0, pass->id, slow, 2u);
        base = ir_build_sym_addr(f, guard_block, address->type, address->addr_space, address->u.sym.sym,
                                 NULL, address->u.sym.name, 0, address->u.sym.fixed_bank);
        value = ir_build_load(f, guard_block, IR_U16, AS_NONE, base->result, address->addr_space, 0, 2u)->result;
        maximum = ir_build_const(f, guard_block, IR_U16, counter.maximum)->result;
        guard = ir_build_cmp(f, guard_block, IR_CMP_ULE, value, maximum);
    }

    ir_block_append(guard_block, jump);
    jump->u.br.target = pass->id;
    jump->u.br.args.count = 0u;
    ir_vallist_push(f, &jump->u.br.args, yes);
    ir_vallist_push(f, &jump->u.br.args, guard->result);

    first = ir_func_add_block(f, "first_scan_action");
    second = ir_func_add_block(f, "second_scan_action");
    finished = ir_func_add_block(f, "finished_scan");
    scan_a.test->last->u.cond_br.true_target = first->id;
    ir_build_cond_br(f, first, run_a, scan_a.action->id, NULL, 0, scan_b.action->id, NULL, 0);
    scan_a.action->last->u.br.target = second->id;
    ir_build_cond_br(f, second, run_b, scan_b.action->id, NULL, 0, a->latch, NULL, 0);
    ir_block_replace_uses(scan_b.action, right->iv, left->iv);
    scan_b.action->last->u.br.target = a->latch;

    f->blocks[a->header]->last->u.cond_br.false_target = finished->id;
    repeat[0] = no;
    repeat[1] = yes;
    ir_build_cond_br(f, finished, run_b, right->exit, NULL, 0, pass->id, repeat, 2u);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

static int fuse_adjacent_counted_loops(IrFunc *f, const LoopInfo *loops, uint32_t lcount,
                                      const IrBlock *inline_header)
{
    uint32_t i;
    uint32_t j;

    if (lcount < 2) {
        return 0;
    }

    ir_func_recompute_uses(f);

    for (i = 0; i < lcount; ++i) {
        IrValId iv1, init1, lim1;
        IrBlockId body1, exit1;
        IrBlock *eb1;
        int32_t c_init1 = 0;
        int has_ci1, merged_latch1;

        if (inline_header && f->blocks[loops[i].header] != inline_header) {
            continue;
        }

        // CFG cleanup can merge a straight-line body into the latch
        merged_latch1 = loops[i].block_count == 2u;
        if (!match_simple_counted_loop(f, &loops[i], 0, merged_latch1, &iv1, &init1, &lim1, &body1, &exit1) ||
            !ir_block_dominates(f, f->values[lim1].def_block, loops[i].preheader)) {
            continue;
        }

        eb1 = f->blocks[exit1];

        if (eb1->pred_count != 1u || eb1->preds[0] != loops[i].header ||
            !eb1->last || eb1->last->op != IR_BR) {
            continue;
        }

        has_ci1 = is_const_i16(f, init1, &c_init1);

        for (j = 0; j < lcount; ++j) {
            IrValId iv2, init2, lim2;
            IrBlockId body2, exit2;
            int32_t c_init2 = 0;
            int has_ci2, merged_latch2;
            LoopMemEff eff1[32], eff2[32];
            uint32_t n1 = 0, n2 = 0;
            int32_t iv_hi;
            uint32_t a, b_idx;
            int conflict = 0;
            int exit_ok = 1;
            IrBlock *pre1, *header2;

            if (i == j || loops[j].preheader != exit1 || loops[j].header != eb1->last->u.br.target) {
                continue;
            }

            merged_latch2 = loops[j].block_count == 2u;
            if (!match_simple_counted_loop(f, &loops[j], 0, merged_latch2, &iv2, &init2, &lim2, &body2, &exit2)) {
                continue;
            }

            if (lim1 != lim2) {
                continue;
            }

            has_ci2 = is_const_i16(f, init2, &c_init2);

            if (!(init1 == init2 || (has_ci1 && has_ci2 && c_init1 == c_init2))) {
                continue;
            }

            // Removing the second header may only discard its branch and unused values
            header2 = f->blocks[loops[j].header];
            if (!plain_scan_header(f, &loops[j]) || f->values[header2->last->ops[0]].use_count != 1u) {
                continue;
            }

            for (const IrInst *inst = header2->first; inst != header2->last; inst = inst->next) {
                if (inst->op == IR_CONST && f->values[inst->result].use_count) {
                    exit_ok = 0;
                    break;
                }
            }

            if (!exit_ok) {
                continue;
            }

            iv_hi = infer_iv_max_from_arrays(f, &loops[i], iv1);
            {
                int32_t hi2 = infer_iv_max_from_arrays(f, &loops[j], iv2);

                if (hi2 < iv_hi) {
                    iv_hi = hi2;
                }
            }

            if (!collect_loop_mem_effects(f, &loops[i], iv1, iv_hi, eff1, &n1) ||
                !collect_loop_mem_effects(f, &loops[j], iv2, iv_hi, eff2, &n2)) {
                continue;
            }

            // Check every pair (L1, L2) with at least one write for byte-range disjointness
            for (a = 0; a < n1 && !conflict; ++a) {
                for (b_idx = 0; b_idx < n2; ++b_idx) {
                    if (!eff1[a].is_write && !eff2[b_idx].is_write) {
                        continue;
                    }

                    if (eff1[a].sym == eff2[b_idx].sym && (merged_latch1 || merged_latch2 ||
                        !(eff1[a].hi < eff2[b_idx].lo || eff2[b_idx].hi < eff1[a].lo))) {
                        conflict = 1;
                        break;
                    }
                }
            }

            if (conflict) {
                if (merged_latch1 || merged_latch2) {
                    continue;
                }

                FusionInput left = { &loops[i], body1, exit1, iv1, eff1, n1 };
                FusionInput right = { &loops[j], body2, exit2, iv2, eff2, n2 };

                if (guard_scan_fusion(f, &left, &right, init1, lim1, (uint32_t)iv_hi)) {
                    return 1;
                }

                continue;
            }

            // Check any instructions in exit1 (between L1 and L2) can safely hoist to pre1
            {
                const IrInst *ei;

                for (ei = eb1->first; ei && ei != eb1->last; ei = ei->next) {
                    uint32_t oi;

                    if (ei->op == IR_LOAD && !(ei->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                        const Symbol *lsym = resolve_loop_sym_root(f, ei->ops[0]);

                        if (!lsym) {
                            exit_ok = 0;
                            break;
                        }

                        for (a = 0; a < n1; ++a) {
                            if (eff1[a].is_write && eff1[a].sym == lsym) {
                                exit_ok = 0;
                                break;
                            }
                        }
                    } else if (!is_licm_safe(ei)) {
                        exit_ok = 0;
                        break;
                    }

                    for (oi = 0; oi < ei->op_count; ++oi) {
                        if (loops[i].in_loop[f->values[ei->ops[oi]].def_block]) {
                            exit_ok = 0;
                            break;
                        }
                    }

                    if (!exit_ok) {
                        break;
                    }
                }
            }

            if (!exit_ok) {
                continue;
            }

            pre1 = f->blocks[loops[i].preheader];

            // Hoist safe instructions from exit1 into pre1
            {
                IrInst *ei = eb1->first;

                while (ei && ei != eb1->last) {
                    IrInst *en = ei->next;

                    ir_block_remove(eb1, ei);
                    ir_block_insert_before(pre1, pre1->last, ei);

                    if (ei->result != IR_VAL_NONE) {
                        f->values[ei->result].def_block = pre1->id;
                    }

                    ei = en;
                }
            }

            ir_func_replace_all_uses(f, iv2, iv1);

            if (merged_latch1 || merged_latch2) {
                IrInst *left_back = f->blocks[loops[i].latch]->last;
                IrInst *right_back = f->blocks[loops[j].latch]->last;

                // Keep the body work in both latches and reuse the first loop's next index
                right_back->u.br = left_back->u.br;
                left_back->u.br.target = body2;
                left_back->u.br.args = (IrValList){0};
            } else {
                // Keep the index update after both bodies so their tests can share the index
                for (uint32_t k = 0; k < loops[i].block_count; ++k) {
                    IrBlockId id = loops[i].blocks[k];

                    if (id != loops[i].latch) {
                        redirect_edge(f->blocks[id], loops[i].latch, body2);
                    }
                }

                for (uint32_t k = 0; k < loops[j].block_count; ++k) {
                    IrBlockId id = loops[j].blocks[k];

                    if (id != loops[j].header && id != loops[j].latch) {
                        redirect_edge(f->blocks[id], loops[j].latch, loops[i].latch);
                    }
                }
            }

            // Redirect hdr1 exit edge from exit1 -> exit2
            f->blocks[loops[i].header]->last->u.cond_br.false_target = exit2;
            f->cfg_valid = 0;
            f->dom_valid = 0;
            return 1;
        }
    }

    return 0;
}

int ir_try_fuse_inlined_loop(IrFunc *f, IrBlockId inline_entry, const Parser *p)
{
    LoopInfo *loops;
    uint32_t count;
    const IrBlock *header = NULL;
    int fused;

    // Save the cloned loop's identity before CFG cleanup rebuilds the block numbering
    collect_natural_loops(f, &loops, &count);
    for (uint32_t i = 0; i < count; ++i) {
        if (loops[i].header >= inline_entry) {
            header = f->blocks[loops[i].header];
            break;
        }
    }

    free_loop_infos(loops, count);
    if (!header) {
        return 0;
    }

    ir_known_optimize(f, p);
    ir_cfg_simplify(f);
    ir_gvn_optimize(f, p);
    loops = NULL;
    count = 0;
    collect_loops_with_preheaders(f, &loops, &count);
    fused = fuse_adjacent_counted_loops(f, loops, count, header);
    free_loop_infos(loops, count);
    return fused;
}

static const Symbol *copy_array_index(const IrFunc *f, IrValId ptr, IrAddrSpace as, IrValId *index)
{
    const IrInst *address = f->values[ptr].def_inst;
    const IrInst *base;
    const IrInst *cast;
    const Symbol *array;

    if (!address || address->op != IR_PTR_ADD || address->op_count != 2u ||
        address->u.ptr_add.scale != 1u || address->u.ptr_add.imm_offset != 0) {
        return NULL;
    }

    base = f->values[address->ops[0]].def_inst;

    if (!base || base->op != IR_SYM_ADDR || base->addr_space != as || base->u.sym.offset) {
        return NULL;
    }

    array = base->u.sym.sym;

    if (!array || ast_volatile_type(array->type) ||
        (!array->type.array && !ast_structure_object(array->type))) {
        return NULL;
    }

    *index = address->ops[1];
    cast = f->values[*index].def_inst;

    if (cast && cast->op == IR_ZEXT) {
        *index = cast->ops[0];
    }

    return array;
}

// A checked byte run can compare two bytes at once when both belong to the same object
static int widen_fixed_byte_scan(IrFunc *f, const Parser *p, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrInst *guard = counted_loop_guard(f, loop);
    IrBlock *body, *failure, *pre;
    IrValList *enter, *back;
    IrValId iv, index;
    IrInst *test, *load, *step;
    const Symbol *array;
    int32_t start, end, byte = 0, delta;
    int equal;

    if (!guard || loop->block_count != 3u || loop->latch_count != 1u ||
        loop->preheader == IR_BLOCK_NONE || head->param_count != 1u ||
        head->pred_count != 2u || !latch->last || latch->last->op != IR_BR ||
        (guard->u.cmp.pred != IR_CMP_ULT && guard->u.cmp.pred != IR_CMP_SLT)) {
        return 0;
    }

    pre = f->blocks[loop->preheader];
    enter = get_edge_args(pre, head->id);
    back = get_edge_args(latch, head->id);
    iv = head->params[0];

    if (!enter || !back || enter->count != 1u || back->count != 1u ||
        guard->ops[0] != iv || !is_const_i16(f, enter->items[0], &start) ||
        !is_const_i16(f, guard->ops[1], &end) || start < 0 || end - start < 16 ||
        (end - start) % 2) {
        return 0;
    }

    body = f->blocks[head->last->u.cond_br.true_target];
    step = f->values[back->items[0]].def_inst;

    if (body == latch || !body->last || body->last->op != IR_COND_BR ||
        !step || step->op != IR_ADD || step->ops[0] != iv ||
        !is_const_i16(f, step->ops[1], &delta) || delta != 1) {
        return 0;
    }

    test = f->values[body->last->ops[0]].def_inst;

    if (!test || (test->op != IR_BOOL &&
        (test->op != IR_CMP || (test->u.cmp.pred != IR_CMP_EQ && test->u.cmp.pred != IR_CMP_NE) ||
         !is_const_i16(f, test->ops[1], &byte) || byte < 0 || byte > UINT8_MAX))) {
        return 0;
    }

    equal = test->op == IR_CMP && test->u.cmp.pred == IR_CMP_EQ;
    failure = f->blocks[equal ? body->last->u.cond_br.false_target : body->last->u.cond_br.true_target];
    load = f->values[test->ops[0]].def_inst;
    ir_func_recompute_uses(f);

    if ((equal ? body->last->u.cond_br.true_target : body->last->u.cond_br.false_target) != latch->id ||
        loop->in_loop[failure->id] || !failure->first || failure->first->op != IR_CALL ||
        failure->first->u.call.args.count || !is_noreturn_call_inst(failure->first) ||
        failure->first->next != failure->last || !failure->last || failure->last->op != IR_UNREACHABLE ||
        !load || load->op != IR_LOAD || load->block_id != body->id || load->type != IR_U8 ||
        load->u.mem.access_bytes != 1u || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u || f->values[test->result].use_count != 1u) {
        return 0;
    }

    array = copy_array_index(f, load->ops[0], AS_NEAR, &index);

    if (!array || index != iv || (uint32_t)end > ast_type_width(p, array->type) ||
        f->values[iv].use_count != 3u || f->values[step->result].use_count != 1u ||
        f->values[load->ops[0]].use_count != 1u) {
        return 0;
    }

    const IrInst *address = f->values[load->ops[0]].def_inst;

    if (address->ops[1] != iv && f->values[address->ops[1]].use_count != 1u) {
        return 0;
    }

    // Skipping the odd indices is safe only when the rest of the loop has no observations
    for (uint32_t i = 0; i < loop->block_count; ++i) {
        IrBlock *block = f->blocks[loop->blocks[i]];

        for (const IrInst *inst = block->first; inst != block->last; inst = inst->next) {
            if (inst != load && inst != test && inst != guard && inst != step &&
                inst->op != IR_PTR_ADD && inst->op != IR_SYM_ADDR && inst->op != IR_CONST &&
                inst->op != IR_ZEXT) {
                return 0;
            }
        }
    }

    step->ops[1] = const_before_branch(f, pre, f->values[iv].type, 2);
    load->u.mem.access_bytes = 2u;
    load->type = IR_U16;
    f->values[load->result].type = IR_U16;
    memset(&f->values[load->result].known, 0, sizeof f->values[load->result].known);
    test->op = IR_CMP;
    test->op_count = 2u;
    test->u.cmp.pred = equal ? IR_CMP_EQ : IR_CMP_NE;
    test->ops[1] = const_before_branch(f, pre, IR_U16, (uint16_t)(byte * 257));
    return 1;
}

typedef struct {
    IrBlock *pre, *scan;
    const IrInst *load;
    IrValId expected;
    uint32_t count_index, cursor_index;
    IrBlockId failure, exit;
    uint32_t exit_count;
} CountedByteScan;

static int count_is_positive_at_entry(const IrFunc *f, const IrBlock *pre, IrValId count)
{
    const IrInst *branch, *test;
    int32_t value;

    if (is_const_i16(f, count, &value)) {
        return (uint16_t)value >= 8u;
    }

    if (pre->pred_count != 1u || (f->values[count].known.valid && f->values[count].known.umax < 8u)) {
        return 0;
    }

    branch = f->blocks[pre->preds[0]]->last;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != pre->id ||
        branch->u.cond_br.false_target == pre->id) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;
    return test && test->ops[0] == count &&
           (test->op == IR_BOOL || (test->op == IR_CMP &&
            (test->u.cmp.pred == IR_CMP_NE || test->u.cmp.pred == IR_CMP_UGT || test->u.cmp.pred == IR_CMP_SGT) &&
            is_const_i16(f, test->ops[1], &value) && value == 0));
}

// Replace a pure byte fill with a seed and an overlapping bank-local block move
static int collapse_counted_byte_fill(IrFunc *f, IrBlock *body)
{
    IrInst *branch = body->last;
    const IrInst *store = body->first;
    const IrInst *test, *step, *advance;
    IrBlock *pre;
    IrValId cursor, count, start, size;
    unsigned p, c;
    int32_t literal;
    IrInst *fill;
    IrValList exit;
    IrBlockId after;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != body->id ||
        branch->u.cond_br.false_target == body->id || body->pred_count != 2u || body->param_count != 2u ||
        branch->u.cond_br.true_args.count != 2u || branch->u.cond_br.false_args.count > 1u ||
        !store || store->op != IR_STORE || store->u.mem.access_bytes != 1u ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[store->ops[1]].type != IR_U8 || !is_const_i16(f, store->ops[1], &literal)) {
        return 0;
    }

    cursor = store->ops[0];

    if (!f->values[cursor].is_param || f->values[cursor].def_block != body->id ||
        f->values[cursor].type != IR_PTR16 || f->values[cursor].addr_space != AS_NEAR ||
        f->values[cursor].use_count != 2u) {
        return 0;
    }

    p = f->values[cursor].def_param_index;
    c = !p;
    count = body->params[c];
    test = f->values[branch->ops[0]].def_inst;
    step = f->values[branch->u.cond_br.true_args.items[c]].def_inst;
    advance = f->values[branch->u.cond_br.true_args.items[p]].def_inst;

    if (ir_type_bytes(f->values[count].type) != 2u || f->values[count].use_count != 1u ||
        !step || step->op != IR_SUB || step->block_id != body->id || step->ops[0] != count ||
        !is_const_i16(f, step->ops[1], &literal) || literal != 1 || f->values[step->result].use_count != 2u ||
        !test || test->block_id != body->id || test->ops[0] != step->result || f->values[test->result].use_count != 1u ||
        (test->op != IR_BOOL && (test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
         !is_const_i16(f, test->ops[1], &literal) || literal != 0)) ||
        !advance || advance->op != IR_PTR_ADD || advance->block_id != body->id || advance->op_count != 1u ||
        advance->ops[0] != cursor || advance->u.ptr_add.imm_offset != 1) {
        return 0;
    }

    exit = branch->u.cond_br.false_args;
    after = branch->u.cond_br.false_target;

    if ((exit.count && exit.items[0] != advance->result) ||
        f->values[advance->result].use_count != 1u + exit.count) {
        return 0;
    }

    for (const IrInst *inst = store->next; inst != branch; inst = inst->next) {
        if (inst != test && inst != step && inst != advance) {
            return 0;
        }
    }

    pre = f->blocks[body->preds[body->preds[0] == body->id ? 1u : 0u]];

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != body->id ||
        pre->last->u.br.args.count != 2u || f->values[store->ops[1]].def_block == body->id) {
        return 0;
    }

    start = pre->last->u.br.args.items[p];
    size = pre->last->u.br.args.items[c];

    if (!count_is_positive_at_entry(f, pre, size)) {
        return 0;
    }

    ir_block_remove(pre, pre->last);
    fill = ir_inst_create(f, IR_MEMSET, IR_VOID, AS_NEAR);
    fill->op_count = 3u;
    fill->ops[0] = start;
    fill->ops[1] = store->ops[1];
    fill->ops[2] = size;
    ir_block_append(pre, fill);

    if (exit.count) {
        IrValId end = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, start, size, 0, 1u, 0u)->result;

        ir_build_br(f, pre, after, &end, 1u);
    } else {
        ir_build_br(f, pre, after, NULL, 0u);
    }

    return 1;
}

void ir_compact_memory_loops(IrFunc *f, const Parser *p)
{
    int changed = 0;

    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        if (f->blocks[i]->reachable && (collapse_counted_byte_fill(f, f->blocks[i]) ||
            (!p->no_indexed_operands && share_static_word_index(f, p, f->blocks[i])))) {
            changed = 1;
            ir_func_compute_doms(f);
            ir_func_recompute_uses(f);
        }
    }

    if (changed) {
        LoopInfo *loops = NULL;
        uint32_t count = 0;

        ir_cfg_simplify(f);
        ir_dce(f);
        collect_natural_loops(f, &loops, &count);
        free_loop_infos(loops, count);
    }
}

static int match_counted_byte_scan(IrFunc *f, IrBlock *scan, CountedByteScan *out)
{
    const IrInst *branch = scan->last;
    const IrInst *test, *load, *restart, *count_test, *step, *advance;
    IrBlock *pre, *latch, *failure;
    IrValId cursor, count, expected = IR_VAL_NONE;
    uint32_t pos, other;
    int32_t literal;

    if (scan->pred_count != 2u || scan->param_count != 2u || !branch ||
        branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;
    failure = f->blocks[branch->u.cond_br.true_target];
    latch = f->blocks[branch->u.cond_br.false_target];
    restart = latch->last;

    if (!test || test->block_id != scan->id || latch == scan || latch->pred_count != 1u ||
        latch->preds[0] != scan->id || !restart || restart->op != IR_COND_BR ||
        restart->u.cond_br.true_target != scan->id || restart->u.cond_br.false_target == scan->id ||
        restart->u.cond_br.true_args.count != 2u || restart->u.cond_br.false_args.count > 1u ||
        !failure->first || !is_noreturn_call_inst(failure->first) || failure->first->u.call.args.count ||
        failure->first->next != failure->last || !failure->last || failure->last->op != IR_UNREACHABLE) {
        return 0;
    }

    if (test->op == IR_CMP && test->u.cmp.pred == IR_CMP_NE && f->values[test->ops[1]].type == IR_U8 &&
        f->values[test->ops[1]].def_block != scan->id && f->values[test->ops[1]].def_block != latch->id) {
        expected = test->ops[1];
    } else if (test->op != IR_BOOL) {
        return 0;
    }

    load = f->values[test->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->block_id != scan->id || load->type != IR_U8 ||
        load->u.mem.access_bytes != 1u || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u || f->values[test->result].use_count != 1u) {
        return 0;
    }

    cursor = load->ops[0];

    if (!f->values[cursor].is_param || f->values[cursor].def_block != scan->id ||
        f->values[cursor].type != IR_PTR16 || f->values[cursor].addr_space != AS_NEAR ||
        f->values[cursor].use_count != 2u) {
        return 0;
    }

    pos = f->values[cursor].def_param_index;
    other = !pos;
    count = scan->params[other];
    pre = f->blocks[scan->preds[scan->preds[0] == latch->id ? 1u : 0u]];
    step = f->values[restart->u.cond_br.true_args.items[other]].def_inst;
    advance = f->values[restart->u.cond_br.true_args.items[pos]].def_inst;
    count_test = f->values[restart->ops[0]].def_inst;

    // The extra live cursor and endpoint can displace registers in deeply nested loops
    if (pre->loop_depth >= 3u) {
        return 0;
    }

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != scan->id ||
        pre->last->u.br.args.count != 2u || ir_type_bytes(f->values[count].type) != 2u ||
        f->values[count].use_count != 1u || !step || step->op != IR_SUB || step->block_id != latch->id ||
        step->ops[0] != count || !is_const_i16(f, step->ops[1], &literal) || literal != 1 ||
        f->values[step->result].use_count != 2u || !count_test || count_test->ops[0] != step->result ||
        count_test->block_id != latch->id || f->values[count_test->result].use_count != 1u ||
        (count_test->op != IR_BOOL && (count_test->op != IR_CMP || count_test->u.cmp.pred != IR_CMP_NE ||
         !is_const_i16(f, count_test->ops[1], &literal) || literal != 0)) ||
        !advance || advance->op != IR_PTR_ADD || advance->block_id != latch->id ||
        advance->op_count != 1u || advance->ops[0] != cursor || advance->u.ptr_add.imm_offset != 1) {
        return 0;
    }

    uint32_t exit_count = restart->u.cond_br.false_args.count;

    if ((exit_count && restart->u.cond_br.false_args.items[0] != advance->result) ||
        f->values[advance->result].use_count != 1u + exit_count ||
        (expected && !ir_block_dominates(f, f->values[expected].def_block, pre->id))) {
        return 0;
    }

    for (const IrInst *inst = scan->first; inst != branch; inst = inst->next) {
        if (inst != load && inst != test) {
            return 0;
        }
    }

    for (const IrInst *inst = latch->first; inst != restart; inst = inst->next) {
        if (inst != step && inst != advance && inst != count_test) {
            return 0;
        }
    }

    *out = (CountedByteScan){pre, scan, load, expected, other, pos,
                            failure->id, restart->u.cond_br.false_target, exit_count};
    return 1;
}

static void widen_counted_byte_scan(IrFunc *f, const CountedByteScan *scan)
{
    IrBlock *pre = scan->pre;
    IrValList original = pre->last->u.br.args;
    IrValId count = original.items[scan->count_index];
    IrValId start = original.items[scan->cursor_index];
    IrValId tail_args[2];
    IrBlock *setup, *body, *step, *tail;
    IrValId even, end, valid, pattern, cursor, loaded, failed, next, again, one, odd, last_args[1];

    ir_block_remove(pre, pre->last);
    even = ir_build_const(f, pre, IR_U16, 0xfffe)->result;
    even = ir_build_binary(f, pre, IR_AND, IR_U16, count, even)->result;
    end = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, start, even, 0, 1u, 0)->result;
    valid = ir_build_cmp(f, pre, IR_CMP_UGT, end, start)->result;

    // A positive, non-wrapping span keeps both bytes of every read in the WRAM bank
    setup = ir_func_add_block(f, "scan_pair_setup");
    body = ir_func_add_block(f, "scan_pair_body");
    step = ir_func_add_block(f, "scan_pair_step");
    tail = ir_func_add_block(f, "scan_pair_tail");
    ir_build_cond_br(f, pre, valid, setup->id, NULL, 0u, scan->scan->id, original.items, 2u);

    if (scan->expected) {
        IrValId fill = insert_count_op(f, setup, NULL, IR_ZEXT, IR_U16, scan->expected, IR_VAL_NONE);
        IrValId factor = ir_build_const(f, setup, IR_U16, 257)->result;

        pattern = ir_build_binary(f, setup, IR_MUL, IR_U16, fill, factor)->result;
    } else {
        pattern = ir_build_const(f, setup, IR_U16, 0)->result;
    }

    cursor = ir_block_add_param(f, body, IR_PTR16, AS_NEAR);
    ir_build_br(f, setup, body->id, &start, 1u);
    loaded = ir_build_load(f, body, IR_U16, AS_NONE, cursor, AS_NEAR, scan->load->u.mem.flags, 2u)->result;
    failed = ir_build_cmp(f, body, IR_CMP_NE, loaded, pattern)->result;
    ir_build_cond_br(f, body, failed, scan->failure, NULL, 0u, step->id, NULL, 0u);
    next = ir_build_ptr_add(f, step, IR_PTR16, AS_NEAR, cursor, IR_VAL_NONE, 2, 1u, IR_MEM_NOWRAP)->result;
    again = ir_build_cmp(f, step, IR_CMP_NE, next, end)->result;
    ir_build_cond_br(f, step, again, body->id, &next, 1u, tail->id, NULL, 0u);
    one = ir_build_const(f, tail, f->values[count].type, 1u)->result;
    odd = ir_build_binary(f, tail, IR_AND, f->values[count].type, count, one)->result;
    odd = ir_build_unary(f, tail, IR_BOOL, IR_I1, odd)->result;
    tail_args[scan->count_index] = one;
    tail_args[scan->cursor_index] = end;
    last_args[0] = end;
    ir_build_cond_br(f, tail, odd, scan->scan->id, tail_args, 2u,
                     scan->exit, last_args, scan->exit_count);
}

static int widen_counted_byte_scans(IrFunc *f)
{
    uint32_t count = f->block_count;
    int changed = 0;

    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < count; ++i) {
        CountedByteScan scan;

        if (!f->dom_valid) {
            ir_func_compute_doms(f);
            ir_func_recompute_uses(f);
        }

        if (match_counted_byte_scan(f, f->blocks[i], &scan)) {
            widen_counted_byte_scan(f, &scan);
            changed = 1;
        }
    }

    return changed;
}

// Fill several parts of the array with the same word before stepping the shared index
static int widen_constant_array_fill(IrFunc *f, const Parser *p, const LoopInfo *loop)
{
    IrValId iv, init, limit, index, word, two;
    IrBlockId body_id, exit_id;
    IrBlock *head, *body, *exit, *pre;
    IrInst *store = NULL, *step, *addr, *base, *guard, *first;
    const Symbol *array;
    int32_t start, end, byte;
    unsigned count, lanes, span, offset;

    if (loop->block_count != 2u ||
        !match_simple_counted_loop(f, loop, 1, 1, &iv, &init, &limit, &body_id, &exit_id) ||
        body_id != loop->latch || !is_const_i16(f, init, &start) || !is_const_i16(f, limit, &end) ||
        start < 0 || end - start < 16 || end > INT16_MAX) {
        return 0;
    }

    pre = f->blocks[loop->preheader];
    head = f->blocks[loop->header];
    body = f->blocks[body_id];
    exit = f->blocks[exit_id];
    guard = f->values[head->last->ops[0]].def_inst;
    step = f->values[body->last->u.br.args.items[0]].def_inst;

    if (exit->pred_count != 1u) {
        return 0;
    }

    for (IrInst *inst = head->first; inst != head->last; inst = inst->next) {
        if (inst != guard && inst->op != IR_CONST && inst->op != IR_SYM_ADDR &&
            inst->op != IR_ZEXT) {
            return 0;
        }
    }

    for (IrInst *inst = body->first; inst != body->last; inst = inst->next) {
        if (inst->op == IR_STORE && !store && inst->u.mem.access_bytes == 1u &&
            !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
            store = inst;
        } else if (inst != step && inst->op != IR_CONST && inst->op != IR_PTR_ADD &&
                   inst->op != IR_SYM_ADDR && inst->op != IR_ZEXT) {
            return 0;
        }
    }

    if (!store || !is_const_i16(f, store->ops[1], &byte)) {
        return 0;
    }

    array = copy_array_index(f, store->ops[0], AS_NEAR, &index);

    if (!array || index != iv || (uint32_t)end > ast_type_width(p, array->type)) {
        return 0;
    }

    count = (unsigned)(end - start);
    lanes = count >= 64u ? 8u : 4u;
    span = (count / (lanes * 2u)) * 2u;
    addr = f->values[store->ops[0]].def_inst;
    base = f->values[addr->ops[0]].def_inst;
    word = const_before_branch(f, pre, IR_U16, (uint16_t)((uint8_t)byte * 257u));
    two = const_before_branch(f, pre, f->values[iv].type, 2);
    fixed_loop_exit_values(f, loop, f->block_count, iv, limit, end);
    guard->u.cmp.pred = IR_CMP_ULT;
    guard->ops[1] = const_before_branch(f, pre, f->values[limit].type, (uint16_t)(start + span));
    step->ops[1] = two;
    store->ops[1] = word;
    store->u.mem.access_bytes = 2u;

    ir_block_remove(body, step);
    ir_block_insert_before(body, body->last, step);

    for (unsigned lane = 1; lane < lanes; ++lane) {
        IrInst *at = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, AS_NEAR);
        IrInst *write = ir_inst_create(f, IR_STORE, IR_VOID, AS_NEAR);

        at->op_count = 2;
        at->ops[0] = addr->ops[0];
        at->ops[1] = addr->ops[1];
        at->u.ptr_add = addr->u.ptr_add;
        at->u.ptr_add.imm_offset = (int32_t)(lane * span);
        at->u.ptr_add.flags |= IR_MEM_NOWRAP;
        ir_block_insert_before(body, step, at);
        f->values[at->result].def_block = body->id;
        write->op_count = 2;
        write->ops[0] = at->result;
        write->ops[1] = word;
        write->u.mem = store->u.mem;
        ir_block_insert_before(body, step, write);
    }

    // The remaining bytes are outside the word loop and stay inside the declared array
    first = exit->first;

    for (offset = start + lanes * span; offset < (unsigned)end;) {
        unsigned width = offset + 1u < (unsigned)end ? 2u : 1u;
        IrInst *at = ir_inst_create(f, IR_SYM_ADDR, IR_PTR16, AS_NEAR);
        IrInst *write = ir_inst_create(f, IR_STORE, IR_VOID, AS_NEAR);

        at->u.sym = base->u.sym;
        at->u.sym.offset = (int32_t)offset;
        ir_block_insert_before(exit, first, at);
        f->values[at->result].def_block = exit->id;
        write->op_count = 2;
        write->ops[0] = at->result;
        write->ops[1] = width == 2u ? word : const_before_branch(f, pre, IR_U8, (uint8_t)byte);
        write->u.mem.access_bytes = (uint8_t)width;
        ir_block_insert_before(exit, first, write);
        offset += width;
    }

    return 1;
}

static int select_counted_byte_copy(IrFunc *f, const Parser *p, const LoopInfo *loop)
{
    IrBlock *header = f->blocks[loop->header];
    IrBlock *body = f->blocks[loop->latch];
    IrInst *test;
    IrInst *load = NULL;
    IrInst *store = NULL;
    IrInst *copy;
    const Symbol *source;
    IrAddrSpace src_as;
    IrValId count, from, to;
    IrValList *back;
    int32_t zero;

    if (loop->block_count != 2u || loop->latch_count != 1u ||
        !header->last || header->last->op != IR_COND_BR ||
        header->last->u.cond_br.true_target != body->id || loop->in_loop[header->last->u.cond_br.false_target] ||
        !body->last || body->last->op != IR_BR || body->last->u.br.target != header->id) {
        return 0;
    }

    test = f->values[header->last->ops[0]].def_inst;

    if (!test || test->block_id != header->id || test->next != header->last ||
        (test->op != IR_BOOL && (test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
                                !is_const_i16(f, test->ops[1], &zero) || zero != 0))) {
        return 0;
    }

    for (const IrInst *inst = header->first; inst != test; inst = inst->next) {
        if (inst->op != IR_CONST || test->op != IR_CMP || inst->result != test->ops[1]) {
            return 0;
        }
    }

    count = test->ops[0];

    for (IrInst *inst = body->first; inst != body->last; inst = inst->next) {
        if (inst->op == IR_LOAD && !load && !store && inst->u.mem.access_bytes == 1u && !inst->u.mem.flags) {
            load = inst;
        } else if (inst->op == IR_STORE && load && !store && inst->ops[1] == load->result &&
                   inst->u.mem.access_bytes == 1u && !inst->u.mem.flags) {
            store = inst;
        } else if (inst->op != IR_CONST && inst->op != IR_SYM_ADDR && inst->op != IR_PTR_ADD &&
                   inst->op != IR_ZEXT && inst->op != IR_ADD && inst->op != IR_SUB) {
            return 0;
        }
    }

    if (!load || !store || f->values[load->result].use_count != 1u ||
        !copy_array_index(f, store->ops[0], AS_NEAR, &to)) {
        return 0;
    }

    src_as = AS_ROM;
    source = copy_array_index(f, load->ops[0], src_as, &from);

    if (!source && f->values[load->ops[0]].addr_space == AS_NEAR) {
        src_as = AS_NEAR;
        source = copy_array_index(f, load->ops[0], src_as, &from);
    }

    if (!source) {
        return 0;
    }

    if (src_as == AS_ROM) {
        unsigned size = ast_type_width(p, source->type);

        if (size < 8u || size > UINT16_MAX) {
            return 0;
        }
    } else {
        const IrInst *offset = f->values[from].def_inst;

        // A loop-invariant displacement leaves the source advancing with its cursor
        if (offset && (offset->op == IR_ADD || offset->op == IR_SUB) &&
            ir_type_bytes(offset->type) == 2u && !loop->in_loop[f->values[offset->ops[1]].def_block]) {
            from = offset->ops[0];
        }
    }

    if (from == count || to == count || !f->values[count].is_param ||
        !f->values[to].is_param || !f->values[from].is_param ||
        f->values[count].def_block != header->id || f->values[to].def_block != header->id ||
        f->values[from].def_block != header->id) {
        return 0;
    }

    back = &body->last->u.br.args;

    if (back->count != header->param_count) {
        return 0;
    }

    // Every loop-carried value must be the count or a cursor advanced once per byte
    for (uint32_t k = 0; k < header->param_count; ++k) {
        IrValId iv = header->params[k];
        const IrInst *step = f->values[back->items[k]].def_inst;
        int32_t amount;

        if ((iv != from && iv != to && iv != count) || f->values[iv].type != IR_U16 ||
            !step || step->op != (iv == count ? IR_SUB : IR_ADD) || step->ops[0] != iv ||
            !is_const_i16(f, step->ops[1], &amount) || amount != 1) {
            return 0;
        }
    }

    copy = ir_inst_create(f, IR_MEMCPY, IR_VOID, AS_NEAR);
    copy->ops[0] = store->ops[0];
    copy->ops[1] = load->ops[0];
    copy->ops[2] = count;
    copy->op_count = 3u;
    copy->u.copy.src_as = src_as;
    copy->u.copy.dst_as = AS_NEAR;
    copy->u.copy.src_bank_symbol = src_as == AS_ROM ? source : NULL;
    ir_block_insert_before(body, store, copy);
    ir_block_remove(body, store);
    ir_block_remove(body, load);

    for (uint32_t k = 0; k < header->param_count; ++k) {
        IrValId iv = header->params[k];
        IrInst *end = ir_inst_create(f, iv == count ? IR_CONST : IR_ADD, IR_U16, AS_NONE);

        if (iv != count) {
            end->ops[0] = iv;
            end->ops[1] = count;
            end->op_count = 2;
        }

        ir_block_insert_before(body, body->last, end);
        f->values[end->result].def_block = body->id;
        back->items[k] = end->result;
    }

    return 1;
}

void ir_delay_join_cursor_steps(IrFunc *f)
{
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];
        IrInst *branch = block->last;
        IrBlock *join;

        if (!block->loop_depth || !branch || branch->op != IR_BR)
            continue;

        join = f->blocks[branch->u.br.target];

        if (join->pred_count != 2u)
            continue;

        for (uint32_t j = 0; j < branch->u.br.args.count; ++j) {
            IrValId next = branch->u.br.args.items[j];
            IrInst *step = f->values[next].def_inst;
            IrBlock *other;
            const IrValList *args;
            IrInst *after;

            if (!step || step->block_id != i || step->op != IR_PTR_ADD ||
                step->type != IR_PTR16 || step->addr_space != AS_NEAR ||
                step->op_count != 1u || step->u.ptr_add.imm_offset != 2 ||
                f->values[next].use_count != 1u)
                continue;

            other = f->blocks[join->preds[join->preds[0] == i ? 1u : 0u]];
            args = get_edge_args(other, join->id);

            if (!args || j >= args->count || args->items[j] != step->ops[0])
                continue;

            for (after = step->next; after != branch; after = after->next) {
                if (after->op == IR_STORE && after->ops[0] == step->ops[0] &&
                    after->u.mem.access_bytes == 2u) {
                    // The store can still use the old cursor before the two paths rejoin
                    ir_block_remove(block, step);
                    ir_block_insert_before(block, branch, step);
                    break;
                }
            }
        }
    }
}

static void delay_cursor_steps(IrFunc *f, const IrBlock *head, IrBlock *latch, const IrValList *back)
{
    uint32_t pi;

    // Keep the old address in its register through the last access before advancing it
    for (pi = 0; pi < head->param_count; ++pi) {
        IrValId updated = back->items[pi];
        IrInst *step = f->values[updated].def_inst;

        if (step && step->block_id == latch->id && step->op == IR_PTR_ADD &&
            step->ops[0] == head->params[pi] && f->values[updated].use_count == 1u) {
            ir_block_remove(latch, step);
            ir_block_insert_before(latch, latch->last, step);
        }
    }
}

// A word counter observed only after the scan equals its initial value plus or minus the byte offset
static int stream_exit_counter(const IrFunc *f, const LoopInfo *loop, IrValId v, IrValId updated)
{
    const IrInst *step = f->values[updated].def_inst;
    int32_t increment;

    if (!step || step->block_id != loop->latch || (step->op != IR_ADD && step->op != IR_SUB) ||
        step->ops[0] != v || !is_const_i16(f, step->ops[1], &increment) || increment != 1 ||
        f->values[updated].use_count != 1u || f->values[v].use_count < 2u) {
        return 0;
    }

    for (uint32_t i = 0; i < loop->block_count; ++i) {
        const IrBlock *b = f->blocks[loop->blocks[i]];

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            if (inst != step && ir_inst_uses_value(inst, v)) {
                return 0;
            }
        }
    }

    return 1;
}

// A unit-stride near pointer and an exit-only word count advance modulo the same 16 bits
static int derive_exit_count_from_cursor(IrFunc *f, const LoopInfo *loop)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrBlock *pre, *exit;
    IrValList *enter, *back;
    IrValId counter = IR_VAL_NONE, cursor = IR_VAL_NONE, base = IR_VAL_NONE;
    IrInst *first;
    IrValId start, finish, result;
    int reverse_cursor = 0;
    int subtract_count = 0;
    int32_t initial;
    uint32_t position = 0;
    IrType type;

    if (loop->block_count != 2u || loop->latch_count != 1u ||
        head->pred_count != 2u || head->last->op != IR_COND_BR ||
        latch->last->op != IR_BR || latch->last->u.br.target != head->id ||
        head->last->u.cond_br.true_target != latch->id) {
        return 0;
    }

    exit = f->blocks[head->last->u.cond_br.false_target];
    pre = f->blocks[head->preds[head->preds[0] == latch->id ? 1 : 0]];
    enter = get_edge_args(pre, head->id);
    back = &latch->last->u.br.args;

    if (!enter || pre->last->op != IR_BR || pre->last->u.br.target != head->id ||
        exit == head || exit == latch || exit->pred_count != 1u) {
        return 0;
    }

    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < head->param_count; ++i) {
        IrValId current = head->params[i];
        IrValId next = back->items[i];
        const IrInst *advance = f->values[next].def_inst;

        if (f->values[current].type == IR_PTR24) {
            return 0;
        }

        if (!advance || advance->block_id != latch->id || advance->ops[0] != current ||
            f->values[next].use_count != 1u) {
            continue;
        }

        if (f->values[current].type == IR_PTR16 && advance->op == IR_PTR_ADD &&
            advance->op_count == 1u && (advance->u.ptr_add.imm_offset == 1 || advance->u.ptr_add.imm_offset == -1) &&
            cursor == IR_VAL_NONE) {
            cursor = current;
            base = enter->items[i];
            reverse_cursor = advance->u.ptr_add.imm_offset < 0;
        } else if ((f->values[current].type == IR_I16 || f->values[current].type == IR_U16) &&
                   stream_exit_counter(f, loop, current, next)) {
            counter = current;
            position = i;
            subtract_count = advance->op == IR_SUB;
        }
    }

    if (counter == IR_VAL_NONE || cursor == IR_VAL_NONE ||
        !val_defined_outside_loop(f, base, loop->in_loop)) {
        return 0;
    }

    type = f->values[counter].type;
    // Finish the count at its first use so preceding byte stores keep their native width
    first = exit->first;

    while (first != exit->last && !ir_inst_uses_value(first, counter)) {
        first = first->next;
    }

    start = insert_count_op(f, exit, first, IR_PTR_TO_INT, IR_U16, base, IR_VAL_NONE);
    finish = insert_count_op(f, exit, first, IR_PTR_TO_INT, IR_U16, cursor, IR_VAL_NONE);

    if (reverse_cursor) {
        result = insert_count_op(f, exit, first, IR_SUB, IR_U16, start, finish);
    } else {
        result = insert_count_op(f, exit, first, IR_SUB, IR_U16, finish, start);
    }

    if (type != IR_U16) {
        result = insert_count_op(f, exit, first, IR_ZEXT, type, result, IR_VAL_NONE);
    }

    if (subtract_count || !is_const_i16(f, enter->items[position], &initial) || initial != 0) {
        result = insert_count_op(f, exit, first, subtract_count ? IR_SUB : IR_ADD, type, enter->items[position], result);
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        if (!loop->in_loop[i]) {
            ir_block_replace_uses(f->blocks[i], counter, result);
        }
    }

    back->items[position] = enter->items[position];
    delay_cursor_steps(f, head, latch, back);
    return 1;
}

static void replace_stream_exit_counter(IrFunc *f, const LoopInfo *loop, IrValId v, IrValId initial,
                                        IrValId index, IrOp op)
{
    IrType type = f->values[v].type;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst;

        if (loop->in_loop[bi]) {
            continue;
        }

        for (inst = block->first; inst; inst = inst->next) {
            if (ir_inst_uses_value(inst, v)) {
                IrValId offset = index;
                IrValId value;

                if (f->values[index].type != type) {
                    offset = insert_count_op(f, block, inst, IR_ZEXT, type, index, IR_VAL_NONE);
                }

                value = insert_count_op(f, block, inst, op, type, initial, offset);
                ir_block_replace_uses(block, v, value);
                break;
            }
        }
    }
}

// A header-tested word countdown reaches zero within 65,535 iterations
static int bounded_stream_count(const IrFunc *f, const LoopInfo *loop, const IrValList *back)
{
    const IrBlock *head = f->blocks[loop->header];
    const IrInst *guard;
    int32_t zero;

    if (head->last->op != IR_COND_BR || !loop->in_loop[head->last->u.cond_br.true_target] ||
        loop->in_loop[head->last->u.cond_br.false_target]) {
        return -1;
    }

    guard = f->values[head->last->ops[0]].def_inst;

    if (!guard || guard->block_id != head->id ||
        (guard->op != IR_BOOL && !(guard->op == IR_CMP && guard->u.cmp.pred == IR_CMP_NE &&
                                   is_const_i16(f, guard->ops[1], &zero) && zero == 0))) {
        return -1;
    }

    for (uint32_t i = 0; i < head->param_count; ++i) {
        IrValId count = head->params[i];
        const IrInst *step = f->values[back->items[i]].def_inst;
        int32_t one;

        if (count == guard->ops[0] && (f->values[count].type == IR_U16 || f->values[count].type == IR_I16) &&
            step && step->op == IR_SUB && step->ops[0] == count &&
            is_const_i16(f, step->ops[1], &one) && one == 1) {
            return (int)i;
        }
    }

    return -1;
}

static void replace_stream_exit_address(IrFunc *f, IrBlock *block, IrValId cursor,
                                        IrValId base, IrValId index)
{
    for (IrInst *inst = block->first; inst; inst = inst->next) {
        if (ir_inst_uses_value(inst, cursor)) {
            IrInst *address = ir_build_ptr_add(f, block, IR_PTR24, f->values[cursor].addr_space,
                                               base, index, 0, 1u, 0);

            // Replacing uses before inserting the address keeps its base intact
            ir_block_remove(block, address);
            ir_block_replace_uses(block, cursor, address->result);
            ir_block_insert_before(block, inst, address);
            return;
        }
    }
}

// The remaining count also indexes each descending byte stream from its initial pointer minus the count
static int index_descending_far_streams(IrFunc *f, const LoopInfo *loop, IrBlock *pre,
                                        const IrValList *incoming, IrValList *back, unsigned count_position)
{
    IrBlock *head = f->blocks[loop->header];
    IrBlock *latch = f->blocks[loop->latch];
    IrInst *first = latch->first;
    IrValId count = head->params[count_position];
    IrValId initial = incoming->items[count_position];
    IrValId adjustment = IR_VAL_NONE;

    if (loop->block_count != 2u || f->values[count].type != IR_U16) {
        return 0;
    }

    for (uint32_t pi = 0; pi < head->param_count; ++pi) {
        IrValId cursor = head->params[pi];
        IrValId updated = back->items[pi];
        const IrInst *step = f->values[updated].def_inst;
        IrAddrSpace as = f->values[cursor].addr_space;
        uint32_t accesses = 0;
        IrInst *base;
        IrInst *address;

        if (f->values[cursor].type != IR_PTR24 || !step || step->op != IR_PTR_ADD ||
            step->op_count != 1u || step->ops[0] != cursor || step->u.ptr_add.imm_offset != -1 ||
            f->values[updated].use_count != 1u) {
            continue;
        }

        for (const IrInst *u = first; u; u = u->next) {
            if ((u->op == IR_LOAD || u->op == IR_STORE) && u->ops[0] == cursor && u->u.mem.access_bytes == 1u) {
                ++accesses;
            }
        }

        if (!accesses || accesses + 1u != f->values[cursor].use_count) {
            continue;
        }

        if (adjustment == IR_VAL_NONE) {
            IrValId wide_count = insert_count_op(f, pre, pre->last, IR_ZEXT, IR_U32, initial, IR_VAL_NONE);

            adjustment = insert_count_op(f, pre, pre->last, IR_NEG, IR_U32, wide_count, IR_VAL_NONE);
        }

        base = ir_build_ptr_add(f, pre, IR_PTR24, as, incoming->items[pi], adjustment, 0, 1u, 0);
        ir_block_remove(pre, base);
        ir_block_insert_before(pre, pre->last, base);
        address = ir_build_ptr_add(f, latch, IR_PTR24, as, base->result, count, 0, 1u, 0);
        ir_block_remove(latch, address);
        ir_block_insert_before(latch, first, address);

        for (IrInst *u = first; u; u = u->next) {
            if ((u->op == IR_LOAD || u->op == IR_STORE) && u->ops[0] == cursor) {
                u->ops[0] = address->result;
            }
        }

        back->items[pi] = incoming->items[pi];
    }

    if (adjustment == IR_VAL_NONE) {
        return 0;
    }

    // This two-block loop runs the full count, so its final counters need no updates inside it
    for (uint32_t pi = 0; pi < head->param_count; ++pi) {
        IrValId value = head->params[pi];
        IrValId updated = back->items[pi];

        if (f->values[value].type == IR_U16 && stream_exit_counter(f, loop, value, updated)) {
            replace_stream_exit_counter(f, loop, value, incoming->items[pi], initial, f->values[updated].def_inst->op);
            back->items[pi] = incoming->items[pi];
        }
    }

    return 1;
}

// Share a word offset between far byte cursors or reuse a running byte count
static int index_far_streams(IrFunc *f, const LoopInfo *lp, int bounded_only)
{
    IrBlock *head = f->blocks[lp->header];
    IrBlock *latch;
    IrBlock *pre;
    IrValList *incoming;
    IrValList *back;
    IrBlock *wrap = NULL;
    IrBlock *address_block;
    IrInst *original_first;
    IrInst *hot = NULL;
    IrValId index = IR_VAL_NONE;
    IrValId next = IR_VAL_NONE;
    IrValId zero;
    int bounded;
    uint32_t param_count = head->param_count;
    uint32_t selected = 0;
    uint32_t counters = 0;
    uint32_t lookahead = 0;
    uint32_t exit_uses = 0;
    uint32_t original_blocks = f->block_count;
    int access_outside_latch = 0;
    uint32_t shadow_position[32];
    IrValId shadow_base[32];
    uint32_t count = 0;
    uint32_t pi;
    uint32_t bi;

    if (lp->latch_count != 1u || head->pred_count != 2u ||
        !head->param_count || head->param_count > 32u) {
        return 0;
    }

    pre = f->blocks[head->preds[head->preds[0] == lp->latch ? 1 : 0]];
    latch = f->blocks[lp->latch];
    incoming = get_edge_args(pre, head->id);
    back = get_edge_args(latch, head->id);

    if (!incoming || !back || !latch->last || latch->last->op != IR_BR) {
        return 0;
    }

    bounded = bounded_stream_count(f, lp, back);

    if (bounded_only && bounded < 0) {
        return 0;
    }

    ir_func_recompute_uses(f);

    if (bounded >= 0 && index_descending_far_streams(f, lp, pre, incoming, back, (unsigned)bounded)) {
        return 1;
    }

    for (pi = 0; pi < head->param_count; ++pi) {
        IrValId cursor = head->params[pi];
        IrValId updated = back->items[pi];
        const IrInst *step = f->values[updated].def_inst;
        IrType type = f->values[cursor].type;
        uint32_t access_count = 0;
        uint32_t next_accesses = 0;
        uint32_t after_count = 0;
        int head_access = 0;
        int32_t start, increment;

        if ((type == IR_I16 || type == IR_U16) && step && step->op == IR_ADD &&
            step->ops[0] == cursor && is_const_i16(f, incoming->items[pi], &start) && !start &&
            is_const_i16(f, step->ops[1], &increment) && increment == 1) {
            index = cursor;
            next = updated;
            continue;
        }

        if ((type == IR_I16 || type == IR_U16) && stream_exit_counter(f, lp, cursor, updated)) {
            counters |= 1u << pi;
            continue;
        }

        if (type != IR_PTR24 ||
            !step || step->op != IR_PTR_ADD || step->op_count != 1u || step->ops[0] != cursor ||
            step->u.ptr_add.imm_offset != 1) {
            continue;
        }

        for (bi = 0; bi < f->block_count; ++bi) {
            const IrInst *inst;

            for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
                if (!lp->in_loop[bi]) {
                    if (ir_inst_uses_value(inst, cursor)) {
                        ++after_count;
                    }

                    continue;
                }

                if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                    inst->ops[0] == cursor && inst->u.mem.access_bytes == 1u) {
                    ++access_count;
                    head_access |= bi != latch->id;
                }

                if (bi == latch->id && (inst->op == IR_LOAD || inst->op == IR_STORE) &&
                    inst->ops[0] == updated && inst->u.mem.access_bytes == 1u) {
                    ++next_accesses;
                }
            }
        }

        // Rebuild the full pointer only where the finished loop observes it
        if ((access_count || next_accesses) && f->values[cursor].use_count == access_count + after_count + 1u &&
            f->values[updated].use_count == next_accesses + 1u) {
            if (next_accesses) {
                lookahead |= 1u << pi;
            }

            if (after_count) {
                exit_uses |= 1u << pi;
            }

            access_outside_latch |= head_access;
            selected |= 1u << pi;
            ++count;
        }
    }

    delay_cursor_steps(f, head, latch, back);

    if (!count) {
        if (bounded >= 0 && lp->block_count == 2u && head != latch) {
            IrValId next_count = back->items[bounded];
            IrInst *decrement = f->values[next_count].def_inst;

            // Advance both pointers first so the final decrement sets the branch flags
            if (decrement->block_id == latch->id && f->values[next_count].use_count == 1u) {
                ir_block_remove(latch, decrement);
                ir_block_insert_before(latch, latch->last, decrement);
            }

            // The count reaches zero, so each exit-only counter advanced exactly the initial count
            for (pi = 0; pi < param_count; ++pi) {
                IrValId current = head->params[pi];
                IrValId updated = back->items[pi];
                IrType type = f->values[current].type;

                if ((type == IR_I16 || type == IR_U16) && stream_exit_counter(f, lp, current, updated)) {
                    IrOp op = f->values[updated].def_inst->op;

                    replace_stream_exit_counter(f, lp, current, incoming->items[pi], incoming->items[bounded], op);
                    back->items[pi] = incoming->items[pi];
                    return 1;
                }
            }
        }

        return 0;
    }

    if (next != IR_VAL_NONE && f->values[next].def_block == latch->id &&
        f->values[next].use_count == 1u) {
        IrInst *increment = f->values[next].def_inst;

        ir_block_remove(latch, increment);
        ir_block_insert_before(latch, latch->last, increment);
    }

    if (index == IR_VAL_NONE) {
        IrValId one = const_before_branch(f, pre, IR_U16, 1);

        zero = const_before_branch(f, pre, IR_U16, 0);
        index = ir_block_add_param(f, head, IR_U16, AS_NONE);
        next = insert_count_op(f, latch, latch->last, IR_ADD, IR_U16, index, one);
        ir_vallist_push(f, incoming, zero);
        ir_vallist_push(f, back, next);
    } else {
        zero = const_before_branch(f, pre, f->values[index].type, 0);
    }

    for (pi = 0; pi < param_count; ++pi) {
        if (counters & (1u << pi)) {
            IrOp op = f->values[back->items[pi]].def_inst->op;

            replace_stream_exit_counter(f, lp, head->params[pi], incoming->items[pi], index, op);
            back->items[pi] = incoming->items[pi];
        }
    }

    // Absorb a read of the advanced pointer using a second base one byte ahead of the first
    for (pi = 0; pi < param_count; ++pi) {
        if (lookahead & (1u << pi)) {
            IrAddrSpace as = f->values[head->params[pi]].addr_space;
            IrInst *base = ir_build_ptr_add(f, pre, IR_PTR24, as, incoming->items[pi], IR_VAL_NONE, 1, 1, 0);

            ir_block_remove(pre, base);
            ir_block_insert_before(pre, pre->last, base);
            shadow_base[pi] = base->result;

            if (bounded < 0) {
                shadow_position[pi] = head->param_count;
                shadow_base[pi] = ir_block_add_param(f, head, IR_PTR24, as);
                ir_vallist_push(f, incoming, base->result);
                ir_vallist_push(f, back, shadow_base[pi]);
            }
        }
    }

    if (bounded < 0) {
        IrValId test;

        ir_block_remove(latch, latch->last);
        test = ir_build_cmp(f, latch, IR_CMP_NE, next, zero)->result;
        wrap = ir_func_add_block(f, "stream_bank");
        hot = ir_build_cond_br(f, latch, test, head->id, back->items, back->count, wrap->id, NULL, 0);
    } else if (f->values[head->params[bounded]].use_count == 2u &&
               f->values[back->items[bounded]].use_count == 1u &&
               f->values[index].type == f->values[head->params[bounded]].type &&
               f->values[head->last->ops[0]].use_count == 1u) {
        IrInst *guard = f->values[head->last->ops[0]].def_inst;

        guard->op = IR_CMP;
        guard->u.cmp.pred = IR_CMP_NE;
        guard->ops[0] = index;
        guard->ops[1] = incoming->items[bounded];
        guard->op_count = 2u;
        back->items[bounded] = incoming->items[bounded];
    }

    address_block = wrap || access_outside_latch || exit_uses ? head : latch;
    original_first = address_block->first;

    if (f->values[index].type == IR_I16) {
        IrInst *word = ir_build_cast(f, address_block, IR_ZEXT, IR_U16, AS_NONE, index);

        ir_block_remove(address_block, word);
        ir_block_insert_before(address_block, original_first, word);
        index = word->result;
    }

    for (pi = 0; pi < param_count; ++pi) {
        IrValId cursor = head->params[pi];
        IrAddrSpace as = f->values[cursor].addr_space;
        IrInst *address;
        IrInst *ahead = NULL;
        IrValId updated = back->items[pi];

        if (!(selected & (1u << pi))) {
            continue;
        }

        address = ir_build_ptr_add(f, address_block, IR_PTR24, as, wrap ? cursor : incoming->items[pi], index, 0, 1u, 0);
        ir_block_remove(address_block, address);
        ir_block_insert_before(address_block, original_first, address);

        if (lookahead & (1u << pi)) {
            ahead = ir_build_ptr_add(f, address_block, IR_PTR24, as, shadow_base[pi], index, 0, 1, 0);
            ir_block_remove(address_block, ahead);
            ir_block_insert_before(address_block, original_first, ahead);

            if (wrap) {
                back->items[shadow_position[pi]] =
                    ir_build_ptr_add(f, wrap, IR_PTR24, as, shadow_base[pi], IR_VAL_NONE, 65536, 1, 0)->result;
            }
        }

        for (bi = 0; bi < original_blocks; ++bi) {
            IrBlock *block = f->blocks[bi];
            IrInst *inst;

            if (!lp->in_loop[bi]) {
                if (exit_uses & (1u << pi)) {
                    replace_stream_exit_address(f, block, cursor, wrap ? cursor : incoming->items[pi], index);
                }

                continue;
            }

            for (inst = block->first; inst; inst = inst->next) {
                if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == cursor) {
                    inst->ops[0] = address->result;
                } else if (ahead && (inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == updated) {
                    inst->ops[0] = ahead->result;
                }
            }
        }

        if (wrap) {
            hot->u.cond_br.true_args.items[pi] = cursor;
            back->items[pi] = ir_build_ptr_add(f, wrap, IR_PTR24, as, cursor, IR_VAL_NONE, 65536, 1u, 0)->result;
        } else {
            back->items[pi] = incoming->items[pi];
        }
    }

    if (wrap) {
        ir_build_br(f, wrap, head->id, back->items, back->count);
        f->cfg_valid = 0;
        f->dom_valid = 0;
    }

    return 1;
}

static IrValId full_pointer_value(const IrFunc *f, IrValId value)
{
    const IrInst *cast = f->values[value].def_inst;

    if (cast && cast->op == IR_PTR_TO_INT &&
        ir_type_bits(cast->type) >= ir_type_bits(f->values[cast->ops[0]].type)) {
        return cast->ops[0];
    }

    return value;
}

static IrValId constant_pointer_base(const IrFunc *f, IrValId value, int32_t *offset)
{
    const IrInst *add = f->values[value].def_inst;

    if (add && add->op == IR_PTR_ADD && add->op_count == 1u) {
        *offset = add->u.ptr_add.imm_offset;
        return add->ops[0];
    }

    *offset = 0;
    return value;
}

static int unroll_short_pointer_fill(IrFunc *f, IrBlock *pre, IrBlock *body)
{
    IrInst *store = body->first;
    IrInst *indexed = NULL;
    IrInst *branch = body->last;
    IrInst *step;
    IrInst *test;
    IrValId first, end, cursor;
    int32_t start_offset, end_offset;
    int32_t stride;
    int64_t distance;

    if (body->param_count != 1u || branch->u.cond_br.true_args.count != 1u ||
        branch->u.cond_br.false_args.count != 0u ||
        (body->inst_count != 4u && body->inst_count != 5u)) {
        return 0;
    }

    cursor = body->params[0];
    if (body->inst_count == 5u) {
        indexed = store;
        store = indexed->next;

        if (indexed->op != IR_PTR_ADD || indexed->type != IR_PTR16 ||
            indexed->op_count != 2u || indexed->ops[0] != cursor ||
            f->values[indexed->ops[1]].def_block == body->id) {
            return 0;
        }
    }

    if (store->op != IR_STORE || store->u.mem.access_bytes != 2u ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    step = store->next;
    test = step->next;

    if (pre->last->u.br.args.count != 1u || store->ops[0] != (indexed ? indexed->result : cursor) ||
        f->values[store->ops[1]].def_block == body->id || step->op != IR_PTR_ADD ||
        step->type != IR_PTR16 || step->op_count != 1u || step->ops[0] != cursor ||
        test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
        test->ops[0] != step->result || branch->ops[0] != test->result ||
        branch->u.cond_br.true_args.items[0] != step->result) {
        return 0;
    }

    first = pre->last->u.br.args.items[0];
    end = test->ops[1];

    if (constant_pointer_base(f, first, &start_offset) != constant_pointer_base(f, end, &end_offset)) {
        return 0;
    }

    distance = (int64_t)end_offset - start_offset;
    stride = step->u.ptr_add.imm_offset;
    ir_func_recompute_uses(f);

    if (stride < 2 || (stride != 2 && distance > 3 * (int64_t)stride) ||
        distance < 2 * (int64_t)stride || distance > 5 * (int64_t)stride ||
        distance > INT16_MAX || distance % stride || f->values[cursor].use_count != 2u ||
        (indexed && f->values[indexed->result].use_count != 1u) ||
        f->values[step->result].use_count != 2u || f->values[test->result].use_count != 1u) {
        return 0;
    }

    ir_block_remove(pre, pre->last);

    if (indexed) {
        first = ir_build_ptr_add(f, pre, IR_PTR16, indexed->addr_space, first, indexed->ops[1],
                                 indexed->u.ptr_add.imm_offset, indexed->u.ptr_add.scale,
                                 indexed->u.ptr_add.flags)->result;
    }

    for (int32_t offset = 0; offset < distance; offset += stride) {
        IrValId dest = first;

        // Keep the same wrapping near addition for each address
        if (offset) {
            dest = ir_build_ptr_add(f, pre, IR_PTR16, f->values[first].addr_space, first, IR_VAL_NONE,
                                    offset, 1u, 0)->result;
        }

        ir_build_store(f, pre, dest, store->ops[1], store->addr_space, store->u.mem.flags, 2u);
    }

    ir_build_br(f, pre, branch->u.cond_br.false_target, NULL, 0u);
    return 1;
}

static int flatten_short_rectangular_fill(IrFunc *f, IrBlock *pre, IrBlock *body)
{
    IrInst *address = body->first;
    IrInst *branch = body->last;
    IrInst *test = branch->prev;
    IrInst *increment = test->prev;
    IrValId column, base, value, cursor, end, next, repeat;
    IrBlock *fill;
    int32_t zero, columns, one;
    uint32_t stores = 0;
    uint32_t flags;
    IrAddrSpace space;

    if (body->param_count != 1u || (body->inst_count != 7u && body->inst_count != 9u) ||
        pre->last->u.br.args.count != 1u || branch->u.cond_br.true_args.count != 1u ||
        branch->u.cond_br.false_args.count != 0u ||
        !is_const_i16(f, pre->last->u.br.args.items[0], &zero) || zero != 0) {
        return 0;
    }

    column = body->params[0];
    if (address->op != IR_PTR_ADD || address->type != IR_PTR16 ||
        address->op_count != 2u || address->ops[1] != column ||
        address->u.ptr_add.scale != 2u || address->u.ptr_add.imm_offset != 0 ||
        increment->op != IR_ADD || increment->ops[0] != column ||
        !is_const_i16(f, increment->ops[1], &one) || one != 1 ||
        test->op != IR_CMP || test->u.cmp.pred != IR_CMP_ULT ||
        test->ops[0] != increment->result || branch->ops[0] != test->result ||
        branch->u.cond_br.true_args.items[0] != increment->result ||
        !is_const_i16(f, test->ops[1], &columns) || columns < 2 || columns > 5 ||
        address->next->op != IR_STORE) {
        return 0;
    }

    base = address->ops[0];
    value = address->next->ops[1];
    flags = address->next->u.mem.flags;
    space = address->next->addr_space;
    if (f->values[base].def_block == body->id || f->values[value].def_block == body->id ||
        (flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    ir_func_recompute_uses(f);
    if (f->values[column].use_count != 2u || f->values[increment->result].use_count != 2u ||
        f->values[test->result].use_count != 1u) {
        return 0;
    }

    for (IrInst *scan = address; scan != increment; scan = scan->next->next) {
        IrInst *store = scan->next;

        if (store == increment || store->op != IR_STORE || store->ops[0] != scan->result ||
            store->ops[1] != value || store->u.mem.access_bytes != 2u ||
            store->u.mem.flags != flags || store->addr_space != space ||
            (stores && (scan->op != IR_PTR_ADD || scan->type != IR_PTR16 ||
                        scan->op_count != 1u || scan->ops[0] != address->result ||
                        scan->addr_space != address->addr_space ||
                        scan->u.ptr_add.imm_offset != (int32_t)(stores * 2u) * columns ||
                        f->values[scan->result].use_count != 1u))) {
            return 0;
        }

        ++stores;
    }

    if (f->values[address->result].use_count != stores) {
        return 0;
    }

    // All stores write the same word to distinct offsets, so row order is equivalent
    fill = ir_func_add_block(f, "rectangular_fill");
    cursor = ir_block_add_param(f, fill, IR_PTR16, address->addr_space);
    ir_block_remove(pre, pre->last);
    end = ir_build_ptr_add(f, pre, IR_PTR16, address->addr_space, base, IR_VAL_NONE,
                           (int32_t)(stores * 2u) * columns, 1u, 0)->result;
    ir_build_br(f, pre, fill->id, &base, 1u);
    ir_build_store(f, fill, cursor, value, space, flags, 2u);
    next = ir_build_ptr_add(f, fill, IR_PTR16, address->addr_space, cursor, IR_VAL_NONE, 2, 1u, 0)->result;
    repeat = ir_build_cmp(f, fill, IR_CMP_NE, next, end)->result;
    ir_build_cond_br(f, fill, repeat, fill->id, &next, 1u, branch->u.cond_br.false_target, NULL, 0u);
    return 1;
}

static const IrInst *short_byte_copy_base(const IrFunc *f, const IrInst *address, IrValId index,
                                          int32_t bytes)
{
    const IrInst *base;

    if (address->op != IR_PTR_ADD || address->type != IR_PTR16 || address->op_count != 2u ||
        address->ops[1] != index || address->u.ptr_add.scale != 1u ||
        address->u.ptr_add.imm_offset < 0 ||
        (address->addr_space != AS_NEAR && address->addr_space != AS_LORAM)) {
        return NULL;
    }

    base = f->values[address->ops[0]].def_inst;
    if (!base || base->op != IR_SYM_ADDR || !base->u.sym.sym || base->u.sym.offset != 0 ||
        (uint64_t)address->u.ptr_add.imm_offset + bytes > ast_type_width(f->parser, base->u.sym.sym->type)) {
        return NULL;
    }

    return base;
}

static int select_fixed_byte_copy(IrFunc *f, IrBlock *pre, IrBlock *body)
{
    IrInst *branch = body->last;
    const IrInst *src_addr, *dst_addr, *source, *dest, *step, *test;
    const IrInst *load = NULL, *store = NULL;
    IrValId index;
    int32_t start, increment, bytes;

    if (!f->parser || f->parser->no_copy_selection || body->param_count != 1u ||
        pre->last->u.br.args.count != 1u || branch->u.cond_br.true_args.count != 1u ||
        branch->u.cond_br.false_args.count != 0u ||
        !is_const_i16(f, pre->last->u.br.args.items[0], &start) || start != 0) {
        return 0;
    }

    index = body->params[0];
    step = f->values[branch->u.cond_br.true_args.items[0]].def_inst;
    test = f->values[branch->ops[0]].def_inst;

    if (!step || step->block_id != body->id || step->op != IR_ADD || step->ops[0] != index ||
        !is_const_i16(f, step->ops[1], &increment) || increment != 1 ||
        !test || test->block_id != body->id || test->op != IR_CMP ||
        test->u.cmp.pred != IR_CMP_ULT || test->ops[0] != step->result ||
        !is_const_i16(f, test->ops[1], &bytes) || bytes < 6 ||
        (bytes <= 16 && (bytes & 1))) {
        return 0;
    }

    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst->op == IR_LOAD && !load && !store) {
            load = inst;
        } else if (inst->op == IR_STORE && load && !store) {
            store = inst;
        }
    }

    if (!load || !store || store->ops[1] != load->result ||
        load->u.mem.access_bytes != 1u || store->u.mem.access_bytes != 1u ||
        ((load->u.mem.flags | store->u.mem.flags) & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    src_addr = f->values[load->ops[0]].def_inst;
    dst_addr = f->values[store->ops[0]].def_inst;

    if (!src_addr || !dst_addr || src_addr->block_id != body->id || dst_addr->block_id != body->id) {
        return 0;
    }

    source = short_byte_copy_base(f, src_addr, index, bytes);
    dest = short_byte_copy_base(f, dst_addr, index, bytes);

    if (!source || !dest || source->u.sym.sym == dest->u.sym.sym ||
        source->block_id == body->id || dest->block_id == body->id) {
        return 0;
    }

    ir_func_recompute_uses(f);

    if (f->values[index].use_count != 3u || f->values[src_addr->result].use_count != 1u ||
        f->values[dst_addr->result].use_count != 1u || f->values[load->result].use_count != 1u ||
        f->values[step->result].use_count != 2u || f->values[test->result].use_count != 1u) {
        return 0;
    }

    // The increment and bound constants may be inside the loop after CFG cleanup
    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst == src_addr || inst == dst_addr || inst == load || inst == store ||
            inst == step || inst == test) {
            continue;
        }

        if (inst->op != IR_CONST || f->values[inst->result].use_count != 1u ||
            (inst->result != step->ops[1] && inst->result != test->ops[1])) {
            return 0;
        }
    }

    if (bytes > 16) {
        IrInst *copy;
        IrValId from, to;

        if (src_addr->addr_space != AS_NEAR || dst_addr->addr_space != AS_NEAR ||
            load->u.mem.flags & ~(unsigned)IR_MEM_NOWRAP ||
            store->u.mem.flags & ~(unsigned)IR_MEM_NOWRAP) {
            return 0;
        }

        ir_block_remove(pre, pre->last);
        from = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, source->result,
                                IR_VAL_NONE, src_addr->u.ptr_add.imm_offset, 1u, IR_MEM_NOWRAP)->result;
        to = ir_build_ptr_add(f, pre, IR_PTR16, AS_NEAR, dest->result,
                              IR_VAL_NONE, dst_addr->u.ptr_add.imm_offset, 1u, IR_MEM_NOWRAP)->result;
        copy = ir_inst_create(f, IR_MEMCPY, IR_VOID, AS_NEAR);
        copy->ops[0] = to;
        copy->ops[1] = from;
        copy->op_count = 2u;
        copy->u.copy.size_bytes = (uint32_t)bytes;
        copy->u.copy.dst_as = AS_NEAR;
        copy->u.copy.src_as = AS_NEAR;
        ir_block_append(pre, copy);
        ir_build_br(f, pre, branch->u.cond_br.false_target, NULL, 0u);
        return 1;
    }

    // The two complete spans fit in distinct objects, so each pair can travel as a word
    ir_block_remove(pre, pre->last);
    for (int32_t i = 0; i < bytes; i += 2) {
        IrValId from = ir_build_ptr_add(f, pre, IR_PTR16, src_addr->addr_space, source->result,
                                       IR_VAL_NONE, src_addr->u.ptr_add.imm_offset + i, 1u, IR_MEM_NOWRAP)->result;
        IrValId to = ir_build_ptr_add(f, pre, IR_PTR16, dst_addr->addr_space, dest->result,
                                     IR_VAL_NONE, dst_addr->u.ptr_add.imm_offset + i, 1u, IR_MEM_NOWRAP)->result;
        IrValId word = ir_build_load(f, pre, IR_U16, AS_NONE, from, load->addr_space, load->u.mem.flags, 2u)->result;

        ir_build_store(f, pre, to, word, store->addr_space, store->u.mem.flags, 2u);
    }

    ir_build_br(f, pre, branch->u.cond_br.false_target, NULL, 0u);
    return 1;
}

static unsigned short_read_count(const IrFunc *f, const IrBlock *body, const IrValList *enter)
{
    const IrInst *branch = body->last;
    const IrInst *test = f->values[branch->ops[0]].def_inst;
    const IrValList *back = &branch->u.cond_br.true_args;
    unsigned i;

    if (!test || test->op != IR_CMP) {
        return 0;
    }

    for (i = 0; i < body->param_count; ++i) {
        IrValId next = back->items[i];
        IrValId iv = body->params[i];
        IrValId bound;
        const IrInst *step = f->values[next].def_inst;
        int32_t start, stop, stride;
        uint32_t mask;
        unsigned trip;
        int reversed;

        if (!step || step->block_id != body->id || !step->op_count || step->ops[0] != iv) {
            continue;
        }

        reversed = full_pointer_value(f, test->ops[0]) != next;

        if (reversed && full_pointer_value(f, test->ops[1]) != next) {
            continue;
        }

        bound = full_pointer_value(f, test->ops[reversed ? 0 : 1]);

        if (step->op == IR_PTR_ADD && step->op_count == 1u && step->type == IR_PTR24 &&
            f->values[bound].type == IR_PTR24) {
            if ((test->u.cmp.pred != IR_CMP_NE && test->u.cmp.pred != IR_CMP_EQ) ||
                constant_pointer_base(f, enter->items[i], &start) != constant_pointer_base(f, bound, &stop)) {
                continue;
            }

            mask = 0xFFFFFFu;
            stride = step->u.ptr_add.imm_offset;
        } else if ((step->op == IR_ADD || step->op == IR_SUB) && step->type == IR_U16 &&
                   is_const_i16(f, enter->items[i], &start) && is_const_i16(f, bound, &stop) &&
                   is_const_i16(f, step->ops[1], &stride)) {
            mask = UINT16_MAX;

            if (step->op == IR_SUB) {
                stride = -stride;
            }
        } else {
            continue;
        }

        // Find the first failed backedge test using the target's wrapping arithmetic
        for (trip = 1u; trip <= 4u; ++trip) {
            uint32_t after = ((uint32_t)start + trip * (uint32_t)stride) & mask;
            uint32_t end = (uint32_t)stop & mask;

            if (!ir_compare_constants(test->u.cmp.pred, step->type, reversed ? end : after,
                                      reversed ? after : end)) {
                return trip;
            }
        }
    }

    return 0;
}

static int eval_const_cmp(IrCmpPred pred, IrType t, uint64_t a, uint64_t b)
{
    uint32_t bits = ir_type_bits(t);
    uint64_t mask = (bits >= 64u) ? ~0ULL : ((1ULL << bits) - 1ULL);
    uint64_t ua = a & mask;
    uint64_t ub = b & mask;
    uint64_t sign = UINT64_C(1) << (bits - 1u);

    switch (pred) {
    case IR_CMP_EQ:
        return ua == ub;
    case IR_CMP_NE:
        return ua != ub;
    case IR_CMP_ULT:
        return ua < ub;
    case IR_CMP_ULE:
        return ua <= ub;
    case IR_CMP_UGT:
        return ua > ub;
    case IR_CMP_UGE:
        return ua >= ub;
    case IR_CMP_SLT:
        return (ua ^ sign) < (ub ^ sign);
    case IR_CMP_SLE:
        return (ua ^ sign) <= (ub ^ sign);
    case IR_CMP_SGT:
        return (ua ^ sign) > (ub ^ sign);
    case IR_CMP_SGE:
        return (ua ^ sign) >= (ub ^ sign);
    default:
        return 0;
    }
}

static int is_noreturn_call_inst(const IrInst *inst)
{
    const char *cname;

    if (inst->op != IR_CALL) {
        return 0;
    }

    cname = inst->u.call.callee ? inst->u.call.callee->asm_name : inst->u.call.callee_name;
    return cname &&
           (strcmp(cname, "abort") == 0 || strcmp(cname, "exit") == 0 ||
            strcmp(cname, "__builtin_abort") == 0 || strcmp(cname, "_Exit") == 0);
}

// A fixed register burst repeats its writes in order at their original widths
static int is_fixed_volatile_write_burst(const IrFunc *f, const IrBlock *body)
{
    for (const IrInst *inst = body->first; inst != body->last; inst = inst->next) {
        if (inst->op == IR_STORE) {
            const IrInst *ptr = f->values[inst->ops[0]].def_inst;

            if (!(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) || inst->u.mem.access_bytes > 2u ||
                !ptr || ptr->op != IR_INT_TO_PTR || !f->values[ptr->ops[0]].def_inst ||
                f->values[ptr->ops[0]].def_inst->op != IR_CONST) {
                return 0;
            }
        } else if (inst->op == IR_LOAD || inst->op == IR_SLOT_LOAD || ir_op_has_side_effect(inst->op)) {
            return 0;
        }
    }

    return 1;
}

// Fully unroll small constant-trip single-latch natural loops so SCCP/GVN can fold them
static int unroll_small_constant_loop(IrFunc *f, uint32_t early_budget)
{
    enum { MAX_LOOP_BLOCKS = 24, MAX_LOOP_INSTS = 64, MAX_TRIPS_PURE = 32, MAX_TRIPS_MEM = 7 };
    LoopInfo *loops = NULL;
    uint32_t lcount = 0;
    uint32_t li;
    int did_unroll = 0;

    collect_natural_loops(f, &loops, &lcount);

    for (li = 0; li < lcount; ++li) {
        LoopInfo *lp = &loops[li];
        IrBlock *hdr = f->blocks[lp->header];
        IrBlock *latch = f->blocks[lp->latch];
        IrBlock *pre = NULL;
        IrInst *test_br = NULL;
        int keep_true = 0;
        int innermost = 1;
        uint32_t real_insts = 0;
        int has_call = 0;
        int has_store = 0;
        int has_read = 0;
        int has_volatile_memory = 0;
        int has_runtime_invariant = 0;
        uint32_t memory_accesses = 0;
        uint32_t bi;
        uint32_t pi;
        uint32_t trips = 0;
        const IrValList *back_args = NULL;

        if (lp->block_count == 0u || lp->block_count > MAX_LOOP_BLOCKS ||
            hdr->pred_count != 2u || hdr->param_count == 0u || hdr->param_count > 8u) {
            continue;
        }

        // Only unroll innermost loops first
        for (uint32_t lj = 0; lj < lcount; ++lj) {
            if (lj != li && lp->in_loop[loops[lj].header]) {
                innermost = 0;
                break;
            }
        }

        if (!innermost) {
            continue;
        }

        if (hdr->preds[0] == lp->latch) {
            pre = f->blocks[hdr->preds[1]];
        } else if (hdr->preds[1] == lp->latch) {
            pre = f->blocks[hdr->preds[0]];
        } else {
            continue;
        }

        if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != lp->header ||
            pre->last->u.br.args.count != hdr->param_count) {
            continue;
        }

        // Check if rotated (latch ends with COND_BR back to header) or header-tested
        int is_header_tested = 0;

        if (latch->last && latch->last->op == IR_COND_BR) {
            if (latch->last->u.cond_br.true_target == lp->header &&
                !lp->in_loop[latch->last->u.cond_br.false_target]) {
                keep_true = 1;
                test_br = latch->last;
                back_args = &latch->last->u.cond_br.true_args;
            } else if (latch->last->u.cond_br.false_target == lp->header &&
                       !lp->in_loop[latch->last->u.cond_br.true_target]) {
                keep_true = 0;
                test_br = latch->last;
                back_args = &latch->last->u.cond_br.false_args;
            } else {
                continue;
            }
        } else if (latch->last && latch->last->op == IR_BR &&
                   latch->last->u.br.target == lp->header &&
                   hdr->last && hdr->last->op == IR_COND_BR) {
            if (lp->in_loop[hdr->last->u.cond_br.true_target] &&
                !lp->in_loop[hdr->last->u.cond_br.false_target]) {
                is_header_tested = 1;
                keep_true = 1;
                test_br = hdr->last;
                back_args = &latch->last->u.br.args;
            } else if (lp->in_loop[hdr->last->u.cond_br.false_target] &&
                       !lp->in_loop[hdr->last->u.cond_br.true_target]) {
                is_header_tested = 1;
                keep_true = 0;
                test_br = hdr->last;
                back_args = &latch->last->u.br.args;
            } else {
                continue;
            }
        } else {
            continue;
        }

        if (back_args->count != hdr->param_count) {
            continue;
        }

        // Count real instructions, side effects, and verify no non-header block has an external predecessor
        {
            int bad = 0;

            for (bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *b = f->blocks[lp->blocks[bi]];
                const IrInst *inst;

                if (b->id != lp->header) {
                    for (uint32_t k = 0; k < b->pred_count; ++k) {
                        if (!lp->in_loop[b->preds[k]]) {
                            bad = 1;
                            break;
                        }
                    }
                }

                if (bad) {
                    break;
                }

                for (inst = b->first; inst; inst = inst->next) {
                    if (inst->op == IR_INLINE_MARK || inst->op == IR_NOP) {
                        continue;
                    }

                    ++real_insts;

                    if (inst->op == IR_CALL && !is_noreturn_call_inst(inst)) {
                        has_call = 1;
                    }

                    if (inst->op == IR_STORE || inst->op == IR_MEMCPY ||
                        inst->op == IR_MEMSET || inst->op == IR_SLOT_STORE) {
                        has_store = 1;
                    }

                    if (inst->op == IR_LOAD || inst->op == IR_SLOT_LOAD) {
                        has_read = 1;
                    }

                    if (inst->op == IR_LOAD || inst->op == IR_STORE ||
                        inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) {
                        ++memory_accesses;

                        if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                            (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                            has_volatile_memory = 1;
                        } else if ((inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) &&
                                   (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                            has_volatile_memory = 1;
                        }
                    }

                    for (uint32_t k = 0; k < inst->op_count; ++k) {
                        IrValId value = inst->ops[k];
                        const IrInst *def = value < f->value_count && !f->values[value].is_param
                                                ? f->values[value].def_inst
                                                : NULL;

                        if (value < f->value_count &&
                            val_defined_outside_loop(f, value, lp->in_loop) &&
                            (!def || def->op != IR_CONST)) {
                            has_runtime_invariant = 1;
                        }
                    }

                    if (inst->op == IR_SWITCH || inst->op == IR_VA_START) {
                        bad = 1;
                        break;
                    }
                }

                if (bad) {
                    break;
                }
            }

            if (bad || real_insts > MAX_LOOP_INSTS) {
                continue;
            }
        }

        // Allow values defined in the loop to be used outside only if test_br is the sole normal exit
        int has_outside_uses = 0;
        {
            int other_normal_exit = 0;

            for (bi = 0; bi < lp->block_count && !other_normal_exit; ++bi) {
                const IrBlock *b = f->blocks[lp->blocks[bi]];
                const IrInst *term = b->last;

                if (!term || term == test_br) {
                    continue;
                }

                if (term->op == IR_BR) {
                    if (!lp->in_loop[term->u.br.target]) {
                        const IrBlock *tb = f->blocks[term->u.br.target];

                        if (!tb->first || !is_noreturn_call_inst(tb->first)) {
                            other_normal_exit = 1;
                        }
                    }
                } else if (term->op == IR_COND_BR) {
                    IrBlockId ts[2] = {term->u.cond_br.true_target, term->u.cond_br.false_target};

                    for (int ti = 0; ti < 2; ++ti) {
                        if (!lp->in_loop[ts[ti]]) {
                            const IrBlock *tb = f->blocks[ts[ti]];

                            if (!tb->first || !is_noreturn_call_inst(tb->first)) {
                                other_normal_exit = 1;
                            }
                        }
                    }
                } else if (term->op == IR_RET) {
                    other_normal_exit = 1;
                }
            }

            for (uint32_t ob = 0; ob < f->block_count && !has_outside_uses; ++ob) {
                const IrBlock *b = f->blocks[ob];
                const IrInst *inst;

                if (lp->in_loop[ob]) {
                    continue;
                }

                for (inst = b->first; inst && !has_outside_uses; inst = inst->next) {
                    for (uint32_t k = 0; k < inst->op_count; ++k) {
                        IrValId v = inst->ops[k];

                        if (!val_defined_outside_loop(f, v, lp->in_loop)) {
                            has_outside_uses = 1;
                            break;
                        }
                    }

                    if (!has_outside_uses && inst->op == IR_CALL) {
                        for (uint32_t k = 0; k < inst->u.call.args.count; ++k) {
                            IrValId v = inst->u.call.args.items[k];

                            if (!val_defined_outside_loop(f, v, lp->in_loop)) {
                                has_outside_uses = 1;
                                break;
                            }
                        }

                        if (!val_defined_outside_loop(f, inst->u.call.callee_val, lp->in_loop) ||
                            !val_defined_outside_loop(f, inst->u.call.sret_ptr, lp->in_loop)) {
                            has_outside_uses = 1;
                        }
                    } else if (!has_outside_uses && inst->op == IR_BR) {
                        for (uint32_t k = 0; k < inst->u.br.args.count; ++k) {
                            IrValId v = inst->u.br.args.items[k];

                            if (!val_defined_outside_loop(f, v, lp->in_loop)) {
                                has_outside_uses = 1;
                                break;
                            }
                        }
                    } else if (!has_outside_uses && inst->op == IR_COND_BR) {
                        for (uint32_t k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                            IrValId v = inst->u.cond_br.true_args.items[k];

                            if (!val_defined_outside_loop(f, v, lp->in_loop)) {
                                has_outside_uses = 1;
                                break;
                            }
                        }

                        for (uint32_t k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                            IrValId v = inst->u.cond_br.false_args.items[k];

                            if (!val_defined_outside_loop(f, v, lp->in_loop)) {
                                has_outside_uses = 1;
                                break;
                            }
                        }
                    }
                }
            }

            if (has_outside_uses && other_normal_exit) {
                continue;
            }
        }

        if (early_budget && has_outside_uses) {
            continue;
        }

        // A rolled pure reduction keeps a runtime invariant in one home instead of duplicating it
        if (!has_call && !has_store && !has_read && has_outside_uses && has_runtime_invariant) {
            continue;
        }

        // Only short write bursts at fixed ports may bypass the multiple-volatile-access limit
        int volatile_burst = has_volatile_memory && memory_accesses > 1u;

        if (volatile_burst && (lp->block_count != 1u || memory_accesses > 3u ||
                               !is_fixed_volatile_write_burst(f, hdr))) {
            continue;
        }

        // Find a constant-stepped integer or pointer IV controlling the latch branch
        {
            const IrInst *cmp_i = f->values[test_br->ops[0]].is_param
                                      ? NULL
                                      : f->values[test_br->ops[0]].def_inst;
            uint32_t max_trips = has_call || volatile_burst ? 4u :
                (has_store || has_read ? MAX_TRIPS_MEM : MAX_TRIPS_PURE);
            uint32_t max_budget = has_call ? 64u : (has_store || has_read ? 192u : 448u);

            // A scan with one ordinary read can trade its loop control for fixed addresses
            if (!has_call && !has_store && !has_volatile_memory && memory_accesses == 1u) {
                max_trips = 12u;
            }

            if (early_budget && max_budget > early_budget) {
                max_budget = early_budget;
            }

            if (!cmp_i || (cmp_i->op != IR_CMP && cmp_i->op != IR_BOOL) ||
                (cmp_i->op == IR_CMP && (f->values[cmp_i->ops[1]].is_param ||
                                         !f->values[cmp_i->ops[1]].def_inst))) {
                continue;
            }

            const IrInst *lim_def = (cmp_i->op == IR_CMP) ? f->values[cmp_i->ops[1]].def_inst : NULL;
            int found_trips = 0;

            for (pi = 0; pi < hdr->param_count; ++pi) {
                IrValId iv = hdr->params[pi];
                IrType iv_t = f->values[iv].type;
                IrValId init_v = pre->last->u.br.args.items[pi];
                IrValId next_v = back_args->items[pi];
                const IrInst *init_c = f->values[init_v].is_param ? NULL : f->values[init_v].def_inst;
                const IrInst *step_i = f->values[next_v].is_param ? NULL : f->values[next_v].def_inst;
                IrValId cmp_lhs = cmp_i->ops[0];
                const IrInst *lhs_d = f->values[cmp_lhs].is_param ? NULL : f->values[cmp_lhs].def_inst;
                IrValId expected_lhs = is_header_tested ? iv : next_v;
                uint32_t t;

                // Pointer IV: slot_addr/sym_addr or relative ptr_add(init_v, lim_off) stepped by constant IR_PTR_ADD
                if (cmp_i->op == IR_CMP && ir_type_is_ptr(iv_t) && step_i &&
                    step_i->op == IR_PTR_ADD && step_i->op_count == 1u &&
                    step_i->ops[0] == iv && step_i->u.ptr_add.imm_offset != 0 &&
                    cmp_lhs == expected_lhs) {
                    int64_t cur_off = 0, lim_off = 0;
                    int ptr_match = 0;

                    if (init_c &&
                        ((init_c->op == IR_SLOT_ADDR && lim_def->op == IR_SLOT_ADDR &&
                          init_c->u.slot.slot_id == lim_def->u.slot.slot_id) ||
                         (init_c->op == IR_SYM_ADDR && lim_def->op == IR_SYM_ADDR &&
                          !init_c->u.sym.is_func_adapter && !lim_def->u.sym.is_func_adapter &&
                          init_c->u.sym.sym && init_c->u.sym.sym == lim_def->u.sym.sym))) {
                        cur_off = (init_c->op == IR_SLOT_ADDR) ? init_c->u.slot.offset
                                                               : init_c->u.sym.offset;
                        lim_off = (lim_def->op == IR_SLOT_ADDR) ? lim_def->u.slot.offset
                                                                : lim_def->u.sym.offset;
                        ptr_match = 1;
                    } else if (lim_def->op == IR_PTR_ADD && lim_def->op_count == 1u &&
                               lim_def->ops[0] == init_v) {
                        cur_off = 0;
                        lim_off = lim_def->u.ptr_add.imm_offset;
                        ptr_match = 1;
                    }

                    if (ptr_match) {
                        int64_t step_off = step_i->u.ptr_add.imm_offset;

                        for (t = 0; t <= max_trips; ++t) {
                            int cond_val = 0;

                            if (!is_header_tested || t > 0u) {
                                cur_off += step_off;
                            }

                            switch (cmp_i->u.cmp.pred) {
                            case IR_CMP_NE:
                                cond_val = (cur_off != lim_off);
                                break;
                            case IR_CMP_EQ:
                                cond_val = (cur_off == lim_off);
                                break;
                            case IR_CMP_ULT:
                                cond_val = (cur_off < lim_off);
                                break;
                            case IR_CMP_ULE:
                                cond_val = (cur_off <= lim_off);
                                break;
                            case IR_CMP_UGT:
                                cond_val = (cur_off > lim_off);
                                break;
                            case IR_CMP_UGE:
                                cond_val = (cur_off >= lim_off);
                                break;
                            default:
                                cond_val = keep_true;
                                break;
                            }

                            if (cond_val != keep_true) {
                                trips = is_header_tested ? t : (t + 1u);
                                found_trips = 1;
                                break;
                            }
                        }

                        if (found_trips) {
                            break;
                        }

                        continue;
                    }
                }

                if ((cmp_i->op == IR_CMP && lim_def->op != IR_CONST) ||
                    !ir_type_is_int(iv_t) || ir_type_bytes(iv_t) > 4u ||
                    !init_c || init_c->op != IR_CONST || !step_i) {
                    continue;
                }

                // A header test with a fixed next value either exits by its second test or repeats
                if (is_header_tested && step_i->op == IR_CONST && cmp_lhs == iv) {
                    IrCmpPred pred = cmp_i->op == IR_CMP ? cmp_i->u.cmp.pred : IR_CMP_NE;
                    uint64_t limit = lim_def ? lim_def->u.imm.u64 : 0u;

                    if (eval_const_cmp(pred, iv_t, init_c->u.imm.u64, limit) != keep_true) {
                        trips = 0u;
                    } else if (eval_const_cmp(pred, iv_t, step_i->u.imm.u64, limit) != keep_true) {
                        trips = 1u;
                    } else {
                        continue;
                    }

                    found_trips = 1;
                    break;
                }

                if ((step_i->op != IR_ADD && step_i->op != IR_SUB && step_i->op != IR_SHL) ||
                    step_i->ops[0] != iv || f->values[step_i->ops[1]].is_param ||
                    !f->values[step_i->ops[1]].def_inst ||
                    f->values[step_i->ops[1]].def_inst->op != IR_CONST) {
                    continue;
                }

                {
                    uint64_t cmp_xor = 0ULL;

                    if (cmp_lhs != expected_lhs && lhs_d &&
                        (lhs_d->op == IR_ZEXT || lhs_d->op == IR_SEXT) &&
                        lhs_d->op_count == 1u && lhs_d->ops[0] == expected_lhs &&
                        ir_type_bits(f->values[cmp_lhs].type) == ir_type_bits(iv_t)) {
                        cmp_lhs = expected_lhs;
                    } else if (cmp_lhs != expected_lhs && lhs_d && lhs_d->op == IR_XOR &&
                               lhs_d->op_count == 2u && lhs_d->ops[0] == expected_lhs &&
                               !f->values[lhs_d->ops[1]].is_param &&
                               f->values[lhs_d->ops[1]].def_inst &&
                               f->values[lhs_d->ops[1]].def_inst->op == IR_CONST) {
                        cmp_lhs = expected_lhs;
                        cmp_xor = f->values[lhs_d->ops[1]].def_inst->u.imm.u64;
                    }

                    if (cmp_lhs != expected_lhs) {
                        continue;
                    }

                    uint64_t mask = (1ULL << ir_type_bits(iv_t)) - 1ULL;
                    uint64_t cur_v = init_c->u.imm.u64 & mask;
                    uint64_t step_c = f->values[step_i->ops[1]].def_inst->u.imm.u64 & mask;
                    uint64_t lim_c = (cmp_i->op == IR_CMP) ? (lim_def->u.imm.u64 & mask) : 0ULL;
                    IrCmpPred pred = (cmp_i->op == IR_CMP) ? cmp_i->u.cmp.pred : IR_CMP_NE;

                    for (t = 0; t <= max_trips; ++t) {
                        if (!is_header_tested || t > 0u) {
                            if (step_i->op == IR_ADD) {
                                cur_v = (cur_v + step_c) & mask;
                            } else if (step_i->op == IR_SUB) {
                                cur_v = (cur_v - step_c) & mask;
                            } else {
                                cur_v = step_c < ir_type_bits(iv_t) ? (cur_v << step_c) & mask : 0u;
                            }
                        }

                        if (eval_const_cmp(pred, iv_t, (cur_v ^ cmp_xor) & mask, lim_c) != keep_true) {
                            trips = is_header_tested ? t : (t + 1u);
                            found_trips = 1;
                            break;
                        }
                    }
                }

                if (found_trips) {
                    break;
                }
            }

            if (!found_trips || trips > max_trips || trips * real_insts > max_budget) {
                continue;
            }
        }

        // The exit header carries current parameters, but not values computed by the failed test
        if (is_header_tested && has_outside_uses) {
            int only_header_params = 1;

            for (uint32_t ob = 0; ob < f->block_count && only_header_params; ++ob) {
                const IrBlock *b = f->blocks[ob];

                if (lp->in_loop[ob]) {
                    continue;
                }

                for (const IrInst *si = b->first; si && only_header_params; si = si->next) {
                    for (IrValId v = 1; v < f->value_count; ++v) {
                        int can_map = 0;

                        if (val_defined_outside_loop(f, v, lp->in_loop) ||
                            !ir_inst_uses_value(si, v)) {
                            continue;
                        }

                        for (uint32_t p = 0; p < hdr->param_count; ++p) {
                            if (hdr->params[p] == v) {
                                can_map = 1;
                                break;
                            }
                        }

                        if (!can_map) {
                            only_header_params = 0;
                            break;
                        }
                    }
                }
            }

            if (!only_header_params) {
                continue;
            }
        }

        // Handle 0-trip header-tested loop by jumping directly from preheader to exit
        if (is_header_tested && trips == 0u) {
            IrBlockId ex_target = keep_true ? test_br->u.cond_br.false_target
                                            : test_br->u.cond_br.true_target;
            const IrValList *ex_args = keep_true ? &test_br->u.cond_br.false_args
                                                 : &test_br->u.cond_br.true_args;
            IrValId *mapped_args = ex_args->count
                                       ? calloc(ex_args->count, sizeof *mapped_args)
                                       : NULL;
            uint32_t a;
            int args_ok = 1;

            for (a = 0; a < ex_args->count; ++a) {
                IrValId v = ex_args->items[a];
                int mapped = 0;

                for (pi = 0; pi < hdr->param_count; ++pi) {
                    if (hdr->params[pi] == v) {
                        mapped_args[a] = pre->last->u.br.args.items[pi];
                        mapped = 1;
                        break;
                    }
                }

                if (!mapped) {
                    if (v < f->value_count && f->values[v].def_block < f->block_count &&
                        lp->in_loop[f->values[v].def_block]) {
                        args_ok = 0;
                        break;
                    }

                    mapped_args[a] = v;
                }
            }

            if (args_ok) {
                if (has_outside_uses) {
                    for (pi = 0; pi < hdr->param_count; ++pi) {
                        for (uint32_t ob = 0; ob < f->block_count; ++ob) {
                            if (!lp->in_loop[ob]) {
                                ir_block_replace_uses(f->blocks[ob], hdr->params[pi],
                                                      pre->last->u.br.args.items[pi]);
                            }
                        }
                    }
                }

                ir_block_remove(pre, pre->last);
                ir_build_br(f, pre, ex_target, mapped_args, ex_args->count);
                free(mapped_args);
                f->cfg_valid = 0;
                f->dom_valid = 0;
                ir_cfg_simplify(f);
                ir_dce(f);
                did_unroll = 1;
                break;
            }

            free(mapped_args);
            continue;
        }

        // Order loop blocks in RPO so definitions dominate uses within each cloned iteration
        {
            IrBlockId ordered[MAX_LOOP_BLOCKS];
            uint32_t ord_count = 0;
            uint32_t old_nv = f->value_count;
            uint32_t old_nb = f->block_count;
            IrBlockId *blk_map;
            IrValId *val_map;
            IrBlockId first_hdr = IR_BLOCK_NONE;

            for (uint32_t r = 0; r < f->rpo_count; ++r) {
                if (lp->in_loop[f->rpo_order[r]]) {
                    ordered[ord_count++] = f->rpo_order[r];
                }
            }

            if (ord_count != lp->block_count || ordered[0] != lp->header) {
                continue;
            }

            blk_map = calloc(trips * old_nb, sizeof *blk_map);
            val_map = malloc(old_nv * sizeof *val_map);

            if (!blk_map || !val_map) {
                free(blk_map);
                free(val_map);
                continue;
            }

            // Pre-create all cloned blocks and their block parameters
            for (uint32_t k = 0; k < trips; ++k) {
                for (bi = 0; bi < ord_count; ++bi) {
                    IrBlock *orig = f->blocks[ordered[bi]];
                    IrBlock *nb = ir_func_add_block(f, orig->name);

                    blk_map[k * old_nb + orig->id] = nb->id;

                    for (uint32_t p = 0; p < orig->param_count; ++p) {
                        IrValId op = orig->params[p];

                        ir_block_add_param(f, nb, f->values[op].type, f->values[op].addr_space);
                    }
                }
            }

            first_hdr = blk_map[lp->header];

            // For header-tested loops, create one extra exit header block for the final failing test
            IrBlock *exit_hdr = NULL;

            if (is_header_tested) {
                exit_hdr = ir_func_add_block(f, hdr->name);

                for (uint32_t p = 0; p < hdr->param_count; ++p) {
                    IrValId op = hdr->params[p];

                    ir_block_add_param(f, exit_hdr, f->values[op].type, f->values[op].addr_space);
                }

                IrBlockId ex_target = keep_true ? test_br->u.cond_br.false_target
                                                : test_br->u.cond_br.true_target;
                const IrValList *ex_args = keep_true ? &test_br->u.cond_br.false_args
                                                     : &test_br->u.cond_br.true_args;
                IrValId mapped_args[16];

                for (uint32_t a = 0; a < ex_args->count && a < 16u; ++a) {
                    IrValId v = ex_args->items[a];

                    mapped_args[a] = v;

                    for (uint32_t p = 0; p < hdr->param_count; ++p) {
                        if (hdr->params[p] == v) {
                            mapped_args[a] = exit_hdr->params[p];
                            break;
                        }
                    }
                }

                ir_build_br(f, exit_hdr, ex_target, mapped_args, ex_args->count);
            }

            // Clone instructions for each unrolled iteration k = 0 .. trips - 1
            for (uint32_t k = 0; k < trips; ++k) {
                for (uint32_t v = 0; v < old_nv; ++v) {
                    val_map[v] = v;
                }

                for (bi = 0; bi < ord_count; ++bi) {
                    IrBlock *orig = f->blocks[ordered[bi]];
                    IrBlock *dst = f->blocks[blk_map[k * old_nb + orig->id]];

                    for (uint32_t p = 0; p < orig->param_count; ++p) {
                        val_map[orig->params[p]] = dst->params[p];
                    }
                }

                for (bi = 0; bi < ord_count; ++bi) {
                    IrBlock *orig = f->blocks[ordered[bi]];
                    IrBlock *dst = f->blocks[blk_map[k * old_nb + orig->id]];
                    const IrInst *inst;

                    for (inst = orig->first; inst; inst = inst->next) {
                        IrInst *copy;

                        if (!is_header_tested && inst == test_br && k + 1u == trips) {
                            // Final iteration: latch condition is guaranteed false, branch directly to exit
                            IrBlockId ex_target = keep_true ? inst->u.cond_br.false_target
                                                            : inst->u.cond_br.true_target;
                            const IrValList *ex_args = keep_true ? &inst->u.cond_br.false_args
                                                                 : &inst->u.cond_br.true_args;
                            IrValId mapped_args[16];

                            for (uint32_t a = 0; a < ex_args->count && a < 16u; ++a) {
                                mapped_args[a] = val_map[ex_args->items[a]];
                            }

                            ir_build_br(f, dst, ex_target, mapped_args, ex_args->count);
                            continue;
                        }

                        // Earlier iterations always continue, so skip their exit test. Outside uses
                        // read the final iteration's values, which an early exit would not reach
                        if (inst == test_br) {
                            IrBlockId stay = keep_true ? inst->u.cond_br.true_target
                                                       : inst->u.cond_br.false_target;
                            const IrValList *stay_args = keep_true ? &inst->u.cond_br.true_args
                                                                   : &inst->u.cond_br.false_args;
                            IrValId mapped_args[16];

                            for (uint32_t a = 0; a < stay_args->count && a < 16u; ++a) {
                                mapped_args[a] = val_map[stay_args->items[a]];
                            }

                            stay = stay == lp->header ? blk_map[(k + 1u) * old_nb + stay]
                                                      : blk_map[k * old_nb + stay];
                            ir_build_br(f, dst, stay, mapped_args, stay_args->count);
                            continue;
                        }

                        copy = ir_inst_create(f, inst->op, inst->type, inst->addr_space);
                        copy->u = inst->u;
                        copy->op_count = inst->op_count;

                        for (uint32_t a = 0; a < inst->op_count; ++a) {
                            copy->ops[a] = val_map[inst->ops[a]];
                        }

                        if (inst->op == IR_CALL) {
                            copy->u.call.args = (IrValList){0};

                            for (uint32_t a = 0; a < inst->u.call.args.count; ++a) {
                                ir_vallist_push(f, &copy->u.call.args,
                                                val_map[inst->u.call.args.items[a]]);
                            }

                            if (copy->u.call.callee_val != IR_VAL_NONE) {
                                copy->u.call.callee_val = val_map[copy->u.call.callee_val];
                            }

                            if (copy->u.call.sret_ptr != IR_VAL_NONE) {
                                copy->u.call.sret_ptr = val_map[copy->u.call.sret_ptr];
                            }
                        } else if (inst->op == IR_BR) {
                            IrBlockId tgt = inst->u.br.target;

                            copy->u.br.args = (IrValList){0};

                            for (uint32_t a = 0; a < inst->u.br.args.count; ++a) {
                                ir_vallist_push(f, &copy->u.br.args,
                                                val_map[inst->u.br.args.items[a]]);
                            }

                            if (tgt == lp->header) {
                                copy->u.br.target = (k + 1u < trips)
                                                        ? blk_map[(k + 1u) * old_nb + tgt]
                                                        : exit_hdr->id;
                            } else if (lp->in_loop[tgt]) {
                                copy->u.br.target = blk_map[k * old_nb + tgt];
                            }
                        } else if (inst->op == IR_COND_BR) {
                            IrBlockId tt = inst->u.cond_br.true_target;
                            IrBlockId ft = inst->u.cond_br.false_target;

                            copy->u.cond_br.true_args = (IrValList){0};
                            copy->u.cond_br.false_args = (IrValList){0};

                            for (uint32_t a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                                ir_vallist_push(f, &copy->u.cond_br.true_args,
                                                val_map[inst->u.cond_br.true_args.items[a]]);
                            }

                            for (uint32_t a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                                ir_vallist_push(f, &copy->u.cond_br.false_args,
                                                val_map[inst->u.cond_br.false_args.items[a]]);
                            }

                            if (tt == lp->header) {
                                copy->u.cond_br.true_target = blk_map[(k + 1u) * old_nb + tt];
                            } else if (lp->in_loop[tt]) {
                                copy->u.cond_br.true_target = blk_map[k * old_nb + tt];
                            }

                            if (ft == lp->header) {
                                copy->u.cond_br.false_target = blk_map[(k + 1u) * old_nb + ft];
                            } else if (lp->in_loop[ft]) {
                                copy->u.cond_br.false_target = blk_map[k * old_nb + ft];
                            }
                        }

                        ir_block_append(dst, copy);

                        if (copy->result != IR_VAL_NONE) {
                            f->values[copy->result].def_block = dst->id;
                            val_map[inst->result] = copy->result;
                        }
                    }
                }
            }

            pre->last->u.br.target = first_hdr;

            // Redirect any single-exit outside uses to the final iteration's values
            if (has_outside_uses) {
                if (is_header_tested) {
                    for (uint32_t p = 0; p < hdr->param_count; ++p) {
                        for (uint32_t ob = 0; ob < old_nb; ++ob) {
                            if (!lp->in_loop[ob]) {
                                ir_block_replace_uses(f->blocks[ob], hdr->params[p],
                                                      exit_hdr->params[p]);
                            }
                        }
                    }
                } else {
                    for (uint32_t v = 1; v < old_nv; ++v) {
                        IrBlockId db = f->values[v].def_block;

                        if (db < old_nb && lp->in_loop[db] && val_map[v] != v) {
                            for (uint32_t ob = 0; ob < old_nb; ++ob) {
                                if (!lp->in_loop[ob]) {
                                    ir_block_replace_uses(f->blocks[ob], v, val_map[v]);
                                }
                            }
                        }
                    }
                }
            }

            free(blk_map);
            free(val_map);
            f->cfg_valid = 0;
            f->dom_valid = 0;
            ir_cfg_simplify(f);
            ir_dce(f);
            did_unroll = 1;
            break;
        }
    }

    free_loop_infos(loops, lcount);
    return did_unroll;
}

static int direct_sym_access(const IrFunc *f, IrValId ptr, Symbol **out_sym, int32_t *out_off,
                             IrAddrSpace *out_as)
{
    const IrInst *d = f->values[ptr].is_param ? NULL : f->values[ptr].def_inst;

    if (!d) {
        return 0;
    }

    if (d->op == IR_SYM_ADDR && !d->u.sym.is_func_adapter && d->u.sym.sym) {
        *out_sym = d->u.sym.sym;
        *out_off = d->u.sym.offset;
        *out_as = d->addr_space;
        return 1;
    }

    return 0;
}

// Promote a non-escaping scalar global updated inside a call-free loop to a local SSA slot
static int promote_loop_globals(IrFunc *f)
{
    LoopInfo *loops = NULL;
    uint32_t lcount = 0;
    uint32_t li;
    int promoted = 0;

    collect_natural_loops(f, &loops, &lcount);

    for (li = 0; li < lcount; ++li) {
        LoopInfo *lp = &loops[li];
        IrBlock *hdr = f->blocks[lp->header];
        IrBlockId pre = IR_BLOCK_NONE;
        int innermost = 1;
        int bad = 0;
        Symbol *cand_sym = NULL;
        int32_t cand_off = 0;
        IrAddrSpace cand_as = AS_NEAR;
        IrType cand_type = IR_VOID;
        uint8_t cand_bytes = 0;
        int saw_load = 0;
        int saw_store = 0;
        uint32_t orig_nb = f->block_count;
        uint32_t bi;

        if (lp->block_count == 0u || hdr->pred_count != 2u) {
            continue;
        }

        // Prefer outermost eligible loops so inner-loop reloads/stores are hoisted out too
        (void)innermost;

        // Only promote if preheader already exists (avoid growing block_count past lp->in_loop)
        if (hdr->preds[0] == lp->latch) {
            pre = hdr->preds[1];
        } else if (hdr->preds[1] == lp->latch) {
            pre = hdr->preds[0];
        } else {
            continue;
        }

        if (pre >= orig_nb || !f->blocks[pre]->last || f->blocks[pre]->last->op != IR_BR ||
            f->blocks[pre]->last->u.br.target != lp->header) {
            continue;
        }

        // Scan loop for call-free, alias-free safety and collect up to 8 candidate globals
        Symbol *cands[8];
        int32_t cand_offs[8];
        IrAddrSpace cand_ases[8];
        IrType cand_types[8];
        uint8_t cand_bytess[8];
        uint32_t cand_count = 0;

        for (bi = 0; bi < lp->block_count && !bad; ++bi) {
            IrBlock *b = f->blocks[lp->blocks[bi]];
            const IrInst *inst;

            for (inst = b->first; inst && !bad; inst = inst->next) {
                if (inst->op == IR_CALL) {
                    if (!is_noreturn_call_inst(inst)) {
                        bad = 1;
                    }
                } else if (inst->op == IR_MEMCPY || inst->op == IR_MEMSET) {
                    bad = 1;
                } else if (inst->op == IR_STORE) {
                    Symbol *sym = NULL;
                    int32_t off = 0;
                    IrAddrSpace as = AS_NEAR;
                    const IrInst *pd = f->values[inst->ops[0]].is_param
                                           ? NULL
                                           : f->values[inst->ops[0]].def_inst;

                    if (pd && pd->op == IR_SLOT_ADDR) {
                        continue;
                    }

                    if (!direct_sym_access(f, inst->ops[0], &sym, &off, &as)) {
                        bad = 1;
                        break;
                    }

                    if (cand_count < 8u && !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                        sym->defined && !sym->address_taken && !sym->runtime_ram &&
                        !ast_volatile_type(sym->type) && !ast_object_constant(sym->type) &&
                        !sym->storage &&
                        (inst->u.mem.access_bytes == 1u || inst->u.mem.access_bytes == 2u) &&
                        ir_type_is_int(f->values[inst->ops[1]].type) &&
                        ir_type_bytes(f->values[inst->ops[1]].type) == inst->u.mem.access_bytes) {
                        int dup = 0;

                        for (uint32_t ci = 0; ci < cand_count; ++ci) {
                            if (cands[ci] == sym) {
                                dup = 1;
                                break;
                            }
                        }

                        if (!dup) {
                            cands[cand_count] = sym;
                            cand_offs[cand_count] = off;
                            cand_ases[cand_count] = as;
                            cand_types[cand_count] = f->values[inst->ops[1]].type;
                            cand_bytess[cand_count] = inst->u.mem.access_bytes;
                            ++cand_count;
                        }
                    }
                }
            }
        }

        if (bad || cand_count == 0u) {
            continue;
        }

        // Pick the first candidate that is uniformly loaded and stored inside the loop
        for (uint32_t ci = 0; ci < cand_count; ++ci) {
            int cbad = 0;

            saw_load = 0;
            saw_store = 0;

            for (bi = 0; bi < lp->block_count && !cbad; ++bi) {
                IrBlock *b = f->blocks[lp->blocks[bi]];
                const IrInst *inst;

                for (inst = b->first; inst && !cbad; inst = inst->next) {
                    if (inst->op == IR_LOAD || inst->op == IR_STORE) {
                        Symbol *sym = NULL;
                        int32_t off = 0;
                        IrAddrSpace as = AS_NEAR;
                        IrType atype = (inst->op == IR_LOAD) ? inst->type
                                                             : f->values[inst->ops[1]].type;

                        if (direct_sym_access(f, inst->ops[0], &sym, &off, &as) && sym == cands[ci]) {
                            if ((inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                                off != cand_offs[ci] || inst->u.mem.access_bytes != cand_bytess[ci] ||
                                atype != cand_types[ci]) {
                                cbad = 1;
                                break;
                            }

                            if (inst->op == IR_LOAD) {
                                saw_load = 1;
                            } else {
                                saw_store = 1;
                            }
                        }
                    }
                }
            }

            if (!cbad && saw_load && saw_store) {
                cand_sym = cands[ci];
                cand_off = cand_offs[ci];
                cand_as = cand_ases[ci];
                cand_type = cand_types[ci];
                cand_bytes = cand_bytess[ci];
                break;
            }
        }

        if (!cand_sym) {
            continue;
        }

        // Create a temporary local slot, load in preheader, rewrite loop accesses, store on exit edges
        {
            IrSlotId slot = ir_func_add_slot(f, cand_sym->name, cand_bytes, cand_bytes,
                                             cand_type, AS_NONE);
            IrBlock *pre_b = f->blocks[pre];
            IrInst *pre_addr = ir_inst_create(f, IR_SYM_ADDR,
                                              cand_as == AS_NEAR ? IR_PTR16 : IR_PTR24, cand_as);
            IrInst *pre_load;
            IrInst *pre_sstore;

            pre_addr->u.sym.sym = cand_sym;
            pre_addr->u.sym.name = cand_sym->asm_name;
            pre_addr->u.sym.offset = cand_off;
            pre_addr->u.sym.fixed_bank = -1;
            ir_block_insert_before(pre_b, pre_b->last, pre_addr);
            f->values[pre_addr->result].def_block = pre_b->id;

            pre_load = ir_inst_create(f, IR_LOAD, cand_type, AS_NONE);
            pre_load->op_count = 1u;
            pre_load->ops[0] = pre_addr->result;
            pre_load->addr_space = cand_as;
            pre_load->u.mem.access_bytes = cand_bytes;
            ir_block_insert_before(pre_b, pre_b->last, pre_load);
            f->values[pre_load->result].def_block = pre_b->id;

            pre_sstore = ir_inst_create(f, IR_SLOT_STORE, IR_VOID, AS_NONE);
            pre_sstore->op_count = 1u;
            pre_sstore->ops[0] = pre_load->result;
            pre_sstore->u.slot.slot_id = slot;
            ir_block_insert_before(pre_b, pre_b->last, pre_sstore);

            for (bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *b = f->blocks[lp->blocks[bi]];
                IrInst *inst;

                for (inst = b->first; inst; inst = inst->next) {
                    Symbol *sym = NULL;
                    int32_t off = 0;
                    IrAddrSpace as = AS_NEAR;

                    if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                        direct_sym_access(f, inst->ops[0], &sym, &off, &as) && sym == cand_sym) {
                        if (inst->op == IR_LOAD) {
                            inst->op = IR_SLOT_LOAD;
                            inst->op_count = 0u;
                            memset(&inst->u, 0, sizeof inst->u);
                            inst->u.slot.slot_id = slot;
                        } else {
                            IrValId val = inst->ops[1];

                            inst->op = IR_SLOT_STORE;
                            inst->op_count = 1u;
                            inst->ops[0] = val;
                            memset(&inst->u, 0, sizeof inst->u);
                            inst->u.slot.slot_id = slot;
                        }
                    }
                }
            }

            // Write back the promoted slot on every loop exit edge
            for (bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *b = f->blocks[lp->blocks[bi]];
                IrInst *term = b->last;

                if (!term) {
                    continue;
                }

                if (term->op == IR_BR && term->u.br.target < orig_nb && !lp->in_loop[term->u.br.target]) {
                    IrBlock *tramp = ir_func_add_block(f, "glob_wb");
                    IrInst *sl = ir_build_slot_load(f, tramp, cand_type, AS_NONE, slot, 0, 0u);
                    IrInst *sa = ir_build_sym_addr(f, tramp,
                                                   cand_as == AS_NEAR ? IR_PTR16 : IR_PTR24,
                                                   cand_as, cand_sym, NULL, cand_sym->asm_name,
                                                   cand_off, -1);

                    ir_build_store(f, tramp, sa->result, sl->result, cand_as, 0u, cand_bytes);
                    ir_build_br(f, tramp, term->u.br.target, term->u.br.args.items,
                                term->u.br.args.count);
                    term->u.br.target = tramp->id;
                    term->u.br.args = (IrValList){0};
                } else if (term->op == IR_COND_BR) {
                    if (term->u.cond_br.true_target < orig_nb && !lp->in_loop[term->u.cond_br.true_target]) {
                        IrBlock *tramp = ir_func_add_block(f, "glob_wb");
                        IrInst *sl = ir_build_slot_load(f, tramp, cand_type, AS_NONE, slot, 0, 0u);
                        IrInst *sa = ir_build_sym_addr(f, tramp,
                                                       cand_as == AS_NEAR ? IR_PTR16 : IR_PTR24,
                                                       cand_as, cand_sym, NULL, cand_sym->asm_name,
                                                       cand_off, -1);

                        ir_build_store(f, tramp, sa->result, sl->result, cand_as, 0u, cand_bytes);
                        ir_build_br(f, tramp, term->u.cond_br.true_target,
                                    term->u.cond_br.true_args.items,
                                    term->u.cond_br.true_args.count);
                        term->u.cond_br.true_target = tramp->id;
                        term->u.cond_br.true_args = (IrValList){0};
                    }

                    if (term->u.cond_br.false_target < orig_nb && !lp->in_loop[term->u.cond_br.false_target]) {
                        IrBlock *tramp = ir_func_add_block(f, "glob_wb");
                        IrInst *sl = ir_build_slot_load(f, tramp, cand_type, AS_NONE, slot, 0, 0u);
                        IrInst *sa = ir_build_sym_addr(f, tramp,
                                                       cand_as == AS_NEAR ? IR_PTR16 : IR_PTR24,
                                                       cand_as, cand_sym, NULL, cand_sym->asm_name,
                                                       cand_off, -1);

                        ir_build_store(f, tramp, sa->result, sl->result, cand_as, 0u, cand_bytes);
                        ir_build_br(f, tramp, term->u.cond_br.false_target,
                                    term->u.cond_br.false_args.items,
                                    term->u.cond_br.false_args.count);
                        term->u.cond_br.false_target = tramp->id;
                        term->u.cond_br.false_args = (IrValList){0};
                    }
                } else if (term->op == IR_RET) {
                    IrInst *sl = ir_inst_create(f, IR_SLOT_LOAD, cand_type, AS_NONE);
                    IrInst *sa = ir_inst_create(f, IR_SYM_ADDR,
                                                cand_as == AS_NEAR ? IR_PTR16 : IR_PTR24, cand_as);
                    IrInst *st = ir_inst_create(f, IR_STORE, IR_VOID, AS_NONE);

                    sl->u.slot.slot_id = slot;
                    ir_block_insert_before(b, term, sl);
                    f->values[sl->result].def_block = b->id;

                    sa->u.sym.sym = cand_sym;
                    sa->u.sym.name = cand_sym->asm_name;
                    sa->u.sym.offset = cand_off;
                    sa->u.sym.fixed_bank = -1;
                    ir_block_insert_before(b, term, sa);
                    f->values[sa->result].def_block = b->id;

                    st->op_count = 2u;
                    st->ops[0] = sa->result;
                    st->ops[1] = sl->result;
                    st->addr_space = cand_as;
                    st->u.mem.access_bytes = cand_bytes;
                    ir_block_insert_before(b, term, st);
                }
            }

            f->cfg_valid = 0;
            f->dom_valid = 0;
            ir_mem2reg(f);
            ir_cfg_simplify(f);
            promoted = 1;
            break;
        }
    }

    free_loop_infos(loops, lcount);
    return promoted;
}

// Promote the fields of globals a call-free loop keeps updating, like a writer struct whose
// pointers step through other arrays. Stores through those pointers can't reach the struct,
// since each pointer is traced back to the named object it was made from
enum { FIELD_MAX = 12, FIELD_ROOTS = 16 };

typedef struct {
    Symbol *sym;
    int32_t offset;
    uint8_t bytes;
    IrType type;
    IrAddrSpace mem_as; // Address space of the access
    IrAddrSpace val_as; // Address space of the value, for pointer fields
    IrType addr_type;
    int loads, stores;
    uint32_t roots; // Objects the stored values can point into, as bits of the root table
    IrSlotId slot;
} GlobalField;

typedef struct {
    IrFunc *f;
    const LoopInfo *lp;
    GlobalField fields[FIELD_MAX];
    uint32_t field_count;
    Symbol *root_syms[FIELD_ROOTS];
    uint32_t root_count;
    uint32_t banned; // Objects some access may reach without naming them
    uint32_t *value_roots;
} FieldScan;

#define ROOT_UNKNOWN 0x80000000u

static uint32_t field_root_bit(FieldScan *s, Symbol *sym)
{
    for (uint32_t i = 0; i < s->root_count; ++i) {
        if (s->root_syms[i] == sym) {
            return 1u << i;
        }
    }

    if (s->root_count == FIELD_ROOTS) {
        return ROOT_UNKNOWN;
    }

    s->root_syms[s->root_count] = sym;
    return 1u << s->root_count++;
}

static int find_loop_field(const FieldScan *s, const IrInst *mem)
{
    Symbol *sym = NULL;
    int32_t off = 0;
    IrAddrSpace as = AS_NEAR;

    if (!direct_sym_access(s->f, mem->ops[0], &sym, &off, &as)) {
        return -1;
    }

    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (s->fields[i].sym == sym && s->fields[i].offset == off) {
            return (int)i;
        }
    }

    return -1;
}

// Objects a pointer value can point into, given what the promoted fields hold
static uint32_t field_value_roots(FieldScan *s, IrValId value)
{
    const IrValue *v = &s->f->values[value];
    const IrInst *def = v->def_inst;

    if (v->is_param) {
        return s->value_roots[value];
    }

    if (!def) {
        return ROOT_UNKNOWN;
    }

    switch (def->op) {
        case IR_SYM_ADDR:
            return def->u.sym.sym && !def->u.sym.is_func_adapter ? field_root_bit(s, def->u.sym.sym)
                                                                  : ROOT_UNKNOWN;

        case IR_PTR_ADD:
        case IR_NEAR_TO_FAR:
            return field_value_roots(s, def->ops[0]);

        case IR_LOAD: {
            int index = find_loop_field(s, def);

            return index >= 0 && s->lp->in_loop[def->block_id] ? s->fields[index].roots : ROOT_UNKNOWN;
        }

        default:
            return ROOT_UNKNOWN;
    }
}

// The value a field holds when the loop starts, from the store just before it
static uint32_t field_entry_roots(FieldScan *s, const GlobalField *field, IrBlockId pre)
{
    IrBlockId block = pre;

    for (uint32_t steps = 0; steps < 8u && block != IR_BLOCK_NONE; ++steps) {
        const IrBlock *b = s->f->blocks[block];

        for (const IrInst *inst = b->last; inst; inst = inst->prev) {
            Symbol *sym = NULL;
            int32_t off = 0;
            IrAddrSpace as = AS_NEAR;

            if (inst->op == IR_CALL || inst->op == IR_INLINE_ASM || inst->op == IR_MEMCPY ||
                inst->op == IR_MEMSET) {
                return ROOT_UNKNOWN;
            }

            if (inst->op != IR_STORE) {
                continue;
            }

            if (!direct_sym_access(s->f, inst->ops[0], &sym, &off, &as)) {
                return ROOT_UNKNOWN;
            }

            if (sym == field->sym && off == field->offset && inst->u.mem.access_bytes == field->bytes) {
                return field_value_roots(s, inst->ops[1]);
            }

            if (sym == field->sym && off < field->offset + field->bytes &&
                field->offset < off + (int32_t)inst->u.mem.access_bytes) {
                return ROOT_UNKNOWN;
            }
        }

        block = b->pred_count == 1u ? b->preds[0] : IR_BLOCK_NONE;
    }

    return ROOT_UNKNOWN;
}

static int field_symbol_ok(const Symbol *sym)
{
    return sym->defined && !sym->runtime_ram && !sym->storage && !sym->function &&
           !ast_volatile_type(sym->type) && !ast_object_constant(sym->type);
}

// Add a direct access to the field table, or drop every field of a symbol it overlaps oddly
static void note_loop_field(FieldScan *s, const IrInst *mem)
{
    Symbol *sym = NULL;
    int32_t off = 0;
    IrAddrSpace as = AS_NEAR;
    IrType type = mem->op == IR_LOAD ? mem->type : s->f->values[mem->ops[1]].type;
    uint8_t bytes = mem->u.mem.access_bytes;
    uint32_t bit;

    direct_sym_access(s->f, mem->ops[0], &sym, &off, &as);
    bit = field_root_bit(s, sym);

    if (bit == ROOT_UNKNOWN) {
        return;
    }

    for (uint32_t i = 0; i < s->field_count; ++i) {
        GlobalField *field = &s->fields[i];

        if (field->sym != sym) {
            continue;
        }

        if (field->offset == off && field->bytes == bytes && field->type == type) {
            field->loads += mem->op == IR_LOAD;
            field->stores += mem->op == IR_STORE;
            return;
        }

        if (off < field->offset + field->bytes && field->offset < off + bytes) {
            s->banned |= bit;
            return;
        }
    }

    if (s->field_count == FIELD_MAX || (mem->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !field_symbol_ok(sym) || (bytes != 1u && bytes != 2u) || ir_type_bytes(type) != bytes ||
        !(ir_type_is_int(type) || type == IR_PTR16)) {
        s->banned |= bit;
        return;
    }

    s->fields[s->field_count++] = (GlobalField){
        .sym = sym,
        .offset = off,
        .bytes = bytes,
        .type = type,
        .mem_as = as,
        .val_as = mem->op == IR_LOAD ? mem->addr_space : s->f->values[mem->ops[1]].addr_space,
        .addr_type = s->f->values[mem->ops[0]].type,
        .loads = mem->op == IR_LOAD,
        .stores = mem->op == IR_STORE,
    };
}

static IrInst *insert_at_end(IrBlock *b, IrInst *inst)
{
    ir_block_remove(b, inst);

    if (b->last) {
        ir_block_insert_before(b, b->last, inst);
    } else {
        ir_block_append(b, inst);
    }

    return inst;
}

// Store each promoted field back to its global before control leaves through this edge
static IrBlockId field_write_back(FieldScan *s, IrBlockId target, IrValList *args)
{
    IrBlock *tramp = ir_func_add_block(s->f, "field_wb");

    for (uint32_t i = 0; i < s->field_count; ++i) {
        const GlobalField *field = &s->fields[i];
        IrInst *value = ir_build_slot_load(s->f, tramp, field->type, field->val_as, field->slot, 0, 0u);
        IrInst *address = ir_build_sym_addr(s->f, tramp, field->addr_type, field->mem_as, field->sym, NULL,
                                            field->sym->asm_name, field->offset, -1);

        ir_build_store(s->f, tramp, address->result, value->result, field->mem_as, 0u, field->bytes);
    }

    ir_build_br(s->f, tramp, target, args->items, args->count);
    *args = (IrValList){0};
    return tramp->id;
}

static int promote_loop_fields_in(IrFunc *f, const LoopInfo *lp)
{
    FieldScan s = {0};
    IrBlock *hdr = f->blocks[lp->header];
    IrBlockId pre;
    uint32_t orig_nb = f->block_count;
    uint32_t kept = 0;
    uint32_t cursors = 0; // Objects with a field the loop dereferences
    int changed = 1;

    if (hdr->pred_count != 2u || (hdr->preds[0] != lp->latch && hdr->preds[1] != lp->latch)) {
        return 0;
    }

    pre = hdr->preds[0] == lp->latch ? hdr->preds[1] : hdr->preds[0];

    if (!f->blocks[pre]->last || f->blocks[pre]->last->op != IR_BR || lp->in_loop[pre]) {
        return 0;
    }

    s.f = f;
    s.lp = lp;

    // Collect the directly named fields, and refuse loops that call out or leave oddly
    for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
        const IrBlock *b = f->blocks[lp->blocks[bi]];

        if (!b->last || (b->last->op != IR_BR && b->last->op != IR_COND_BR)) {
            return 0;
        }

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            Symbol *sym = NULL;
            int32_t off = 0;
            IrAddrSpace as = AS_NEAR;

            if (inst->op == IR_CALL || inst->op == IR_MEMCPY ||
                inst->op == IR_MEMSET || inst->op == IR_INLINE_ASM || inst->op == IR_VA_START) {
                return 0;
            }

            if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                direct_sym_access(f, inst->ops[0], &sym, &off, &as)) {
                note_loop_field(&s, inst);
            }
        }
    }

    if (!s.field_count) {
        return 0;
    }

    s.value_roots = calloc(f->value_count, sizeof *s.value_roots);

    if (!s.value_roots) {
        fputs("zicc: out of memory promoting loop fields\n", stderr);
        exit(EXIT_FAILURE);
    }

    // The function's own parameters can hold anything
    for (uint32_t v = 1; v < f->value_count; ++v) {
        if (f->values[v].is_param && (f->values[v].def_block == IR_BLOCK_NONE || f->values[v].def_block == 0u)) {
            s.value_roots[v] = ROOT_UNKNOWN;
        }
    }

    // Grow the pointed-into objects of fields and parameters until nothing changes
    for (uint32_t round = 0; changed && round < 32u; ++round) {
        changed = 0;

        for (uint32_t i = 0; i < s.field_count; ++i) {
            uint32_t roots = s.fields[i].roots | field_entry_roots(&s, &s.fields[i], pre);

            changed |= roots != s.fields[i].roots;
            s.fields[i].roots = roots;
        }

        for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
            const IrBlock *b = f->blocks[lp->blocks[bi]];

            for (const IrInst *inst = b->first; inst; inst = inst->next) {
                int index = inst->op == IR_STORE ? find_loop_field(&s, inst) : -1;

                if (index >= 0) {
                    uint32_t roots = s.fields[index].roots | field_value_roots(&s, inst->ops[1]);

                    changed |= roots != s.fields[index].roots;
                    s.fields[index].roots = roots;
                }
            }
        }

        // Block arguments carry pointers into parameters, in and out of the loop
        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            const IrInst *term = f->blocks[bi]->last;

            if (!term || (term->op != IR_BR && term->op != IR_COND_BR)) {
                continue;
            }

            for (uint32_t side = 0; side < (term->op == IR_BR ? 1u : 2u); ++side) {
                IrBlockId target;
                const IrValList *args;

                if (term->op == IR_BR) {
                    target = term->u.br.target;
                    args = &term->u.br.args;
                } else {
                    target = side ? term->u.cond_br.false_target : term->u.cond_br.true_target;
                    args = side ? &term->u.cond_br.false_args : &term->u.cond_br.true_args;
                }

                for (uint32_t a = 0; a < args->count && a < f->blocks[target]->param_count; ++a) {
                    IrValId param = f->blocks[target]->params[a];
                    uint32_t roots = s.value_roots[param] | field_value_roots(&s, args->items[a]);

                    changed |= roots != s.value_roots[param];
                    s.value_roots[param] = roots;
                }
            }
        }
    }

    // Every other access must point into objects none of the fields live in
    for (uint32_t bi = 0; bi < lp->block_count && !changed; ++bi) {
        const IrBlock *b = f->blocks[lp->blocks[bi]];

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            const IrInst *pd;
            Symbol *sym = NULL;
            int32_t off = 0;
            IrAddrSpace as = AS_NEAR;

            if (inst->op != IR_LOAD && inst->op != IR_STORE) {
                continue;
            }

            pd = f->values[inst->ops[0]].is_param ? NULL : f->values[inst->ops[0]].def_inst;

            if ((pd && pd->op == IR_SLOT_ADDR) || direct_sym_access(f, inst->ops[0], &sym, &off, &as)) {
                continue;
            }

            s.banned |= field_value_roots(&s, inst->ops[0]);
        }
    }

    if (changed || (s.banned & ROOT_UNKNOWN)) {
        free(s.value_roots);
        return 0;
    }

    // Only objects holding a cursor the loop writes or reads through pay for the registers,
    // since each access through a global cursor first copies it to direct page
    for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
        const IrBlock *b = f->blocks[lp->blocks[bi]];

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            const IrInst *def;
            int index;

            if (inst->op != IR_LOAD && inst->op != IR_STORE) {
                continue;
            }

            def = f->values[inst->ops[0]].is_param ? NULL : f->values[inst->ops[0]].def_inst;

            while (def && def->op == IR_PTR_ADD) {
                if (def->op_count == 2u) {
                    const IrInst *offset = f->values[def->ops[1]].def_inst;

                    while (offset && offset->op == IR_ZEXT) {
                        offset = f->values[offset->ops[0]].def_inst;
                    }

                    if (offset && offset->op == IR_LOAD && (index = find_loop_field(&s, offset)) >= 0 &&
                        (offset->type == IR_U8 || offset->type == IR_U16) &&
                        s.fields[index].loads >= 2u) {
                        cursors |= field_root_bit(&s, s.fields[index].sym);
                    }
                }

                def = f->values[def->ops[0]].is_param ? NULL : f->values[def->ops[0]].def_inst;
            }

            if (def && def->op == IR_LOAD && (index = find_loop_field(&s, def)) >= 0) {
                cursors |= field_root_bit(&s, s.fields[index].sym);
            }
        }
    }

    // Keep the fields the loop both reads and writes, in objects nothing else reaches
    for (uint32_t i = 0; i < s.field_count; ++i) {
        GlobalField *field = &s.fields[i];
        uint32_t bit = field_root_bit(&s, field->sym);

        if (field->loads && field->stores && (cursors & bit) && !(s.banned & bit)) {
            s.fields[kept++] = *field;
        }
    }

    s.field_count = kept;
    free(s.value_roots);

    if (!kept) {
        return 0;
    }

    for (uint32_t i = 0; i < s.field_count; ++i) {
        GlobalField *field = &s.fields[i];
        IrBlock *pre_b = f->blocks[pre];
        IrInst *address, *value;

        field->slot = ir_func_add_slot(f, field->sym->name, field->bytes, field->bytes, field->type, field->val_as);
        address = insert_at_end(pre_b, ir_build_sym_addr(f, pre_b, field->addr_type, field->mem_as, field->sym,
                                                         NULL, field->sym->asm_name, field->offset, -1));
        value = insert_at_end(pre_b, ir_build_load(f, pre_b, field->type, field->val_as, address->result,
                                                   field->mem_as, 0u, field->bytes));
        insert_at_end(pre_b, ir_build_slot_store(f, pre_b, field->slot, 0, value->result, 0u));
    }

    for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
        IrBlock *b = f->blocks[lp->blocks[bi]];

        for (IrInst *inst = b->first; inst; inst = inst->next) {
            int index;

            if ((inst->op != IR_LOAD && inst->op != IR_STORE) || (index = find_loop_field(&s, inst)) < 0) {
                continue;
            }

            if (inst->op == IR_LOAD) {
                inst->op = IR_SLOT_LOAD;
                inst->op_count = 0u;
            } else {
                IrValId value = inst->ops[1];

                inst->op = IR_SLOT_STORE;
                inst->op_count = 1u;
                inst->ops[0] = value;
                inst->addr_space = AS_STACK;
            }

            memset(&inst->u, 0, sizeof inst->u);
            inst->u.slot.slot_id = s.fields[index].slot;
        }
    }

    for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
        IrInst *term = f->blocks[lp->blocks[bi]]->last;

        if (term->op == IR_BR) {
            if (term->u.br.target < orig_nb && !lp->in_loop[term->u.br.target]) {
                term->u.br.target = field_write_back(&s, term->u.br.target, &term->u.br.args);
            }
        } else {
            if (term->u.cond_br.true_target < orig_nb && !lp->in_loop[term->u.cond_br.true_target]) {
                term->u.cond_br.true_target = field_write_back(&s, term->u.cond_br.true_target,
                                                               &term->u.cond_br.true_args);
            }

            if (term->u.cond_br.false_target < orig_nb && !lp->in_loop[term->u.cond_br.false_target]) {
                term->u.cond_br.false_target = field_write_back(&s, term->u.cond_br.false_target,
                                                                &term->u.cond_br.false_args);
            }
        }
    }

    f->cfg_valid = 0;
    f->dom_valid = 0;
    ir_mem2reg(f);
    ir_cfg_simplify(f);
    return 1;
}

static int promote_loop_fields(IrFunc *f)
{
    LoopInfo *loops = NULL;
    uint32_t lcount = 0;
    int promoted = 0;

    collect_natural_loops(f, &loops, &lcount);

    // Outer loops first, so their inner loops' field updates move out with them
    for (uint32_t depth = 1; depth < 8u && !promoted; ++depth) {
        for (uint32_t li = 0; li < lcount && !promoted; ++li) {
            if (loops[li].block_count && f->blocks[loops[li].header]->loop_depth == depth) {
                promoted = promote_loop_fields_in(f, &loops[li]);
            }
        }
    }

    free_loop_infos(loops, lcount);
    return promoted;
}

static int64_t eval_sext_n(uint64_t v, uint32_t bits)
{
    if (bits >= 64u) {
        return (int64_t)v;
    }

    uint64_t mask = (1ULL << bits) - 1ULL;
    uint64_t sign = 1ULL << (bits - 1u);

    v &= mask;

    if (v & sign) {
        return (int64_t)(v | ~mask);
    }

    return (int64_t)v;
}

static uint64_t eval_type_mask(IrType t)
{
    uint32_t bits = ir_type_bits(t);

    if (bits >= 64u) {
        return ~0ULL;
    }

    return (1ULL << bits) - 1ULL;
}

// One global location a simulated loop reads or writes
typedef struct {
    const Symbol *sym;
    int32_t offset;
    uint8_t bytes;
    uint8_t written;
    uint64_t value;
} SimCell;

enum { SIM_CELL_MAX = 16 };

// Ordinary RAM a loop may keep in a table, never a device register or shared volatile
static int sim_memory_access(const IrFunc *f, const IrInst *inst, const Symbol **sym, int32_t *offset)
{
    Symbol *s = NULL;
    int32_t off = 0;
    IrAddrSpace as = AS_NEAR;
    IrType value_type = inst->op == IR_LOAD ? inst->type : f->values[inst->ops[1]].type;
    uint8_t bytes = inst->u.mem.access_bytes;

    if ((inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !direct_sym_access(f, inst->ops[0], &s, &off, &as) ||
        !s->defined || s->runtime_ram || ast_volatile_type(s->type) || ast_object_constant(s->type) ||
        !ir_type_is_int(value_type) || bytes == 0u || bytes > 8u || ir_type_bytes(value_type) != bytes) {
        return 0;
    }

    *sym = s;
    *offset = off;
    return 1;
}

// 1 for the exact cell, 0 when nothing overlaps, -1 when a different-sized access overlaps
static int sim_cell_find(const SimCell *cells, uint32_t count, const Symbol *sym, int32_t offset,
                         uint8_t bytes, uint32_t *index)
{
    for (uint32_t i = 0; i < count; ++i) {
        const SimCell *c = &cells[i];

        if (c->sym != sym || offset + (int32_t)bytes <= c->offset ||
            c->offset + (int32_t)c->bytes <= offset) {
            continue;
        }

        if (c->offset == offset && c->bytes == bytes) {
            *index = i;
            return 1;
        }

        return -1;
    }

    return 0;
}

// The constant the loop entry stored last into this exact location, if nothing can hide it
static int sim_entry_value(const IrFunc *f, const IrBlock *pre, const Symbol *sym, int32_t offset,
                           uint8_t bytes, uint64_t *value)
{
    for (const IrInst *inst = pre->last; inst; inst = inst->prev) {
        if (inst->op == IR_STORE) {
            const Symbol *s = NULL;
            int32_t off = 0;
            const IrValue *stored = &f->values[inst->ops[1]];
            const IrInst *address = f->values[inst->ops[0]].is_param ? NULL : f->values[inst->ops[0]].def_inst;

            // A local stack object never shares bytes with a global
            if (address && address->op == IR_SLOT_ADDR) {
                continue;
            }

            if (!sim_memory_access(f, inst, &s, &off)) {
                return 0;
            }

            if (s != sym || off + (int32_t)inst->u.mem.access_bytes <= offset ||
                offset + (int32_t)bytes <= off) {
                continue;
            }

            if (off != offset || inst->u.mem.access_bytes != bytes || stored->is_param ||
                !stored->def_inst || stored->def_inst->op != IR_CONST) {
                return 0;
            }

            *value = stored->def_inst->u.imm.u64 & eval_type_mask(stored->type);
            return 1;
        }

        if (inst->op == IR_CALL || inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
            inst->op == IR_BITFIELD_SET || inst->op == IR_VA_START || inst->op == IR_INLINE_ASM) {
            return 0;
        }
    }

    return 0;
}

// The simulator handles integer values, their comparisons, and direct global memory
static int sim_op_supported(const IrFunc *f, const IrInst *inst)
{
    if (inst->result != IR_VAL_NONE && !ir_type_is_int(inst->type) && inst->op != IR_SYM_ADDR) {
        return 0;
    }

    if ((inst->op == IR_BOOL || inst->op == IR_CMP) && !ir_type_is_int(f->values[inst->ops[0]].type)) {
        return 0;
    }

    switch (inst->op) {
    case IR_CONST:
    case IR_ADD:
    case IR_SUB:
    case IR_MUL:
    case IR_AND:
    case IR_OR:
    case IR_XOR:
    case IR_SHL:
    case IR_LSHR:
    case IR_ASHR:
    case IR_NEG:
    case IR_NOT:
    case IR_BOOL:
    case IR_CMP:
    case IR_SELECT:
    case IR_ZEXT:
    case IR_SEXT:
    case IR_TRUNC:
    case IR_INLINE_MARK:
    case IR_NOP:
    case IR_BR:
    case IR_COND_BR:
    case IR_LOAD:
    case IR_STORE:
    case IR_SYM_ADDR:
        return 1;
    default:
        return 0;
    }
}

// Final stores go in the loop entry, so each address must already exist there
static int sim_cells_placeable(const IrFunc *f, const LoopInfo *lp, const SimCell *cells,
                               const IrValId *addresses, uint32_t count)
{
    for (uint32_t i = 0; i < count; ++i) {
        const IrValue *address = &f->values[addresses[i]];

        if (cells[i].written && !address->is_param && address->def_block < f->block_count &&
            lp->in_loop[address->def_block]) {
            return 0;
        }
    }

    return 1;
}

// Simulate bounded pure integer loops until the executed path reaches an exit
static int eval_pure_const_loop(IrFunc *f)
{
    // Allow extra branch steps in a nest while keeping the limit on outer iterations
    enum { MAX_ITERATIONS = 64, MAX_BLOCK_VISITS = 128 };
    LoopInfo *loops = NULL;
    uint32_t lcount = 0;
    int changed = 0;

    collect_natural_loops(f, &loops, &lcount);

    for (uint32_t li = 0; li < lcount; ++li) {
        const LoopInfo *lp = &loops[li];
        IrBlock *hdr;
        IrBlock *pre;
        IrValList *pre_args;
        IrBlockId exit_id = IR_BLOCK_NONE;
        int ok = 1;
        uint64_t *val_map;
        uint8_t *val_valid;

        if (lp->block_count == 0u || lp->block_count > 16u) {
            continue;
        }

        hdr = f->blocks[lp->header];
        pre = NULL;

        for (uint32_t pi = 0; pi < hdr->pred_count; ++pi) {
            IrBlockId pid = hdr->preds[pi];

            if (!lp->in_loop[pid]) {
                if (pre) {
                    pre = NULL;
                    break;
                }

                pre = f->blocks[pid];
            }
        }

        if (!pre || hdr->param_count > 4u) {
            continue;
        }

        pre_args = get_edge_args(pre, hdr->id);

        if (!pre_args || pre_args->count != hdr->param_count) {
            continue;
        }

        // Require all preheader inputs to be integer constants
        for (uint32_t k = 0; k < pre_args->count; ++k) {
            IrValId av = pre_args->items[k];

            if (av >= f->value_count || f->values[av].is_param || !f->values[av].def_inst ||
                f->values[av].def_inst->op != IR_CONST || !ir_type_is_int(f->values[av].type)) {
                ok = 0;
                break;
            }
        }

        if (!ok) {
            continue;
        }

        val_map = calloc(f->value_count, sizeof *val_map);
        val_valid = calloc(f->value_count, sizeof *val_valid);

        if (!val_map || !val_valid) {
            free(val_map);
            free(val_valid);
            continue;
        }

        // Pre-populate loop-invariant constants
        for (uint32_t v = 0; v < f->value_count; ++v) {
            if (!f->values[v].is_param && f->values[v].def_inst &&
                f->values[v].def_inst->op == IR_CONST) {
                val_map[v] = f->values[v].def_inst->u.imm.u64 & eval_type_mask(f->values[v].type);
                val_valid[v] = 1;
            }
        }

        for (uint32_t k = 0; k < hdr->param_count; ++k) {
            IrValId pv = hdr->params[k];
            IrValId av = pre_args->items[k];

            val_map[pv] = f->values[av].def_inst->u.imm.u64 & eval_type_mask(f->values[pv].type);
            val_valid[pv] = 1;
        }

        {
            IrBlock *cur = hdr;
            uint32_t steps = 0;
            uint32_t iterations = 0;
            uint64_t exit_vals[4] = {0};
            uint32_t exit_val_count = 0;
            int exited = 0;
            SimCell cells[SIM_CELL_MAX];
            IrValId cell_address[SIM_CELL_MAX];
            uint32_t cell_count = 0;

            while (steps < MAX_BLOCK_VISITS && ok) {
                if (cur == hdr && iterations++ >= MAX_ITERATIONS) {
                    break;
                }

                ++steps;

                for (const IrInst *inst = cur->first; inst && ok; inst = inst->next) {
                    IrType t = inst->type;
                    uint64_t m = eval_type_mask(t);
                    uint32_t bits = ir_type_bits(t);

                    if (inst->op == IR_BR) {
                        IrBlockId tgt = inst->u.br.target;
                        uint64_t tmp[4];
                        uint32_t ac = inst->u.br.args.count;

                        if (ac > 4u) {
                            ok = 0;
                            break;
                        }

                        for (uint32_t k = 0; k < ac; ++k) {
                            IrValId av = inst->u.br.args.items[k];

                            if (av >= f->value_count || !val_valid[av]) {
                                ok = 0;
                                break;
                            }

                            tmp[k] = val_map[av];
                        }

                        if (!ok) {
                            break;
                        }

                        if (!lp->in_loop[tgt]) {
                            exit_id = tgt;
                            exit_val_count = ac;

                            for (uint32_t k = 0; k < ac; ++k) {
                                exit_vals[k] = tmp[k];
                            }

                            exited = 1;
                            break;
                        }

                        cur = f->blocks[tgt];

                        for (uint32_t k = 0; k < ac; ++k) {
                            IrValId pv = cur->params[k];

                            val_map[pv] = tmp[k] & eval_type_mask(f->values[pv].type);
                            val_valid[pv] = 1;
                        }

                        break;
                    }

                    if (inst->op == IR_COND_BR) {
                        IrValId cv = inst->ops[0];
                        int take_t;
                        IrBlockId tgt;
                        const IrValList *args;
                        uint64_t tmp[4];

                        if (cv >= f->value_count || !val_valid[cv]) {
                            ok = 0;
                            break;
                        }

                        take_t = (val_map[cv] & 1ULL) != 0ULL;
                        tgt = take_t ? inst->u.cond_br.true_target : inst->u.cond_br.false_target;
                        args = take_t ? &inst->u.cond_br.true_args : &inst->u.cond_br.false_args;

                        if (args->count > 4u) {
                            ok = 0;
                            break;
                        }

                        for (uint32_t k = 0; k < args->count; ++k) {
                            IrValId av = args->items[k];

                            if (av >= f->value_count || !val_valid[av]) {
                                ok = 0;
                                break;
                            }

                            tmp[k] = val_map[av];
                        }

                        if (!ok) {
                            break;
                        }

                        if (!lp->in_loop[tgt]) {
                            exit_id = tgt;

                            exit_val_count = args->count;

                            for (uint32_t k = 0; k < args->count; ++k) {
                                exit_vals[k] = tmp[k];
                            }

                            exited = 1;
                            break;
                        }

                        cur = f->blocks[tgt];

                        for (uint32_t k = 0; k < args->count; ++k) {
                            IrValId pv = cur->params[k];

                            val_map[pv] = tmp[k] & eval_type_mask(f->values[pv].type);
                            val_valid[pv] = 1;
                        }

                        break;
                    }

                    // Only instructions the simulator models exactly may run on the taken path
                    if (!sim_op_supported(f, inst)) {
                        ok = 0;
                        break;
                    }

                    if (inst->op == IR_LOAD || inst->op == IR_STORE) {
                        const Symbol *sym = NULL;
                        int32_t offset = 0;
                        uint8_t bytes = inst->u.mem.access_bytes;
                        uint32_t index = 0;
                        int found;

                        if (!sim_memory_access(f, inst, &sym, &offset)) {
                            ok = 0;
                            break;
                        }

                        found = sim_cell_find(cells, cell_count, sym, offset, bytes, &index);

                        if (found < 0 || (!found && cell_count == SIM_CELL_MAX)) {
                            ok = 0;
                            break;
                        }

                        if (!found) {
                            index = cell_count++;
                            cells[index].sym = sym;
                            cells[index].offset = offset;
                            cells[index].bytes = bytes;
                            cells[index].written = 0;
                            cell_address[index] = inst->ops[0];

                            // A first read needs the value the loop entry stored there
                            if (inst->op == IR_LOAD &&
                                !sim_entry_value(f, pre, sym, offset, bytes, &cells[index].value)) {
                                ok = 0;
                                break;
                            }
                        }

                        if (inst->op == IR_LOAD) {
                            val_map[inst->result] = cells[index].value & m;
                            val_valid[inst->result] = 1;
                        } else {
                            if (!val_valid[inst->ops[1]]) {
                                ok = 0;
                                break;
                            }

                            cells[index].value = val_map[inst->ops[1]] & eval_type_mask(f->values[inst->ops[1]].type);
                            cells[index].written = 1;
                        }

                        continue;
                    }

                    // An address constant needs no value, the memory cell table names it
                    if (inst->result == IR_VAL_NONE || inst->op == IR_SYM_ADDR) {
                        continue;
                    }

                    if (inst->op == IR_CONST) {
                        val_map[inst->result] = inst->u.imm.u64 & m;
                        val_valid[inst->result] = 1;
                        continue;
                    }

                    for (uint32_t k = 0; k < inst->op_count; ++k) {
                        if (inst->ops[k] >= f->value_count || !val_valid[inst->ops[k]]) {
                            ok = 0;
                            break;
                        }
                    }

                    if (!ok) {
                        break;
                    }

                    {
                        uint64_t a = inst->op_count >= 1u ? val_map[inst->ops[0]] : 0ULL;
                        uint64_t bval = inst->op_count >= 2u ? val_map[inst->ops[1]] : 0ULL;
                        uint64_t res = 0ULL;

                        switch (inst->op) {
                        case IR_ADD: res = (a + bval) & m; break;
                        case IR_SUB: res = (a - bval) & m; break;
                        case IR_MUL: res = (a * bval) & m; break;
                        case IR_AND: res = (a & bval) & m; break;
                        case IR_OR:  res = (a | bval) & m; break;
                        case IR_XOR: res = (a ^ bval) & m; break;
                        case IR_SHL: res = (bval < bits) ? ((a << bval) & m) : 0ULL; break;
                        case IR_LSHR: res = (bval < bits) ? ((a & m) >> bval) : 0ULL; break;
                        case IR_ASHR:
                            res = (bval < bits)
                                      ? ((uint64_t)(eval_sext_n(a, bits) >> bval) & m)
                                      : (eval_sext_n(a, bits) < 0 ? m : 0ULL);
                            break;
                        case IR_NEG: res = (0ULL - a) & m; break;
                        case IR_NOT: res = (~a) & m; break;
                        case IR_BOOL: res = (a != 0ULL) ? 1ULL : 0ULL; break;
                        case IR_ZEXT: res = a & m; break;
                        case IR_SEXT:
                            res = (uint64_t)eval_sext_n(a, ir_type_bits(f->values[inst->ops[0]].type)) & m;
                            break;
                        case IR_TRUNC: res = a & m; break;
                        case IR_SELECT:
                            res = (a & 1ULL) ? (bval & m) : (val_map[inst->ops[2]] & m);
                            break;
                        case IR_CMP: {
                            uint32_t cbits = ir_type_bits(f->values[inst->ops[0]].type);
                            uint64_t cm = eval_type_mask(f->values[inst->ops[0]].type);
                            uint64_t ua = a & cm;
                            uint64_t ub = bval & cm;
                            int64_t sa = eval_sext_n(a, cbits);
                            int64_t sb = eval_sext_n(bval, cbits);

                            switch (inst->u.cmp.pred) {
                            case IR_CMP_EQ:  res = (ua == ub); break;
                            case IR_CMP_NE:  res = (ua != ub); break;
                            case IR_CMP_ULT: res = (ua < ub); break;
                            case IR_CMP_ULE: res = (ua <= ub); break;
                            case IR_CMP_UGT: res = (ua > ub); break;
                            case IR_CMP_UGE: res = (ua >= ub); break;
                            case IR_CMP_SLT: res = (sa < sb); break;
                            case IR_CMP_SLE: res = (sa <= sb); break;
                            case IR_CMP_SGT: res = (sa > sb); break;
                            case IR_CMP_SGE: res = (sa >= sb); break;
                            default: ok = 0; break;
                            }

                            break;
                        }
                        default:
                            ok = 0;
                            break;
                        }

                        val_map[inst->result] = res;
                        val_valid[inst->result] = 1;
                    }
                }

                if (exited) {
                    break;
                }
            }

            if (ok && exited && pre->last && pre->last->op == IR_BR &&
                pre->last->u.br.target == hdr->id) {
                IrBlock *exit_blk = f->blocks[exit_id];
                uint32_t orig_vc = f->value_count;

                // Verify every loop-defined value used outside the loop has a valid exit value
                for (uint32_t bi = 0; bi < f->block_count && ok; ++bi) {
                    IrBlock *b = f->blocks[bi];

                    if (lp->in_loop[bi]) {
                        continue;
                    }

                    for (IrValId v = 1; v < orig_vc && ok; ++v) {
                        if (f->values[v].def_block >= f->block_count ||
                            !lp->in_loop[f->values[v].def_block] ||
                            (val_valid[v] && ir_type_is_int(f->values[v].type))) {
                            continue;
                        }

                        for (const IrInst *inst = b->first; inst; inst = inst->next) {
                            if (ir_inst_uses_value(inst, v)) {
                                ok = 0;
                                break;
                            }
                        }
                    }
                }

                if (ok && exit_blk->param_count == exit_val_count &&
                    sim_cells_placeable(f, lp, cells, cell_address, cell_count)) {
                    IrValList new_args = {0};

                    // Replace outside-loop uses of loop-defined values with their exit constants
                    for (uint32_t v = 0; v < orig_vc; ++v) {
                        int used_out = 0;

                        if (f->values[v].def_block >= f->block_count ||
                            !lp->in_loop[f->values[v].def_block] || !val_valid[v] ||
                            !ir_type_is_int(f->values[v].type)) {
                            continue;
                        }

                        for (uint32_t bi = 0; bi < f->block_count && !used_out; ++bi) {
                            if (lp->in_loop[bi]) {
                                continue;
                            }

                            for (const IrInst *inst = f->blocks[bi]->first; inst && !used_out;
                                 inst = inst->next) {
                                used_out = ir_inst_uses_value(inst, v);
                            }
                        }

                        if (used_out) {
                            IrType vt = f->values[v].type;
                            IrInst *ci = ir_inst_create(f, IR_CONST, vt, AS_NONE);

                            ci->u.imm.u64 = val_map[v] & eval_type_mask(vt);
                            ir_block_insert_before(pre, pre->last, ci);
                            f->values[ci->result].def_block = pre->id;

                            for (uint32_t bi = 0; bi < f->block_count; ++bi) {
                                if (lp->in_loop[bi]) {
                                    continue;
                                }

                                ir_block_replace_uses(f->blocks[bi], v, ci->result);
                            }
                        }
                    }

                    for (uint32_t k = 0; k < exit_val_count; ++k) {
                        IrType pt = f->values[exit_blk->params[k]].type;
                        IrInst *ci = ir_inst_create(f, IR_CONST, pt, AS_NONE);

                        ci->u.imm.u64 = exit_vals[k] & eval_type_mask(pt);
                        ir_block_insert_before(pre, pre->last, ci);
                        f->values[ci->result].def_block = pre->id;
                        ir_vallist_push(f, &new_args, ci->result);
                    }

                    // Leave every global the loop wrote holding its final value
                    for (uint32_t ci = 0; ci < cell_count; ++ci) {
                        static const IrType cell_types[9] = {
                            IR_VOID, IR_U8, IR_U16, IR_VOID, IR_U32, IR_VOID, IR_VOID, IR_VOID, IR_U64
                        };
                        IrType ct = cell_types[cells[ci].bytes];
                        IrInst *value;
                        IrInst *store;

                        if (!cells[ci].written) {
                            continue;
                        }

                        value = ir_inst_create(f, IR_CONST, ct, AS_NONE);
                        value->u.imm.u64 = cells[ci].value & eval_type_mask(ct);
                        ir_block_insert_before(pre, pre->last, value);
                        f->values[value->result].def_block = pre->id;
                        store = ir_inst_create(f, IR_STORE, IR_VOID, f->values[cell_address[ci]].addr_space);
                        store->ops[0] = cell_address[ci];
                        store->ops[1] = value->result;
                        store->op_count = 2u;
                        store->u.mem.access_bytes = cells[ci].bytes;
                        ir_block_insert_before(pre, pre->last, store);
                    }

                    pre->last->u.br.target = exit_id;
                    pre->last->u.br.args = new_args;
                    f->cfg_valid = 0;
                    f->dom_valid = 0;
                    changed = 1;
                }
            }
        }

        free(val_map);
        free(val_valid);

        if (changed) {
            break;
        }
    }

    free_loop_infos(loops, lcount);
    return changed;
}

// A count-to-zero loop that only increments a second word can add the count once
static int collapse_counted_increment(IrFunc *f, IrBlock *body, IrBlock *pre,
                                       const IrInst *test, const IrInst *step, unsigned count_index)
{
    IrInst *branch = body->last;
    IrValList exit = branch->u.cond_br.false_args;
    unsigned sum_index = !count_index;
    IrValId sum = body->params[sum_index];
    IrValId next = branch->u.cond_br.true_args.items[sum_index];
    const IrInst *increase = f->values[next].def_inst;
    IrValId total;
    int32_t amount;

    if (!increase || increase->op != IR_ADD || increase->block_id != body->id ||
        increase->ops[0] != sum || ir_type_bytes(increase->type) != 2u ||
        !is_const_i16(f, increase->ops[1], &amount) || amount != 1 || f->values[sum].use_count != 1u) {
        return 0;
    }

    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst != test && inst != step && inst != increase) {
            return 0;
        }
    }

    for (uint32_t k = 0; k < exit.count; ++k) {
        if (exit.items[k] != next && f->values[exit.items[k]].def_block == body->id) {
            return 0;
        }
    }

    total = insert_count_op(f, pre, pre->last, IR_ADD, increase->type,
                           pre->last->u.br.args.items[sum_index],
                           pre->last->u.br.args.items[count_index]);
    ir_func_replace_all_uses(f, next, total);
    pre->last->u.br.target = branch->u.cond_br.false_target;
    pre->last->u.br.args = exit;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

// Repeated doubling only needs the final shift and one write to the original object
static int collapse_counted_doubling(IrFunc *f, IrBlock *body, IrBlock *pre,
                                      const IrInst *test, const IrInst *step)
{
    IrInst *branch = body->last;
    const IrInst *load = body->first;
    const IrInst *add, *store;
    IrBlock *shift, *join;
    IrValId count, zero, minus_one, limit, in_range, value, amount, pointer;
    IrValList exit = branch->u.cond_br.false_args;
    uint32_t bytes;

    if (load->op != IR_LOAD || !ir_type_is_int(load->type) ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->ops[0]].def_block == body->id || f->values[load->result].use_count != 2u) {
        return 0;
    }

    add = load->next;
    store = add ? add->next : NULL;
    bytes = ir_type_bytes(load->type);
    pointer = load->ops[0];

    if (!add || add->op != IR_ADD || add->ops[0] != load->result || add->ops[1] != load->result ||
        !store || store->op != IR_STORE || store->ops[0] != pointer || store->ops[1] != add->result ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) || bytes < 2u ||
        load->u.mem.access_bytes != bytes || store->u.mem.access_bytes != bytes) {
        return 0;
    }

    for (const IrInst *inst = store->next; inst != branch; inst = inst->next) {
        if (inst != test && inst != step) {
            return 0;
        }
    }

    for (uint32_t k = 0; k < exit.count; ++k) {
        if (exit.items[k] != add->result && f->values[exit.items[k]].def_block == body->id) {
            return 0;
        }
    }

    count = pre->last->u.br.args.items[0];
    ir_block_remove(pre, pre->last);
    zero = ir_build_const(f, pre, load->type, 0)->result;
    minus_one = ir_build_const(f, pre, IR_U16, UINT16_MAX)->result;
    amount = ir_build_binary(f, pre, IR_ADD, IR_U16, count, minus_one)->result;
    limit = ir_build_const(f, pre, IR_U16, bytes * 8u - 1u)->result;
    in_range = ir_build_cmp(f, pre, IR_CMP_ULT, amount, limit)->result;
    shift = ir_func_add_block(f, "double_shift");
    join = ir_func_add_block(f, "double_store");
    value = ir_block_add_param(f, join, load->type, AS_NONE);
    ir_build_cond_br(f, pre, in_range, shift->id, NULL, 0u, join->id, &zero, 1u);
    IrValId input = ir_build_load(f, shift, load->type, AS_NONE, pointer, load->addr_space,
                                  load->u.mem.flags, (uint8_t)bytes)->result;
    IrValId shifted = ir_build_binary(f, shift, IR_SHL, load->type, input, count)->result;

    ir_build_br(f, shift, join->id, &shifted, 1u);
    ir_build_store(f, join, pointer, value, store->addr_space, store->u.mem.flags, (uint8_t)bytes);
    ir_func_replace_all_uses(f, add->result, value);
    ir_build_br(f, join, branch->u.cond_br.false_target, exit.items, exit.count);
    return 1;
}

// A read-only unsigned sum can visit the same bytes in reverse with a single cursor
static int select_rotated_byte_sum(IrFunc *f, IrBlock *body, IrBlock *pre)
{
    IrInst *branch = body->last;
    const IrValList *back = &branch->u.cond_br.true_args;
    const IrValList *entry = &pre->last->u.br.args;
    IrValList exit = branch->u.cond_br.false_args;
    const IrInst *test = f->values[branch->ops[0]].def_inst;
    const IrInst *count_step, *cursor_step, *sum_step, *extension, *load, *symbol;
    IrValId count, cursor, sum, next_sum, base;
    unsigned count_index, cursor_index = 3u, sum_index;
    int32_t literal;
    IrInst *reduce;

    if (!test || test->block_id != body->id ||
        (test->op != IR_BOOL && (test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
                                !is_const_i16(f, test->ops[1], &literal) || literal != 0))) {
        return 0;
    }

    count_step = f->values[test->ops[0]].def_inst;

    if (!count_step || count_step->op != IR_SUB || count_step->block_id != body->id ||
        count_step->type != IR_U16 || !is_const_i16(f, count_step->ops[1], &literal) || literal != 1) {
        return 0;
    }

    count = count_step->ops[0];

    if (!f->values[count].is_param || f->values[count].def_block != body->id) {
        return 0;
    }

    count_index = f->values[count].def_param_index;

    if (back->items[count_index] != count_step->result) {
        return 0;
    }

    for (unsigned i = 0; i < 3u; ++i) {
        if (f->values[body->params[i]].type == IR_PTR16) {
            cursor_index = i;
            break;
        }
    }

    if (cursor_index == 3u || cursor_index == count_index) {
        return 0;
    }

    sum_index = 3u - cursor_index - count_index;
    cursor = body->params[cursor_index];
    sum = body->params[sum_index];
    next_sum = back->items[sum_index];
    base = entry->items[cursor_index];
    cursor_step = f->values[back->items[cursor_index]].def_inst;
    sum_step = f->values[next_sum].def_inst;
    symbol = f->values[base].def_inst;

    if (!symbol || symbol->op != IR_SYM_ADDR || symbol->addr_space != AS_NEAR ||
        !cursor_step || cursor_step->block_id != body->id || cursor_step->op != IR_PTR_ADD ||
        cursor_step->op_count != 1u || cursor_step->ops[0] != cursor ||
        cursor_step->u.ptr_add.imm_offset != 1 ||
        !sum_step || sum_step->block_id != body->id || sum_step->op != IR_ADD || sum_step->type != IR_U16) {
        return 0;
    }

    if (sum_step->ops[0] == sum) {
        extension = f->values[sum_step->ops[1]].def_inst;
    } else if (sum_step->ops[1] == sum) {
        extension = f->values[sum_step->ops[0]].def_inst;
    } else {
        return 0;
    }

    if (!extension || extension->op != IR_ZEXT || extension->block_id != body->id) {
        return 0;
    }

    load = f->values[extension->ops[0]].def_inst;

    if (!load || load->block_id != body->id || load->op != IR_LOAD || load->type != IR_U8 ||
        load->ops[0] != cursor || f->values[cursor].addr_space != AS_NEAR || load->u.mem.access_bytes != 1u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    if (f->values[count].use_count != 1u || f->values[count_step->result].use_count != 2u ||
        f->values[cursor].use_count != 2u || f->values[cursor_step->result].use_count != 1u ||
        f->values[sum].use_count != 1u || f->values[test->result].use_count != 1u ||
        f->values[load->result].use_count != 1u || f->values[extension->result].use_count != 1u) {
        return 0;
    }

    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst == load || inst == extension || inst == sum_step || inst == count_step ||
            inst == cursor_step || inst == test) {
            continue;
        }

        if (inst->op != IR_CONST || f->values[inst->result].use_count != 1u ||
            (inst->result != count_step->ops[1] &&
             (test->op != IR_CMP || inst->result != test->ops[1]))) {
            return 0;
        }
    }

    reduce = ir_inst_create(f, IR_BYTE_SUM, IR_U16, AS_NONE);
    reduce->ops[0] = base;
    reduce->ops[1] = entry->items[count_index];
    reduce->ops[2] = entry->items[sum_index];
    reduce->op_count = 3;
    ir_block_insert_before(pre, pre->last, reduce);
    f->values[reduce->result].def_block = pre->id;
    ir_func_replace_all_uses(f, next_sum, reduce->result);
    pre->last->u.br.target = branch->u.cond_br.false_target;
    pre->last->u.br.args = exit;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

static const IrInst *fixed_indexed_byte_load(const IrFunc *f, const IrBlock *body,
                                              const IrInst *extension, IrValId index,
                                              unsigned limit, const IrInst **address)
{
    const IrInst *load, *base;

    if (!extension || extension->block_id != body->id || extension->op != IR_ZEXT ||
        f->values[extension->result].use_count != 1u) {
        return NULL;
    }

    load = f->values[extension->ops[0]].def_inst;

    if (!load || load->block_id != body->id || load->op != IR_LOAD || load->type != IR_U8 ||
        load->u.mem.access_bytes != 1u || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u) {
        return NULL;
    }

    *address = f->values[load->ops[0]].def_inst;

    if (!*address || (*address)->block_id != body->id || (*address)->op != IR_PTR_ADD ||
        (*address)->addr_space != AS_NEAR || (*address)->op_count != 2u ||
        (*address)->ops[1] != index || (*address)->u.ptr_add.scale != 1u ||
        (*address)->u.ptr_add.imm_offset != 0 || f->values[(*address)->result].use_count != 1u) {
        return NULL;
    }

    base = f->values[(*address)->ops[0]].def_inst;

    if (!f->parser || !base || base->op != IR_SYM_ADDR || base->addr_space != AS_NEAR ||
        base->block_id == body->id || !base->u.sym.sym || base->u.sym.offset < 0 ||
        (uint64_t)base->u.sym.offset + limit > ast_type_width(f->parser, base->u.sym.sym->type)) {
        return NULL;
    }

    return load;
}

// Fixed indexed reductions can bypass their index loop without introducing a pointer induction
static int select_fixed_indexed_byte_sum(IrFunc *f, IrBlock *body, IrBlock *pre)
{
    IrInst *branch = body->last;
    const IrValList *back = &branch->u.cond_br.true_args;
    IrValList *entry = &pre->last->u.br.args;
    IrValList exit = branch->u.cond_br.false_args;
    IrInst *test = f->values[branch->ops[0]].def_inst;
    IrInst *step;
    const IrInst *add, *term, *product = NULL;
    const IrInst *extension[2] = {0}, *load[2] = {0}, *address[2] = {0};
    unsigned load_count = 1u;
    IrValId index, seed, sum, count;
    unsigned index_lane, sum_lane;
    int32_t limit, initial, stride;
    IrInst *reduce;

    if (!test || test->block_id != body->id || test->op != IR_CMP || test->u.cmp.pred != IR_CMP_ULT ||
        !is_const_i16(f, test->ops[1], &limit) || limit < 1) {
        return 0;
    }

    step = f->values[test->ops[0]].def_inst;

    if (!step || step->block_id != body->id || step->op != IR_ADD || step->type != IR_U16 ||
        !is_const_i16(f, step->ops[1], &stride) || stride != 1) {
        return 0;
    }

    index = step->ops[0];

    if (!f->values[index].is_param || f->values[index].def_block != body->id) {
        return 0;
    }

    index_lane = f->values[index].def_param_index;
    sum_lane = !index_lane;
    seed = body->params[sum_lane];
    sum = back->items[sum_lane];
    add = f->values[sum].def_inst;

    if (back->items[index_lane] != step->result ||
        !is_const_i16(f, entry->items[index_lane], &initial) || initial != 0 ||
        !add || add->block_id != body->id || add->op != IR_ADD || add->type != IR_U16 ||
        (add->ops[0] != seed && add->ops[1] != seed)) {
        return 0;
    }

    term = f->values[add->ops[add->ops[0] == seed]].def_inst;

    if (term && term->op == IR_MUL && term->type == IR_U16 && term->block_id == body->id &&
        f->values[term->result].use_count == 1u && limit <= (int32_t)INT16_MAX + 1) {
        product = term;
        load_count = 2u;
        extension[0] = f->values[term->ops[0]].def_inst;
        extension[1] = f->values[term->ops[1]].def_inst;
    } else {
        extension[0] = term;
    }

    for (unsigned i = 0; i < load_count; ++i) {
        load[i] = fixed_indexed_byte_load(f, body, extension[i], index, (unsigned)limit, &address[i]);

        if (!load[i]) {
            return 0;
        }
    }

    if (f->values[index].use_count != load_count + 1u || f->values[step->result].use_count != 2u ||
        f->values[test->result].use_count != 1u || f->values[seed].use_count != 1u) {
        return 0;
    }

    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        if (inst != test && inst != step && inst != address[0] && inst != load[0] &&
            inst != extension[0] && inst != address[1] && inst != load[1] &&
            inst != extension[1] && inst != product && inst != add &&
            (inst->op != IR_CONST || f->values[inst->result].use_count != 1u ||
             (inst->result != test->ops[1] && inst->result != step->ops[1]))) {
            return 0;
        }
    }

    if (product) {
        IrValId last = const_before_branch(f, pre, IR_U16, (uint16_t)(limit - 1));
        IrValId zero = const_before_branch(f, pre, IR_I16, 0);
        IrValId signed_step = insert_count_op(f, body, test, IR_ZEXT, IR_I16,
                                              step->result, IR_VAL_NONE);

        // The unsigned sum is independent of visit order, and only the final decrement is negative
        entry->items[index_lane] = last;
        step->op = IR_SUB;
        test->u.cmp.pred = IR_CMP_SGE;
        test->ops[0] = signed_step;
        test->ops[1] = zero;
        return 1;
    }

    count = const_before_branch(f, pre, IR_U16, (uint16_t)limit);
    reduce = ir_inst_create(f, IR_BYTE_SUM, IR_U16, AS_NONE);
    reduce->ops[0] = address[0]->ops[0];
    reduce->ops[1] = count;
    reduce->ops[2] = entry->items[sum_lane];
    reduce->op_count = 3u;
    ir_block_insert_before(pre, pre->last, reduce);
    f->values[reduce->result].def_block = pre->id;
    ir_func_replace_all_uses(f, sum, reduce->result);
    pre->last->u.br.target = branch->u.cond_br.false_target;
    pre->last->u.br.args = exit;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

int ir_select_byte_sum(IrFunc *f)
{
    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *body = f->blocks[i];
        IrBlock *pre;
        const IrInst *branch = body->last;

        if (body->pred_count != 2u || (body->param_count != 2u && body->param_count != 3u) ||
            !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != i ||
            branch->u.cond_br.false_target == i || branch->u.cond_br.true_args.count != body->param_count) {
            continue;
        }

        pre = f->blocks[body->preds[body->preds[0] == i ? 1u : 0u]];

        if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != i ||
            pre->last->u.br.args.count != body->param_count) {
            continue;
        }

        if (body->param_count == 2u ? select_fixed_indexed_byte_sum(f, body, pre)
                                    : select_rotated_byte_sum(f, body, pre)) {
            return 1;
        }
    }

    return 0;
}

static int adjacent_pass_entry_is_nonzero(const IrFunc *f, const IrBlock *pre, IrValId count)
{
    const IrInst *branch, *test;
    int32_t zero;

    if (f->values[count].known.valid && f->values[count].known.umin > 0u) {
        return 1;
    }

    if (pre->pred_count != 1u) {
        return 0;
    }

    branch = f->blocks[pre->preds[0]]->last;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != pre->id ||
        branch->u.cond_br.false_target == pre->id) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;
    return test && test->ops[0] == count &&
           (test->op == IR_BOOL || (test->op == IR_CMP && test->u.cmp.pred == IR_CMP_NE &&
                                    is_const_i16(f, test->ops[1], &zero) && zero == 0));
}

// A swap leaves the larger byte in the next slot, so the next comparison can reuse it
static int select_adjacent_byte_pass(IrFunc *f, IrBlock *head)
{
    const IrInst *guard = head->last;
    const IrInst *test, *extend, *low_addr, *low, *high_addr, *high, *cmp;
    const IrInst *low_store, *high_store, *increment, *base;
    IrBlock *read, *swap, *step, *pre;
    IrInst *pass;
    IrValId index, widened, bound, next;
    int rotated;
    uint64_t max;
    int32_t literal;

    if (head->param_count != 1u || head->pred_count != 2u || !guard || guard->op != IR_COND_BR) {
        return 0;
    }

    index = head->params[0];
    test = f->values[guard->ops[0]].def_inst;
    rotated = test && test->op == IR_CMP && test->u.cmp.pred == IR_CMP_UGT;
    read = rotated ? head : f->blocks[guard->u.cond_br.true_target];

    if (!read->last || read->last->op != IR_COND_BR ||
        read->last->u.cond_br.true_args.count || read->last->u.cond_br.false_args.count ||
        (!rotated && (read->pred_count != 1u || read->param_count))) {
        return 0;
    }

    low_addr = read->first;
    widened = index;

    if (rotated && low_addr->op == IR_ZEXT && low_addr->ops[0] == index) {
        widened = low_addr->result;
        low_addr = low_addr->next;
    } else if (!rotated) {
        if (!test || test->op != IR_CMP || test->u.cmp.pred != IR_CMP_ULT || test->next != guard ||
            guard->u.cond_br.true_args.count || guard->u.cond_br.false_args.count) {
            return 0;
        }

        widened = test->ops[0];
        extend = f->values[widened].def_inst;

        if (widened == index ? head->first != test :
            (!extend || extend->op != IR_ZEXT || extend != head->first || extend->ops[0] != index ||
             extend->next != test)) {
            return 0;
        }
    }

    if (read->inst_count != (rotated && widened != index ? 7u : 6u)) {
        return 0;
    }

    low = low_addr->next;
    high_addr = low->next;
    high = high_addr->next;
    cmp = high->next;

    if (low_addr->op != IR_PTR_ADD || low_addr->addr_space != AS_NEAR || low_addr->op_count != 2u ||
        low_addr->ops[1] != widened || low_addr->u.ptr_add.scale != 1u || low_addr->u.ptr_add.imm_offset != 0 ||
        high_addr->op != IR_PTR_ADD || high_addr->addr_space != AS_NEAR || high_addr->op_count != 1u ||
        high_addr->ops[0] != low_addr->result || high_addr->u.ptr_add.imm_offset != 1 ||
        low->op != IR_LOAD || low->type != IR_U8 || low->ops[0] != low_addr->result || low->u.mem.access_bytes != 1u ||
        high->op != IR_LOAD || high->type != IR_U8 || high->ops[0] != high_addr->result || high->u.mem.access_bytes != 1u ||
        cmp->op != IR_CMP || cmp->u.cmp.pred != IR_CMP_UGT ||
        cmp->ops[0] != low->result || cmp->ops[1] != high->result || read->last->ops[0] != cmp->result) {
        return 0;
    }

    base = f->values[low_addr->ops[0]].def_inst;

    if (!base || base->op != IR_SYM_ADDR || base->addr_space != AS_NEAR || !base->u.sym.sym ||
        base->u.sym.offset < 0 || base->block_id == head->id || base->block_id == read->id ||
        ast_volatile_type(base->u.sym.sym->type)) {
        return 0;
    }

    swap = f->blocks[read->last->u.cond_br.true_target];
    step = f->blocks[read->last->u.cond_br.false_target];

    if (swap->pred_count != 1u || swap->param_count || swap->inst_count != 3u ||
        swap->last->op != IR_BR || swap->last->u.br.target != step->id || swap->last->u.br.args.count ||
        step->pred_count != 2u || step->param_count || !step->last) {
        return 0;
    }

    if (rotated) {
        guard = step->last;

        if (guard->op != IR_COND_BR || guard->u.cond_br.true_target != head->id ||
            guard->u.cond_br.true_args.count != 1u || guard->u.cond_br.false_args.count) {
            return 0;
        }

        next = guard->u.cond_br.true_args.items[0];
        test = f->values[guard->ops[0]].def_inst;
    } else {
        if (step->last->op != IR_BR || step->last->u.br.target != head->id || step->last->u.br.args.count != 1u) {
            return 0;
        }

        next = step->last->u.br.args.items[0];
    }

    low_store = swap->first;
    high_store = low_store->next;

    if (low_store->op != IR_STORE || low_store->ops[0] != low_addr->result || low_store->ops[1] != high->result ||
        high_store->op != IR_STORE || high_store->ops[0] != high_addr->result || high_store->ops[1] != low->result ||
        low_store->u.mem.access_bytes != 1u || high_store->u.mem.access_bytes != 1u ||
        ((low->u.mem.flags | high->u.mem.flags | low_store->u.mem.flags | high_store->u.mem.flags) &
         (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    increment = f->values[next].def_inst;

    if (!increment || step->first != increment || increment->op != IR_ADD || increment->ops[0] != index ||
        !is_const_i16(f, increment->ops[1], &literal) || literal != 1) {
        return 0;
    }

    if (rotated) {
        const IrInst *after = increment->next;
        IrValId tested = next;

        if (after->op == IR_ZEXT && after->ops[0] == next && f->values[after->result].use_count == 1u) {
            tested = after->result;
            after = after->next;
        }

        if (!test || after != test || test->op != IR_CMP || test->u.cmp.pred != IR_CMP_ULT ||
            test->ops[0] != tested || test->next != guard) {
            return 0;
        }
    } else if (increment->next != step->last) {
        return 0;
    }

    bound = test->ops[1];

    if (f->values[bound].def_block == head->id || f->values[bound].def_block == step->id ||
        (f->values[bound].type != IR_U16 && f->values[bound].type != IR_I16)) {
        return 0;
    }

    pre = f->blocks[head->preds[head->preds[0] == step->id ? 1u : 0u]];

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != head->id ||
        pre->last->u.br.args.count != 1u || !is_const_i16(f, pre->last->u.br.args.items[0], &literal) ||
        literal != 0) {
        return 0;
    }

    if (rotated && !adjacent_pass_entry_is_nonzero(f, pre, bound)) {
        return 0;
    }

    max = ir_unsigned_max_at(f, bound, pre->id);

    if ((f->values[index].type != IR_U8 && f->values[index].type != IR_U16) ||
        max > (f->values[index].type == IR_U8 ? UINT64_C(255) : UINT64_C(65535)) ||
        (uint64_t)base->u.sym.offset + max >= ast_type_width(f->parser, base->u.sym.sym->type) ||
        f->values[index].use_count != (!rotated && widened == index ? 3u : 2u) ||
        (widened != index && f->values[widened].use_count != (rotated ? 1u : 2u)) ||
        f->values[low_addr->result].use_count != 3u || f->values[high_addr->result].use_count != 2u ||
        f->values[low->result].use_count != 2u || f->values[high->result].use_count != 2u ||
        f->values[test->result].use_count != 1u || f->values[cmp->result].use_count != 1u ||
        f->values[increment->result].use_count != (rotated ? 2u : 1u)) {
        return 0;
    }

    pass = ir_inst_create(f, IR_ADJACENT_BYTE_PASS, IR_VOID, AS_NONE);
    pass->ops[0] = base->result;
    pass->ops[1] = bound;
    pass->op_count = 2u;
    ir_block_insert_before(pre, pre->last, pass);
    pre->last->u.br.target = guard->u.cond_br.false_target;
    pre->last->u.br.args = (IrValList){0};
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

int ir_select_adjacent_byte_pass(IrFunc *f)
{
    ir_func_rebuild_cfg(f);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    for (IrBlockId i = 0; i < f->block_count; ++i) {
        if (f->blocks[i]->loop_depth && select_adjacent_byte_pass(f, f->blocks[i])) {
            return 1;
        }
    }

    return 0;
}

static int uses_outside_block(const IrFunc *f, const IrBlock *body, IrValId value)
{
    for (uint32_t i = 0; i < f->block_count; ++i) {
        if (i == body->id) {
            continue;
        }

        for (const IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            if (ir_inst_uses_value(inst, value)) {
                return 1;
            }
        }
    }

    return 0;
}

static IrValId strip_zero_extensions(const IrFunc *f, IrValId value)
{
    const IrInst *inst = f->values[value].def_inst;

    while (inst && inst->op == IR_ZEXT) {
        value = inst->ops[0];
        inst = f->values[value].def_inst;
    }

    return value;
}

// A zero byte adds zero, so the replacement can also run on the old bypass edge
static void drop_empty_bit_count_guard(IrFunc *f, const IrBlock *pre, IrBlockId exit_target,
                                       const IrValList *exit, IrValId byte, IrValId seed, IrValId next_sum)
{
    IrBlock *guard;
    const IrInst *branch, *test;
    const IrValList *zero;
    int32_t literal;

    if (pre->pred_count != 1u || pre->param_count || pre->first != pre->last) {
        return;
    }

    guard = f->blocks[pre->preds[0]];
    branch = guard->last;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != pre->id ||
        branch->u.cond_br.false_target != exit_target || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count != exit->count) {
        return;
    }

    test = f->values[branch->ops[0]].def_inst;
    zero = &branch->u.cond_br.false_args;

    if (!test || (test->op != IR_BOOL && (test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
        !is_const_i16(f, test->ops[1], &literal) || literal != 0)) ||
        strip_zero_extensions(f, test->ops[0]) != byte) {
        return;
    }

    for (uint32_t i = 0; i < exit->count; ++i) {
        IrValId unchanged = exit->items[i] == next_sum ? seed : exit->items[i];

        if (zero->items[i] != unchanged) {
            return;
        }
    }

    ir_block_remove(guard, guard->last);
    ir_build_br(f, guard, pre->id, NULL, 0);
}

static int collapse_byte_bit_count(IrFunc *f, IrBlock *body, IrBlock *pre, const IrInst *test)
{
    IrInst *branch = body->last;
    IrValList exit = branch->u.cond_br.false_args;
    const IrValList *back = &branch->u.cond_br.true_args;
    IrValId byte, accum, next_byte, next_sum, shifted, tested, addend, total, bits, input, seed;
    const IrInst *shift, *increase, *mask, *condition;
    unsigned byte_index, accum_index;
    int32_t literal;

    byte_index = f->values[body->params[0]].type == IR_U8 ? 0u : 1u;
    accum_index = !byte_index;
    byte = body->params[byte_index];
    accum = body->params[accum_index];
    next_byte = back->items[byte_index];
    next_sum = back->items[accum_index];
    shift = f->values[next_byte].def_inst;
    increase = f->values[next_sum].def_inst;

    if (f->values[byte].type != IR_U8 || ir_type_bytes(f->values[accum].type) != 2u ||
        !shift || shift->block_id != body->id || !increase || increase->block_id != body->id ||
        increase->op != IR_ADD || increase->ops[0] != accum || increase->type != f->values[accum].type) {
        return 0;
    }

    shifted = next_byte;

    if (shift->op == IR_TRUNC) {
        shifted = shift->ops[0];
        shift = f->values[shifted].def_inst;
    }

    if (!shift || shift->block_id != body->id || shift->op != IR_LSHR ||
        strip_zero_extensions(f, shift->ops[0]) != byte ||
        !is_const_i16(f, shift->ops[1], &literal) || literal != 1) {
        return 0;
    }

    tested = test->ops[0];
    condition = f->values[tested].def_inst;

    if (condition && condition->op == IR_AND && condition->ops[0] == shifted &&
        is_const_i16(f, condition->ops[1], &literal) && literal == 255) {
        tested = shifted;
    }

    if (tested != next_byte && tested != shifted) {
        return 0;
    }

    addend = strip_zero_extensions(f, increase->ops[1]);
    mask = f->values[addend].def_inst;

    if (!mask || mask->op != IR_AND || strip_zero_extensions(f, mask->ops[0]) != byte ||
        !is_const_i16(f, mask->ops[1], &literal) || literal != 1) {
        return 0;
    }

    for (const IrInst *inst = body->first; inst != branch; inst = inst->next) {
        switch (inst->op) {
        case IR_ADD:
        case IR_AND:
        case IR_BOOL:
        case IR_CMP:
        case IR_CONST:
        case IR_LSHR:
        case IR_TRUNC:
        case IR_ZEXT:
            break;
        default:
            return 0;
        }

        if (inst->result != next_sum && uses_outside_block(f, body, inst->result)) {
            return 0;
        }
    }

    if (uses_outside_block(f, body, byte) || uses_outside_block(f, body, accum)) {
        return 0;
    }

    for (uint32_t i = 0; i < exit.count; ++i) {
        if (exit.items[i] != next_sum && f->values[exit.items[i]].def_block == body->id) {
            return 0;
        }
    }

    input = pre->last->u.br.args.items[byte_index];
    seed = pre->last->u.br.args.items[accum_index];
    drop_empty_bit_count_guard(f, pre, branch->u.cond_br.false_target, &exit, input, seed, next_sum);

    bits = insert_count_op(f, pre, pre->last, IR_POPCOUNT8, increase->type, input, IR_VAL_NONE);
    total = insert_count_op(f, pre, pre->last, IR_ADD, increase->type, seed, bits);
    ir_func_replace_all_uses(f, next_sum, total);

    for (uint32_t i = 0; i < exit.count; ++i) {
        if (exit.items[i] == next_sum) {
            exit.items[i] = total;
        }
    }

    pre->last->u.br.target = branch->u.cond_br.false_target;
    pre->last->u.br.args = exit;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

int ir_collapse_counted_recurrences(IrFunc *f, const Parser *p)
{
    int uses_computed = 0;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *body = f->blocks[bi];
        IrInst *branch = body->last;
        const IrInst *test, *step;
        IrBlock *pre;
        IrValId count;
        unsigned index;
        int32_t literal;
        int changed;

        if (body->pred_count != 2u || body->param_count < 1u || body->param_count > 2u ||
            !branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target != bi ||
            branch->u.cond_br.false_target == bi ||
            branch->u.cond_br.true_args.count != body->param_count) {
            continue;
        }

        if (!uses_computed) {
            ir_func_recompute_uses(f);
            uses_computed = 1;
        }

        pre = f->blocks[body->preds[body->preds[0] == bi ? 1u : 0u]];
        test = f->values[branch->ops[0]].def_inst;

        if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != bi ||
            pre->last->u.br.args.count != body->param_count || !test ||
            test->block_id != bi || f->values[test->result].use_count != 1u ||
            (test->op != IR_BOOL && (test->op != IR_CMP || test->u.cmp.pred != IR_CMP_NE ||
             !is_const_i16(f, test->ops[1], &literal) || literal != 0))) {
            continue;
        }

        if (body->param_count == 2u && (!p || p->lut_synthesis_mode >= OPT_LUT_ALL) &&
            collapse_byte_bit_count(f, body, pre, test)) {
            ir_cfg_simplify(f);
            return 1;
        }

        step = f->values[test->ops[0]].def_inst;

        if (!step || step->op != IR_SUB || step->block_id != bi ||
            !is_const_i16(f, step->ops[1], &literal) || literal != 1 ||
            f->values[step->result].use_count != 2u) {
            continue;
        }

        count = step->ops[0];

        if (!f->values[count].is_param || f->values[count].def_block != bi ||
            ir_type_bytes(f->values[count].type) != 2u || f->values[count].use_count != 1u) {
            continue;
        }

        index = f->values[count].def_param_index;

        if (branch->u.cond_br.true_args.items[index] != step->result) {
            continue;
        }

        changed = body->param_count == 2u ? collapse_counted_increment(f, body, pre, test, step, index)
                                          : collapse_counted_doubling(f, body, pre, test, step);

        if (changed) {
            ir_cfg_simplify(f);
            return 1;
        }
    }

    return 0;
}

int ir_unroll_short_loops(IrFunc *f)
{
    enum { MAX_PARAMS = 4, MAX_INSTS = 16 };
    uint32_t i;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    if (eval_pure_const_loop(f)) {
        return 1;
    }

    if (promote_loop_globals(f)) {
        return 1;
    }

    if (promote_loop_fields(f)) {
        return 1;
    }

    if (unroll_small_constant_loop(f, 0u)) {
        return 1;
    }

    for (i = 0; i < f->block_count; ++i) {
        IrBlock *body = f->blocks[i];
        IrBlock *pre;
        IrInst *branch = body->last;
        const IrInst *inst;
        IrValList *enter;
        IrValList back, exit_args;
        IrBlockId exit_id;
        unsigned trips, reads = 0;

        // Eliminate pure 2-block header-tested empty counted loops (e.g. for (i = 0; i < 10; i++) continue;)
        if (body->pred_count == 2u && body->param_count == 1u &&
            branch && branch->op == IR_COND_BR &&
            branch->u.cond_br.true_target != i && branch->u.cond_br.false_target != i) {
            IrBlock *step_blk = f->blocks[branch->u.cond_br.true_target];

            if (step_blk->pred_count == 1u && step_blk->preds[0] == i &&
                step_blk->last && step_blk->last->op == IR_BR &&
                step_blk->last->u.br.target == i && step_blk->last->u.br.args.count == 1u) {
                IrBlockId pre_id = body->preds[body->preds[0] == step_blk->id ? 1u : 0u];
                IrBlock *pre2 = f->blocks[pre_id];

                if (pre2->last && pre2->last->op == IR_BR &&
                    pre2->last->u.br.target == i && pre2->last->u.br.args.count == 1u) {
                    IrValId iv = body->params[0];
                    IrType iv_t = f->values[iv].type;
                    IrValId init_v = pre2->last->u.br.args.items[0];
                    IrValId next_v = step_blk->last->u.br.args.items[0];
                    const IrInst *init_c = f->values[init_v].is_param ? NULL : f->values[init_v].def_inst;
                    const IrInst *step_i = f->values[next_v].is_param ? NULL : f->values[next_v].def_inst;
                    const IrInst *cmp_i = f->values[branch->ops[0]].is_param
                                              ? NULL
                                              : f->values[branch->ops[0]].def_inst;
                    int all_pure = 1;

                    for (inst = body->first; inst != branch; inst = inst->next) {
                        if (inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_CMP &&
                            inst->op != IR_CONST && inst->op != IR_ZEXT && inst->op != IR_SEXT &&
                            inst->op != IR_TRUNC && inst->op != IR_NOP && inst->op != IR_INLINE_MARK) {
                            all_pure = 0;
                            break;
                        }
                    }

                    for (inst = step_blk->first; all_pure && inst != step_blk->last; inst = inst->next) {
                        if (inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_CMP &&
                            inst->op != IR_CONST && inst->op != IR_ZEXT && inst->op != IR_SEXT &&
                            inst->op != IR_TRUNC && inst->op != IR_NOP && inst->op != IR_INLINE_MARK) {
                            all_pure = 0;
                            break;
                        }
                    }

                    if (all_pure && ir_type_is_int(iv_t) && ir_type_bytes(iv_t) <= 2u &&
                        init_c && init_c->op == IR_CONST &&
                        step_i && (step_i->op == IR_ADD || step_i->op == IR_SUB) && step_i->ops[0] == iv &&
                        !f->values[step_i->ops[1]].is_param && f->values[step_i->ops[1]].def_inst &&
                        f->values[step_i->ops[1]].def_inst->op == IR_CONST &&
                        cmp_i && cmp_i->op == IR_CMP && cmp_i->ops[0] == iv &&
                        !f->values[cmp_i->ops[1]].is_param && f->values[cmp_i->ops[1]].def_inst &&
                        f->values[cmp_i->ops[1]].def_inst->op == IR_CONST) {
                        uint64_t mask = (1ULL << ir_type_bits(iv_t)) - 1ULL;
                        uint64_t init_u = init_c->u.imm.u64 & mask;
                        uint64_t lim_u = f->values[cmp_i->ops[1]].def_inst->u.imm.u64 & mask;
                        int64_t delta = (int64_t)(int16_t)(f->values[step_i->ops[1]].def_inst->u.imm.u64 & mask);
                        int ok = 0;
                        uint64_t final_u = lim_u;

                        if (step_i->op == IR_SUB) {
                            delta = -delta;
                        }

                        if (delta == 1 && cmp_i->u.cmp.pred == IR_CMP_ULT && init_u < lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        } else if (delta == 1 && cmp_i->u.cmp.pred == IR_CMP_SLT &&
                                   ir_type_bits(iv_t) == 16u && (int16_t)init_u < (int16_t)lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        } else if (delta == -1 && cmp_i->u.cmp.pred == IR_CMP_SGE &&
                                   ir_type_bits(iv_t) == 16u && (int16_t)init_u >= (int16_t)lim_u &&
                                   (int16_t)lim_u > -32768) {
                            ok = 1;
                            final_u = (uint64_t)(uint16_t)((int16_t)lim_u - 1);
                        } else if (delta > 0 && cmp_i->u.cmp.pred == IR_CMP_ULT && init_u < lim_u) {
                            uint64_t trips_u = (lim_u - init_u + (uint64_t)delta - 1ULL) / (uint64_t)delta;

                            if (init_u + trips_u * (uint64_t)delta <= mask) {
                                ok = 1;
                                final_u = (init_u + trips_u * (uint64_t)delta) & mask;
                            }
                        }

                        if (ok) {
                            IrValList ex_args = branch->u.cond_br.false_args;
                            IrBlockId ex_id = branch->u.cond_br.false_target;
                            IrInst *final_c = ir_inst_create(f, IR_CONST, iv_t, AS_NONE);

                            final_c->u.imm.u64 = final_u;
                            ir_block_insert_before(pre2, pre2->last, final_c);
                            f->values[final_c->result].def_block = pre2->id;

                            for (uint32_t k = 0; k < ex_args.count; ++k) {
                                if (ex_args.items[k] == iv) {
                                    ex_args.items[k] = final_c->result;
                                }
                            }

                            branch->op = IR_BR;
                            branch->op_count = 0;
                            branch->u.br.target = ex_id;
                            branch->u.br.args = ex_args;
                            ir_func_replace_all_uses(f, iv, final_c->result);
                            f->cfg_valid = 0;
                            f->dom_valid = 0;
                            return 1;
                        }
                    }
                }
            }
        }

        if (body->pred_count != 2u || !body->param_count || body->param_count > MAX_PARAMS ||
            !branch || branch->op != IR_COND_BR ||
            branch->u.cond_br.true_target != i || branch->u.cond_br.false_target == i) {
            continue;
        }

        pre = f->blocks[body->preds[body->preds[0] == i ? 1u : 0u]];

        if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != i) {
            continue;
        }

        // Eliminate pure 1-block rotated empty counted loops (e.g. for (i = a; i < b; i++) ;)
        if (body->param_count == 1u && pre->last->u.br.args.count == 1u &&
            branch->u.cond_br.true_args.count == 1u) {
            IrValId iv = body->params[0];
            IrType iv_t = f->values[iv].type;
            IrValId init_v = pre->last->u.br.args.items[0];
            IrValId next_v = branch->u.cond_br.true_args.items[0];
            const IrInst *init_c = f->values[init_v].is_param ? NULL : f->values[init_v].def_inst;
            const IrInst *step_i = f->values[next_v].is_param ? NULL : f->values[next_v].def_inst;
            const IrInst *cmp_i = f->values[branch->ops[0]].is_param
                                      ? NULL
                                      : f->values[branch->ops[0]].def_inst;
            int all_pure = 1;

            for (inst = body->first; inst != branch; inst = inst->next) {
                if (inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_CMP &&
                    inst->op != IR_CONST && inst->op != IR_ZEXT && inst->op != IR_SEXT &&
                    inst->op != IR_TRUNC && inst->op != IR_NOP && inst->op != IR_INLINE_MARK) {
                    all_pure = 0;
                    break;
                }
            }

            if (all_pure && ir_type_is_int(iv_t) && ir_type_bytes(iv_t) <= 2u &&
                init_c && init_c->op == IR_CONST &&
                step_i && (step_i->op == IR_ADD || step_i->op == IR_SUB) && step_i->ops[0] == iv &&
                !f->values[step_i->ops[1]].is_param && f->values[step_i->ops[1]].def_inst &&
                f->values[step_i->ops[1]].def_inst->op == IR_CONST &&
                cmp_i && cmp_i->op == IR_CMP &&
                !f->values[cmp_i->ops[1]].is_param && f->values[cmp_i->ops[1]].def_inst &&
                f->values[cmp_i->ops[1]].def_inst->op == IR_CONST) {
                IrValId cmp_lhs = cmp_i->ops[0];
                const IrInst *lhs_d = f->values[cmp_lhs].is_param ? NULL : f->values[cmp_lhs].def_inst;

                if (cmp_lhs != next_v && lhs_d &&
                    (lhs_d->op == IR_ZEXT || lhs_d->op == IR_SEXT) &&
                    lhs_d->op_count == 1u && lhs_d->ops[0] == next_v &&
                    ir_type_bits(f->values[cmp_lhs].type) == ir_type_bits(iv_t)) {
                    cmp_lhs = next_v;
                }

                if (cmp_lhs == next_v) {
                    uint64_t mask = (1ULL << ir_type_bits(iv_t)) - 1ULL;
                    uint64_t init_u = init_c->u.imm.u64 & mask;
                    uint64_t lim_u = cmp_i->ops[1] < f->value_count
                                         ? (f->values[cmp_i->ops[1]].def_inst->u.imm.u64 & mask)
                                         : 0ULL;
                    int64_t delta = (int64_t)(int16_t)(f->values[step_i->ops[1]].def_inst->u.imm.u64 & mask);
                    int ok = 0;
                    uint64_t final_u = lim_u;

                    if (step_i->op == IR_SUB) {
                        delta = -delta;
                    }

                    if (delta == 1) {
                        if (cmp_i->u.cmp.pred == IR_CMP_ULT && init_u < lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        } else if (cmp_i->u.cmp.pred == IR_CMP_NE && init_u != lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        } else if (cmp_i->u.cmp.pred == IR_CMP_SLT && ir_type_bits(iv_t) == 16u &&
                                   (int16_t)init_u < (int16_t)lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        }
                    } else if (delta == -1) {
                        if (cmp_i->u.cmp.pred == IR_CMP_SGE && ir_type_bits(iv_t) == 16u &&
                            (int16_t)init_u >= (int16_t)lim_u && (int16_t)lim_u > -32768) {
                            ok = 1;
                            final_u = (uint64_t)(uint16_t)((int16_t)lim_u - 1);
                        } else if (cmp_i->u.cmp.pred == IR_CMP_SGT && ir_type_bits(iv_t) == 16u &&
                                   (int16_t)init_u > (int16_t)lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        } else if (cmp_i->u.cmp.pred == IR_CMP_NE && init_u != lim_u) {
                            ok = 1;
                            final_u = lim_u;
                        }
                    } else if (delta > 0 && cmp_i->u.cmp.pred == IR_CMP_ULT && init_u < lim_u) {
                        uint64_t trips_u = (lim_u - init_u + (uint64_t)delta - 1ULL) / (uint64_t)delta;

                        if (init_u + trips_u * (uint64_t)delta <= mask) {
                            ok = 1;
                            final_u = (init_u + trips_u * (uint64_t)delta) & mask;
                        }
                    }

                    if (ok) {
                        IrValList ex_args = branch->u.cond_br.false_args;
                        IrBlockId ex_id = branch->u.cond_br.false_target;
                        IrInst *final_c = ir_inst_create(f, IR_CONST, iv_t, AS_NONE);

                        final_c->u.imm.u64 = final_u;
                        ir_block_insert_before(pre, pre->last, final_c);
                        f->values[final_c->result].def_block = pre->id;

                        for (uint32_t k = 0; k < ex_args.count; ++k) {
                            if (ex_args.items[k] == next_v) {
                                ex_args.items[k] = final_c->result;
                            } else if (ex_args.items[k] == iv) {
                                IrInst *prev_c = ir_inst_create(f, IR_CONST, iv_t, AS_NONE);

                                prev_c->u.imm.u64 = (uint64_t)((int64_t)final_u - delta) & mask;
                                ir_block_insert_before(pre, pre->last, prev_c);
                                f->values[prev_c->result].def_block = pre->id;
                                ex_args.items[k] = prev_c->result;
                            }
                        }

                        branch->op = IR_BR;
                        branch->op_count = 0;
                        branch->u.br.target = ex_id;
                        branch->u.br.args = ex_args;
                        ir_func_replace_all_uses(f, next_v, final_c->result);
                        f->cfg_valid = 0;
                        f->dom_valid = 0;
                        return 1;
                    }
                }
            }
        }

        if (body->inst_count > MAX_INSTS) {
            continue;
        }

        if (unroll_short_pointer_fill(f, pre, body) ||
            flatten_short_rectangular_fill(f, pre, body) ||
            select_fixed_byte_copy(f, pre, body)) {
            return 1;
        }

        enter = &pre->last->u.br.args;
        trips = short_read_count(f, body, enter);

        if (trips < 2u) {
            continue;
        }

        for (inst = body->first; inst != branch; inst = inst->next) {
            if (inst->op == IR_LOAD && f->values[inst->ops[0]].type == IR_PTR24) {
                ++reads;
            } else if (inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_SHL &&
                       inst->op != IR_PTR_ADD && inst->op != IR_PTR_TO_INT && inst->op != IR_CMP &&
                       inst->op != IR_CONST && inst->op != IR_ZEXT && inst->op != IR_SEXT && inst->op != IR_TRUNC) {
                break;
            }
        }

        if (inst != branch || reads != 1u) {
            continue;
        }

        back = branch->u.cond_br.true_args;
        exit_args = branch->u.cond_br.false_args;
        exit_id = branch->u.cond_br.false_target;

        // Leave the final iteration in place so all its live results still reach the exit
        for (unsigned trip = 1; trip < trips; ++trip) {
            IrValId old[MAX_PARAMS + MAX_INSTS], fresh[MAX_PARAMS + MAX_INSTS];
            uint32_t n = body->param_count;

            memcpy(old, body->params, n * sizeof *old);
            memcpy(fresh, enter->items, n * sizeof *fresh);

            for (inst = body->first; inst != branch; inst = inst->next) {
                IrInst *copy = ir_inst_create(f, inst->op, inst->type, inst->addr_space);

                copy->u = inst->u;
                copy->op_count = inst->op_count;

                for (uint32_t k = 0; k < inst->op_count; ++k) {
                    copy->ops[k] = remap_val(inst->ops[k], old, fresh, n);
                }

                ir_block_insert_before(pre, pre->last, copy);
                f->values[copy->result].def_block = pre->id;
                old[n] = inst->result;
                fresh[n++] = copy->result;
            }

            for (uint32_t k = 0; k < enter->count; ++k) {
                enter->items[k] = remap_val(back.items[k], old, fresh, n);
            }
        }

        ir_block_remove(body, branch);
        ir_build_br(f, body, exit_id, exit_args.items, exit_args.count);
        ir_cfg_simplify(f);
        ir_dce(f);
        return 1;
    }

    return 0;
}

static int exact_binary32_loop_integer(const IrFunc *f, IrValId id, int32_t *integer)
{
    const IrInst *value = f->values[id].def_inst;
    float number;

    if (!value || value->op != IR_CONST || value->type != IR_F32) {
        return 0;
    }

    number = binary32_from_bits((uint32_t)value->u.imm.u64);

    if (!(number >= -16777216.0f && number <= 16777216.0f)) {
        return 0;
    }

    *integer = (int32_t)number;
    return number == *integer;
}

static int fold_exact_binary32_loop(IrFunc *f, IrBlock *loop)
{
    IrInst *repeat = loop->last;
    IrInst *step = loop->first;
    IrInst *test;
    IrBlock *preheader;
    IrBlock *entry = NULL;
    IrInst *guard = NULL;
    IrValId initial;
    IrValId exit_value;
    IrBlockId exit;
    IrCmpPred pred;
    int32_t first, bound, delta;
    int ascending;
    int64_t distance;
    int64_t stride;
    int64_t last;
    int unguarded = 0;

    while (step && (step->op == IR_INLINE_MARK || step->op == IR_NOP)) {
        step = step->next;
    }

    test = step ? step->next : NULL;

    while (test && (test->op == IR_INLINE_MARK || test->op == IR_NOP)) {
        test = test->next;
    }

    if (loop->param_count != 1u || loop->pred_count != 2u ||
        !step || step->type != IR_F32 || (step->op != IR_FADD && step->op != IR_FSUB) ||
        step->ops[0] != loop->params[0] || !test || test->op != IR_CMP ||
        test->next != repeat || repeat->op != IR_COND_BR || repeat->ops[0] != test->result ||
        repeat->u.cond_br.true_target != loop->id || repeat->u.cond_br.false_target == loop->id ||
        repeat->u.cond_br.true_args.count != 1u ||
        repeat->u.cond_br.true_args.items[0] != step->result ||
        test->ops[0] != step->result ||
        f->values[loop->params[0]].use_count != 1u || f->values[test->result].use_count != 1u) {
        return 0;
    }

    if (repeat->u.cond_br.false_args.count == 1u) {
        if (repeat->u.cond_br.false_args.items[0] != step->result ||
            f->values[step->result].use_count != 3u) {
            return 0;
        }
    } else if (repeat->u.cond_br.false_args.count != 0u) {
        return 0;
    }

    pred = test->u.cmp.pred;

    if (pred != IR_CMP_SLT && pred != IR_CMP_SLE && pred != IR_CMP_SGT && pred != IR_CMP_SGE) {
        return 0;
    }

    preheader = f->blocks[loop->preds[loop->preds[0] == loop->id ? 1u : 0u]];
    exit = repeat->u.cond_br.false_target;

    if (!preheader->last || preheader->last->op != IR_BR ||
        preheader->last->u.br.target != loop->id || preheader->last->u.br.args.count != 1u) {
        return 0;
    }

    initial = preheader->last->u.br.args.items[0];

    if (!exact_binary32_loop_integer(f, initial, &first) ||
        !exact_binary32_loop_integer(f, test->ops[1], &bound) ||
        !exact_binary32_loop_integer(f, step->ops[1], &delta)) {
        return 0;
    }

    if (repeat->u.cond_br.false_args.count == 1u &&
        preheader->pred_count == 1u && preheader->first == preheader->last) {
        const IrInst *initial_test;

        entry = f->blocks[preheader->preds[0]];
        guard = entry->last;

        if (!guard || guard->op != IR_COND_BR || guard->u.cond_br.true_target != preheader->id ||
            guard->u.cond_br.false_target != exit || guard->u.cond_br.true_args.count != 0u ||
            guard->u.cond_br.false_args.count != 1u || guard->u.cond_br.false_args.items[0] != initial) {
            return 0;
        }

        initial_test = f->values[guard->ops[0]].def_inst;

        if (!initial_test || initial_test->op != IR_CMP || initial_test->u.cmp.pred != pred ||
            initial_test->ops[0] != initial || initial_test->ops[1] != test->ops[1]) {
            return 0;
        }
    } else if (repeat->u.cond_br.false_args.count == 0u) {
        unguarded = 1;
    } else {
        return 0;
    }

    if (step->op == IR_FSUB) {
        delta = -delta;
    }

    ascending = pred == IR_CMP_SLT || pred == IR_CMP_SLE;
    distance = (ascending ? bound - first : first - bound) +
               (pred == IR_CMP_SLE || pred == IR_CMP_SGE);
    stride = ascending ? delta : -delta;

    if (unguarded) {
        float number;
        uint32_t bits;
        IrInst *final_c;

        if (distance <= 0 || stride <= 0) {
            return 0;
        }

        last = first + ((distance + stride - 1) / stride) * delta;

        if (last < -16777216 || last > 16777216) {
            return 0;
        }

        number = (float)last;
        memcpy(&bits, &number, sizeof bits);
        final_c = ir_inst_create(f, IR_CONST, IR_F32, AS_NONE);
        final_c->u.imm.u64 = bits;
        ir_block_insert_before(preheader, preheader->last, final_c);
        f->values[final_c->result].def_block = preheader->id;
        ir_func_replace_all_uses(f, step->result, final_c->result);
        ir_block_remove(preheader, preheader->last);
        ir_build_br(f, preheader, exit, NULL, 0u);
        return 1;
    }

    exit_value = initial;

    if (distance > 0) {
        float number;
        uint32_t bits;

        if (stride <= 0) {
            return 0;
        }

        last = first + ((distance + stride - 1) / stride) * delta;

        if (last < -16777216 || last > 16777216) {
            return 0;
        }

        number = (float)last;
        memcpy(&bits, &number, sizeof bits);
        ir_block_remove(entry, guard);
        exit_value = ir_build_const(f, entry, IR_F32, bits)->result;
    } else {
        // Preserve the original bits for a zero-trip loop, including negative zero
        ir_block_remove(entry, guard);
    }

    ir_build_br(f, entry, exit, &exit_value, 1u);
    return 1;
}

void ir_fold_exact_binary32_loops(IrFunc *f, const Parser *p)
{
    int changed;

    if (p && (p->no_strength_reduction || p->no_body_optimizations)) {
        return;
    }

    do {
        changed = 0;

        if (!f->cfg_valid) {
            ir_func_rebuild_cfg(f);
        }

        ir_func_recompute_uses(f);

        for (uint32_t i = 0; i < f->block_count; ++i) {
            if (fold_exact_binary32_loop(f, f->blocks[i])) {
                ir_dce(f);
                ir_cfg_simplify(f);
                changed = 1;
                break;
            }
        }
    } while (changed);
}

// Use one loop test for four stores when the whole strided fill fits its object
static int unroll_strided_word_fill(IrFunc *f, const Parser *p, const LoopInfo *loop)
{
    if (loop->block_count != 1u || loop->latch_count != 1u || loop->preheader == IR_BLOCK_NONE) {
        return 0;
    }

    IrBlock *body = f->blocks[loop->header];
    IrBlock *pre = f->blocks[loop->preheader];
    IrInst *back = body->last;
    IrInst *enter = pre->last;

    if (body->param_count != 2u || !back || back->op != IR_COND_BR ||
        back->u.cond_br.true_target != body->id || back->u.cond_br.true_args.count != 2u ||
        back->u.cond_br.false_target == body->id || !enter || enter->op != IR_BR ||
        enter->u.br.target != body->id || enter->u.br.args.count != 2u) {
        return 0;
    }

    unsigned pi = f->values[body->params[0]].type == IR_PTR16 ? 0u : 1u;
    unsigned ni = 1u - pi;
    IrValId cursor = body->params[pi];
    IrValId count = body->params[ni];
    IrType count_type = f->values[count].type;
    IrValId next_cursor = back->u.cond_br.true_args.items[pi];
    IrValId next_count = back->u.cond_br.true_args.items[ni];
    IrInst *step = f->values[next_cursor].def_inst;
    IrInst *dec = f->values[next_count].def_inst;
    IrInst *test = f->values[back->ops[0]].def_inst;
    const Symbol *object;
    int32_t offset, trips, one, fill;
    IrInst *store = NULL;

    if (f->values[cursor].type != IR_PTR16 || (count_type != IR_U16 && count_type != IR_I16) ||
        !step || step->op != IR_PTR_ADD || step->op_count != 1u || step->ops[0] != cursor ||
        step->u.ptr_add.imm_offset < 3 || step->u.ptr_add.imm_offset > 8 ||
        !dec || dec->op != IR_SUB || dec->op_count != 2u || dec->ops[0] != count ||
        !is_const_i16(f, dec->ops[1], &one) || one != 1 ||
        !test || test->op != IR_BOOL || test->ops[0] != next_count ||
        f->values[cursor].use_count != 2u || f->values[count].use_count != 1u ||
        f->values[next_cursor].use_count != 1u || f->values[next_count].use_count != 2u ||
        !is_const_i16(f, enter->u.br.args.items[ni], &trips) || trips < 16 || trips > 64 ||
        trips % 4 != 0 || !symbol_offset_of(f, enter->u.br.args.items[pi], &object, &offset)) {
        return 0;
    }

    int32_t stride = step->u.ptr_add.imm_offset;
    unsigned object_bytes = ast_type_width(p, object->type);

    if (!object->type.array || offset < 0 || object_bytes > UINT16_MAX ||
        (uint64_t)offset + (uint64_t)(trips - 1) * (unsigned)stride + 2u > object_bytes) {
        return 0;
    }

    for (IrInst *inst = body->first; inst != back; inst = inst->next) {
        if (inst == step || inst == dec || inst == test || inst->op == IR_CONST) {
            continue;
        }

        if (store || inst->op != IR_STORE || inst->ops[0] != cursor || inst->u.mem.access_bytes != 2u ||
            (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
            !is_const_i16(f, inst->ops[1], &fill)) {
            return 0;
        }

        store = inst;
    }

    if (!store) {
        return 0;
    }

    IrInst *after_store = store->next;

    for (int32_t i = 1; i < 4; ++i) {
        IrInst *address = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, step->addr_space);
        IrInst *write = ir_inst_create(f, IR_STORE, IR_VOID, AS_NONE);

        address->ops[0] = cursor;
        address->op_count = 1u;
        address->u.ptr_add.imm_offset = i * stride;
        address->u.ptr_add.scale = 1u;
        address->u.ptr_add.flags = IR_MEM_NOWRAP;
        ir_block_insert_before(body, after_store, address);
        f->values[address->result].def_block = body->id;
        write->u.mem = store->u.mem;
        write->ops[0] = address->result;
        write->ops[1] = store->ops[1];
        write->op_count = 2u;
        ir_block_insert_before(body, after_store, write);
    }

    step->u.ptr_add.imm_offset = 4 * stride;
    enter->u.br.args.items[ni] = const_before_branch(f, pre, count_type, (uint16_t)(trips / 4));
    return 1;
}

// Strength-reduce a sequential struct-array append like arr[count++] = ... into a stepped cursor
static int strength_reduce_append_cursors(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    if (!f || f->block_count < 2u || f->is_interrupt || !f->blocks[0]->last) {
        return 0;
    }

    // Require no calls or opaque writes that could observe or modify a global counter
    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;

        if (!b->reachable) {
            continue;
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL || inst->op == IR_INLINE_ASM ||
                inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
                inst->op == IR_BITFIELD_SET) {
                return 0;
            }

            if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                return 0;
            }

            if (inst->op == IR_STORE && !ir_resolve_sym_root(f, inst->ops[0])) {
                const IrValue *pv = &f->values[inst->ops[0]];

                if (pv->is_param || !pv->def_inst || pv->def_inst->op != IR_SLOT_ADDR) {
                    return 0;
                }
            }
        }
    }

    ir_func_recompute_uses(f);

    for (bi = 1u; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst;

        if (!b->reachable || b->loop_depth == 0) {
            continue;
        }

        for (inst = b->first; inst;) {
            IrInst *next_inst = inst->next;
            const IrValue *base_v;
            const IrInst *base_def;
            const Symbol *base_sym;
            const IrValue *idx_v;
            const IrInst *load_inst;
            const IrValue *cnt_ptr_v;
            const IrInst *cnt_ptr_def;
            const Symbol *counter_sym;
            const IrInst *add_inst = NULL;
            const IrInst *store_inst = NULL;
            const IrInst *init_store = NULL;
            const IrInst *scan;
            uint32_t obi;
            int valid = 1;

            if (inst->op != IR_PTR_ADD || inst->type != IR_PTR16 ||
                inst->addr_space != AS_NEAR || inst->op_count != 2u ||
                inst->u.ptr_add.imm_offset != 0 || inst->u.ptr_add.scale < 3u) {
                inst = next_inst;
                continue;
            }

            base_v = &f->values[inst->ops[0]];
            base_def = base_v->is_param ? NULL : base_v->def_inst;

            if (!base_def || base_def->op != IR_SYM_ADDR || base_def->block_id != 0u ||
                base_def->type != IR_PTR16 || base_def->addr_space != AS_NEAR ||
                !base_def->u.sym.sym) {
                inst = next_inst;
                continue;
            }

            base_sym = base_def->u.sym.sym->storage ? base_def->u.sym.sym->storage
                                                    : base_def->u.sym.sym;
            idx_v = &f->values[inst->ops[1]];
            load_inst = idx_v->is_param ? NULL : idx_v->def_inst;

            if (!load_inst || load_inst->op != IR_LOAD || load_inst->block_id != b->id ||
                ir_type_bytes(load_inst->type) != 2u ||
                (load_inst->u.mem.access_bytes && load_inst->u.mem.access_bytes != 2u) ||
                idx_v->use_count != 2u) {
                inst = next_inst;
                continue;
            }

            cnt_ptr_v = &f->values[load_inst->ops[0]];
            cnt_ptr_def = cnt_ptr_v->is_param ? NULL : cnt_ptr_v->def_inst;

            if (!cnt_ptr_def || cnt_ptr_def->op != IR_SYM_ADDR || !cnt_ptr_def->u.sym.sym ||
                cnt_ptr_def->u.sym.offset != 0) {
                inst = next_inst;
                continue;
            }

            counter_sym = cnt_ptr_def->u.sym.sym->storage ? cnt_ptr_def->u.sym.sym->storage
                                                          : cnt_ptr_def->u.sym.sym;

            if (counter_sym == base_sym) {
                inst = next_inst;
                continue;
            }

            // Locate the matching count + 1 and store back in the same block
            for (scan = load_inst->next; scan; scan = scan->next) {
                int32_t cval = 0;

                if (scan->op == IR_ADD && scan->op_count == 2u &&
                    f->values[scan->result].use_count == 1u &&
                    ((scan->ops[0] == load_inst->result && is_const_i16(f, scan->ops[1], &cval) && cval == 1) ||
                     (scan->ops[1] == load_inst->result && is_const_i16(f, scan->ops[0], &cval) && cval == 1))) {
                    add_inst = scan;
                } else if (add_inst && scan->op == IR_STORE && scan->ops[1] == add_inst->result &&
                           ir_resolve_sym_root(f, scan->ops[0]) == counter_sym &&
                           (!scan->u.mem.access_bytes || scan->u.mem.access_bytes == 2u)) {
                    const IrValue *spv = &f->values[scan->ops[0]];
                    const IrInst *spd = spv->is_param ? NULL : spv->def_inst;

                    if (spd && spd->op == IR_SYM_ADDR && spd->u.sym.offset == 0) {
                        store_inst = scan;
                        break;
                    }
                }
            }

            if (!add_inst || !store_inst) {
                inst = next_inst;
                continue;
            }

            // Verify counter_sym is zero-initialized in bb0 and touched nowhere else
            for (obi = 0; obi < f->block_count && valid; ++obi) {
                const IrBlock *ob = f->blocks[obi];

                if (!ob->reachable) {
                    continue;
                }

                for (scan = ob->first; scan; scan = scan->next) {
                    if (scan->op == IR_LOAD && ir_resolve_sym_root(f, scan->ops[0]) == counter_sym) {
                        if (scan != load_inst) {
                            valid = 0;
                            break;
                        }
                    } else if (scan->op == IR_STORE && ir_resolve_sym_root(f, scan->ops[0]) == counter_sym) {
                        if (scan == store_inst) {
                            continue;
                        }

                        if (obi == 0u && !init_store &&
                            (!scan->u.mem.access_bytes || scan->u.mem.access_bytes == 2u)) {
                            const IrValue *spv = &f->values[scan->ops[0]];
                            const IrInst *spd = spv->is_param ? NULL : spv->def_inst;
                            int32_t zval = -1;

                            if (spd && spd->op == IR_SYM_ADDR && spd->u.sym.offset == 0 &&
                                is_const_i16(f, scan->ops[1], &zval) && zval == 0) {
                                init_store = scan;
                                continue;
                            }
                        }

                        valid = 0;
                        break;
                    }
                }
            }

            if (!valid || !init_store) {
                inst = next_inst;
                continue;
            }

            {
                IrSlotId sid = ir_func_add_slot(f, "__append_cursor", 2u, 2u, IR_PTR16, AS_NEAR);
                IrBlock *entry = f->blocks[0];
                IrInst *entry_term = entry->last;
                IrInst *term = b->last;
                IrInst *init_cursor = ir_build_slot_store(f, entry, sid, 0, inst->ops[0], 0);
                IrInst *cur = ir_build_slot_load(f, b, IR_PTR16, AS_NEAR, sid, 0, 0);
                IrInst *stepped = ir_build_ptr_add(f, b, IR_PTR16, AS_NEAR, cur->result,
                                                   IR_VAL_NONE, (int32_t)inst->u.ptr_add.scale,
                                                   1u, 0);
                IrInst *save_cursor = ir_build_slot_store(f, b, sid, 0, stepped->result, 0);

                ir_block_remove(entry, init_cursor);
                ir_block_insert_before(entry, entry_term, init_cursor);

                ir_block_remove(b, cur);
                ir_block_insert_before(b, inst, cur);
                ir_block_remove(b, stepped);
                ir_block_insert_before(b, term, stepped);
                ir_block_remove(b, save_cursor);
                ir_block_insert_before(b, term, save_cursor);

                ir_func_replace_all_uses(f, inst->result, cur->result);
                ir_block_remove(b, inst);
                changed = 1;
                ir_func_recompute_uses(f);
            }

            inst = next_inst;
        }
    }

    if (changed) {
        ir_func_rebuild_cfg(f);
        ir_func_compute_doms(f);
        ir_mem2reg(f);
    }

    return changed;
}

static IrValId map_unswitch_val(IrValId v, const IrValId *val_map, uint32_t orig_vals)
{
    if (v != IR_VAL_NONE && v < orig_vals && val_map[v] != IR_VAL_NONE) {
        return val_map[v];
    }

    return v;
}

static IrBlockId map_unswitch_blk(IrBlockId b, const IrBlockId *blk_map, uint32_t orig_blks)
{
    if (b != IR_BLOCK_NONE && b < orig_blks && blk_map[b] != IR_BLOCK_NONE) {
        return blk_map[b];
    }

    return b;
}

// Calls keep their value fields outside the ordinary operand array
static void remap_unswitch_call(IrInst *inst, const IrValId *val_map, uint32_t orig_vals)
{
    inst->u.call.callee_val = map_unswitch_val(inst->u.call.callee_val, val_map, orig_vals);
    inst->u.call.sret_ptr = map_unswitch_val(inst->u.call.sret_ptr, val_map, orig_vals);

    for (uint32_t ai = 0; ai < inst->u.call.args.count; ++ai) {
        inst->u.call.args.items[ai] = map_unswitch_val(inst->u.call.args.items[ai], val_map, orig_vals);
    }
}

static int unswitch_value_in_loop(const IrFunc *f, const LoopInfo *lp, IrValId value)
{
    return value != IR_VAL_NONE && value < f->value_count &&
        f->values[value].def_block != IR_BLOCK_NONE &&
        f->values[value].def_block < f->block_count && lp->in_loop[f->values[value].def_block];
}

static void clone_block_insts_unswitch(IrFunc *f, const IrBlock *src, IrBlock *dst,
                                       IrValId *val_map, uint32_t orig_vals,
                                       const IrBlockId *blk_map, uint32_t orig_blks)
{
    for (const IrInst *orig = src->first; orig; orig = orig->next) {
        IrInst *copy = ir_inst_create(f, orig->op, orig->type, orig->addr_space);

        copy->op_count = orig->op_count;

        for (uint8_t oi = 0; oi < orig->op_count; ++oi) {
            copy->ops[oi] = map_unswitch_val(orig->ops[oi], val_map, orig_vals);
        }

        if (orig->op == IR_BR) {
            copy->u.br.target = map_unswitch_blk(orig->u.br.target, blk_map, orig_blks);
            memset(&copy->u.br.args, 0, sizeof copy->u.br.args);

            for (uint32_t ai = 0; ai < orig->u.br.args.count; ++ai) {
                ir_vallist_push(f, &copy->u.br.args,
                                map_unswitch_val(orig->u.br.args.items[ai], val_map, orig_vals));
            }
        } else if (orig->op == IR_COND_BR) {
            copy->u.cond_br.true_target = map_unswitch_blk(orig->u.cond_br.true_target, blk_map, orig_blks);
            copy->u.cond_br.false_target = map_unswitch_blk(orig->u.cond_br.false_target, blk_map, orig_blks);
            memset(&copy->u.cond_br.true_args, 0, sizeof copy->u.cond_br.true_args);
            memset(&copy->u.cond_br.false_args, 0, sizeof copy->u.cond_br.false_args);

            for (uint32_t ai = 0; ai < orig->u.cond_br.true_args.count; ++ai) {
                ir_vallist_push(f, &copy->u.cond_br.true_args,
                                map_unswitch_val(orig->u.cond_br.true_args.items[ai], val_map, orig_vals));
            }

            for (uint32_t ai = 0; ai < orig->u.cond_br.false_args.count; ++ai) {
                ir_vallist_push(f, &copy->u.cond_br.false_args,
                                map_unswitch_val(orig->u.cond_br.false_args.items[ai], val_map, orig_vals));
            }
        } else if (orig->op == IR_SWITCH) {
            copy->u.sw.default_target = map_unswitch_blk(orig->u.sw.default_target, blk_map, orig_blks);
            copy->u.sw.cases = NULL;
            copy->u.sw.case_count = 0;
            copy->u.sw.case_cap = 0;

            for (uint32_t ci = 0; ci < orig->u.sw.case_count; ++ci) {
                ir_switch_add_case(f, copy, orig->u.sw.cases[ci].value,
                                   map_unswitch_blk(orig->u.sw.cases[ci].target, blk_map, orig_blks));
            }
        } else if (orig->op == IR_CALL) {
            copy->u = orig->u;
            // Give the copy its own list before remapping any arguments
            copy->u.call.args = (IrValList){0};

            for (uint32_t ai = 0; ai < orig->u.call.args.count; ++ai) {
                ir_vallist_push(f, &copy->u.call.args, orig->u.call.args.items[ai]);
            }

            remap_unswitch_call(copy, val_map, orig_vals);
        } else {
            copy->u = orig->u;
        }

        ir_block_append(dst, copy);

        if (copy->result != IR_VAL_NONE) {
            f->values[copy->result].def_block = dst->id;

            if (orig->result != IR_VAL_NONE && orig->result < orig_vals) {
                val_map[orig->result] = copy->result;
            }
        }
    }
}

static int loop_values_escape(const IrFunc *f, const LoopInfo *lp)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];

        if (lp->in_loop[bi]) {
            continue;
        }

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            for (uint8_t oi = 0; oi < inst->op_count; ++oi) {
                IrValId v = inst->ops[oi];

                if (unswitch_value_in_loop(f, lp, v)) {
                    return 1;
                }
            }

            if (inst->op == IR_CALL) {
                if (unswitch_value_in_loop(f, lp, inst->u.call.callee_val) ||
                    unswitch_value_in_loop(f, lp, inst->u.call.sret_ptr)) {
                    return 1;
                }

                for (uint32_t ai = 0; ai < inst->u.call.args.count; ++ai) {
                    if (unswitch_value_in_loop(f, lp, inst->u.call.args.items[ai])) {
                        return 1;
                    }
                }
            } else if (inst->op == IR_BR) {
                for (uint32_t ai = 0; ai < inst->u.br.args.count; ++ai) {
                    IrValId v = inst->u.br.args.items[ai];

                    if (unswitch_value_in_loop(f, lp, v)) {
                        return 1;
                    }
                }
            } else if (inst->op == IR_COND_BR) {
                for (uint32_t ai = 0; ai < inst->u.cond_br.true_args.count; ++ai) {
                    IrValId v = inst->u.cond_br.true_args.items[ai];

                    if (unswitch_value_in_loop(f, lp, v)) {
                        return 1;
                    }
                }

                for (uint32_t ai = 0; ai < inst->u.cond_br.false_args.count; ++ai) {
                    IrValId v = inst->u.cond_br.false_args.items[ai];

                    if (unswitch_value_in_loop(f, lp, v)) {
                        return 1;
                    }
                }
            }
        }
    }

    return 0;
}

static void remap_block_vals_and_latch(IrBlock *b, const IrValId *val_map,
                                       uint32_t orig_vals, IrBlockId old_latch, IrBlockId new_latch)
{
    for (IrInst *inst = b->first; inst; inst = inst->next) {
        for (uint8_t oi = 0; oi < inst->op_count; ++oi) {
            inst->ops[oi] = map_unswitch_val(inst->ops[oi], val_map, orig_vals);
        }

        if (inst->op == IR_CALL) {
            remap_unswitch_call(inst, val_map, orig_vals);
        } else if (inst->op == IR_BR) {
            if (inst->u.br.target == old_latch) {
                inst->u.br.target = new_latch;
            }

            for (uint32_t ai = 0; ai < inst->u.br.args.count; ++ai) {
                inst->u.br.args.items[ai] = map_unswitch_val(inst->u.br.args.items[ai], val_map, orig_vals);
            }
        } else if (inst->op == IR_COND_BR) {
            if (inst->u.cond_br.true_target == old_latch) {
                inst->u.cond_br.true_target = new_latch;
            }

            if (inst->u.cond_br.false_target == old_latch) {
                inst->u.cond_br.false_target = new_latch;
            }

            for (uint32_t ai = 0; ai < inst->u.cond_br.true_args.count; ++ai) {
                inst->u.cond_br.true_args.items[ai] =
                    map_unswitch_val(inst->u.cond_br.true_args.items[ai], val_map, orig_vals);
            }

            for (uint32_t ai = 0; ai < inst->u.cond_br.false_args.count; ++ai) {
                inst->u.cond_br.false_args.items[ai] =
                    map_unswitch_val(inst->u.cond_br.false_args.items[ai], val_map, orig_vals);
            }
        } else if (inst->op == IR_SWITCH) {
            if (inst->u.sw.default_target == old_latch) {
                inst->u.sw.default_target = new_latch;
            }

            for (uint32_t ci = 0; ci < inst->u.sw.case_count; ++ci) {
                if (inst->u.sw.cases[ci].target == old_latch) {
                    inst->u.sw.cases[ci].target = new_latch;
                }
            }
        }
    }
}

static int block_has_disallowed_clone_op(const IrBlock *b)
{
    for (const IrInst *inst = b->first; inst; inst = inst->next) {
        if (inst->op == IR_INLINE_ASM || inst->op == IR_VA_START) {
            return 1;
        }
    }

    return 0;
}

static void mark_arm_region(const IrFunc *f, const LoopInfo *lp, IrBlockId start,
                            uint8_t *arm_id, uint8_t tag, int *overlap)
{
    uint32_t nb = f->block_count;
    IrBlockId *stack;
    uint32_t top = 0;

    if (!lp->in_loop[start] || start == lp->header || start == lp->latch) {
        return;
    }

    if (arm_id[start] != 0u) {
        if (arm_id[start] != tag) {
            *overlap = 1;
        }

        return;
    }

    stack = malloc((nb ? nb : 1u) * sizeof *stack);

    if (!stack) {
        *overlap = 1;
        return;
    }

    arm_id[start] = tag;
    stack[top++] = start;

    while (top > 0) {
        IrBlockId bid = stack[--top];
        const IrBlock *b = f->blocks[bid];

        for (uint32_t si = 0; si < b->succ_count; ++si) {
            IrBlockId succ = b->succs[si];

            if (!lp->in_loop[succ] || succ == lp->header || succ == lp->latch) {
                continue;
            }

            if (arm_id[succ] != 0u) {
                if (arm_id[succ] != tag) {
                    *overlap = 1;
                }

                continue;
            }

            arm_id[succ] = tag;
            stack[top++] = succ;
        }
    }

    free(stack);
}

// Unswitch loop-invariant branches: full clone for small loops, or zero-body-duplication header dispatch
static int unswitch_one_loop(IrFunc *f, const LoopInfo *lp)
{
    IrBlock *hdr;
    IrBlock *pre;
    IrBlock *latch;
    uint32_t total_insts = 0;
    int has_disallowed = 0;

    if (lp->latch_count != 1u || lp->preheader == IR_BLOCK_NONE || lp->header == lp->latch) {
        return 0;
    }

    hdr = f->blocks[lp->header];
    pre = f->blocks[lp->preheader];
    latch = f->blocks[lp->latch];

    if (!pre->last || pre->last->op != IR_BR || pre->last->u.br.target != hdr->id ||
        hdr->pred_count != 2u || !hdr->last || !latch->last) {
        return 0;
    }

    if (loop_values_escape(f, lp)) {
        return 0;
    }

    // 1. Header dispatch unswitching (zero body duplication for disjoint arms of IR_COND_BR or IR_SWITCH)
    if (hdr->inst_count <= 12u && latch->inst_count <= 12u && latch->param_count == 0u &&
        !block_has_disallowed_clone_op(hdr) && !block_has_disallowed_clone_op(latch) &&
        (hdr->last->op == IR_COND_BR || hdr->last->op == IR_SWITCH)) {
        IrValId disp_v = hdr->last->ops[0];
        int disp_inv = val_defined_outside_loop(f, disp_v, lp->in_loop);

        // Hoist a loop-invariant compare in the header into the preheader so it can be unswitched
        if (!disp_inv && disp_v != IR_VAL_NONE && disp_v < f->value_count &&
            !f->values[disp_v].is_param && f->values[disp_v].def_inst &&
            f->values[disp_v].def_inst->block_id == hdr->id &&
            f->values[disp_v].def_inst->op == IR_CMP &&
            f->values[disp_v].def_inst->op_count == 2u &&
            val_defined_outside_loop(f, f->values[disp_v].def_inst->ops[0], lp->in_loop) &&
            val_defined_outside_loop(f, f->values[disp_v].def_inst->ops[1], lp->in_loop)) {
            IrInst *cmp_i = f->values[disp_v].def_inst;

            ir_block_remove(hdr, cmp_i);
            ir_block_insert_before(pre, pre->last, cmp_i);
            f->values[disp_v].def_block = pre->id;
            disp_inv = 1;
        }

        if (disp_inv) {
            IrBlockId arms[16];
            uint32_t arm_count = 0;
            int ok = 1;

            if (hdr->last->op == IR_COND_BR) {
                IrBlockId t = hdr->last->u.cond_br.true_target;
                IrBlockId fl = hdr->last->u.cond_br.false_target;

                if (lp->in_loop[t] && lp->in_loop[fl] && t != fl &&
                    t != hdr->id && fl != hdr->id && t != latch->id && fl != latch->id &&
                    f->blocks[t]->param_count == 0u && f->blocks[fl]->param_count == 0u) {
                    arms[0] = t;
                    arms[1] = fl;
                    arm_count = 2u;
                } else {
                    ok = 0;
                }
            } else {
                IrBlockId def = hdr->last->u.sw.default_target;

                if (!lp->in_loop[def] || def == hdr->id || def == latch->id ||
                    f->blocks[def]->param_count != 0u) {
                    ok = 0;
                } else {
                    arms[arm_count++] = def;

                    for (uint32_t ci = 0; ci < hdr->last->u.sw.case_count; ++ci) {
                        IrBlockId tgt = hdr->last->u.sw.cases[ci].target;
                        uint32_t ai;

                        if (!lp->in_loop[tgt] || tgt == hdr->id || tgt == latch->id ||
                            f->blocks[tgt]->param_count != 0u) {
                            ok = 0;
                            break;
                        }

                        for (ai = 0; ai < arm_count; ++ai) {
                            if (arms[ai] == tgt) {
                                break;
                            }
                        }

                        if (ai == arm_count) {
                            if (arm_count >= 16u) {
                                ok = 0;
                                break;
                            }

                            arms[arm_count++] = tgt;
                        }
                    }
                }
            }

            if (ok && arm_count >= 2u) {
                uint32_t orig_blks = f->block_count;
                uint32_t orig_vals = f->value_count;
                uint8_t *arm_id = calloc(orig_blks, 1);
                int overlap = 0;

                if (!arm_id) {
                    return 0;
                }

                for (uint32_t ai = 0; ai < arm_count; ++ai) {
                    mark_arm_region(f, lp, arms[ai], arm_id, (uint8_t)(ai + 1u), &overlap);
                }

                // Verify no arm jumps directly back to header or uses values defined in another arm
                if (!overlap) {
                    for (uint32_t bi = 0; bi < orig_blks && !overlap; ++bi) {
                        if (arm_id[bi] != 0u) {
                            const IrBlock *b = f->blocks[bi];

                            for (uint32_t si = 0; si < b->succ_count; ++si) {
                                if (b->succs[si] == hdr->id) {
                                    overlap = 1;
                                    break;
                                }
                            }
                        }
                    }
                }

                if (!overlap) {
                    IrValId dispatch_val = hdr->last->ops[0];
                    IrOp dispatch_op = hdr->last->op;
                    IrSwitchCase *sw_cases = NULL;
                    uint32_t sw_count = 0;
                    IrBlockId arm_hdrs[16];
                    IrValList pre_args_copy;
                    IrValId *val_map = malloc((orig_vals ? orig_vals : 1u) * sizeof *val_map);
                    IrBlockId *blk_map = malloc((orig_blks ? orig_blks : 1u) * sizeof *blk_map);

                    if (!val_map || !blk_map) {
                        free(val_map);
                        free(blk_map);
                        free(arm_id);
                        return 0;
                    }

                    if (dispatch_op == IR_SWITCH) {
                        sw_count = hdr->last->u.sw.case_count;
                        sw_cases = malloc((sw_count ? sw_count : 1u) * sizeof *sw_cases);

                        if (!sw_cases) {
                            free(val_map);
                            free(blk_map);
                            free(arm_id);
                            return 0;
                        }

                        if (sw_count > 0) {
                            memcpy(sw_cases, hdr->last->u.sw.cases, sw_count * sizeof *sw_cases);
                        }
                    }

                    memset(&pre_args_copy, 0, sizeof pre_args_copy);

                    for (uint32_t pi = 0; pi < pre->last->u.br.args.count; ++pi) {
                        ir_vallist_push(f, &pre_args_copy, pre->last->u.br.args.items[pi]);
                    }

                    // Clone (hdr, latch) for each arm >= 1, leaving arm 0 on original (hdr, latch)
                    arm_hdrs[0] = hdr->id;

                    // Remove dispatch from hdr temporarily, replace with br arms[0]
                    ir_block_remove(hdr, hdr->last);
                    {
                        IrInst *br0 = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);

                        br0->u.br.target = arms[0];
                        memset(&br0->u.br.args, 0, sizeof br0->u.br.args);
                        ir_block_append(hdr, br0);
                    }

                    for (uint32_t ai = 1u; ai < arm_count; ++ai) {
                        IrBlock *chdr = ir_func_add_block(f, "unsw_hdr");
                        IrBlock *clatch = ir_func_add_block(f, "unsw_latch");

                        for (uint32_t vi = 0; vi < orig_vals; ++vi) {
                            val_map[vi] = IR_VAL_NONE;
                        }

                        for (uint32_t bi = 0; bi < orig_blks; ++bi) {
                            blk_map[bi] = IR_BLOCK_NONE;
                        }

                        blk_map[hdr->id] = chdr->id;
                        blk_map[latch->id] = clatch->id;

                        for (uint32_t pi = 0; pi < hdr->param_count; ++pi) {
                            IrValId op = hdr->params[pi];
                            IrValId np = ir_block_add_param(f, chdr, f->values[op].type, f->values[op].addr_space);

                            val_map[op] = np;
                        }

                        clone_block_insts_unswitch(f, hdr, chdr, val_map, orig_vals, blk_map, orig_blks);
                        chdr->last->u.br.target = arms[ai];
                        clone_block_insts_unswitch(f, latch, clatch, val_map, orig_vals, blk_map, orig_blks);

                        for (uint32_t bi = 0; bi < orig_blks; ++bi) {
                            if (arm_id[bi] == (uint8_t)(ai + 1u)) {
                                remap_block_vals_and_latch(f->blocks[bi], val_map, orig_vals,
                                                           latch->id, clatch->id);
                            }
                        }

                        arm_hdrs[ai] = chdr->id;
                    }

                    free(val_map);
                    free(blk_map);

                    // Rewrite preheader terminator to dispatch before entering the specialized loop
                    ir_block_remove(pre, pre->last);

                    if (dispatch_op == IR_COND_BR) {
                        IrInst *cbr = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);

                        cbr->ops[0] = dispatch_val;
                        cbr->op_count = 1u;
                        cbr->u.cond_br.true_target = arm_hdrs[0];
                        cbr->u.cond_br.false_target = arm_hdrs[1];
                        memset(&cbr->u.cond_br.true_args, 0, sizeof cbr->u.cond_br.true_args);
                        memset(&cbr->u.cond_br.false_args, 0, sizeof cbr->u.cond_br.false_args);

                        for (uint32_t pi = 0; pi < pre_args_copy.count; ++pi) {
                            ir_vallist_push(f, &cbr->u.cond_br.true_args, pre_args_copy.items[pi]);
                            ir_vallist_push(f, &cbr->u.cond_br.false_args, pre_args_copy.items[pi]);
                        }

                        ir_block_append(pre, cbr);
                    } else {
                        IrBlockId entry_blks[16];
                        IrInst *sw;

                        for (uint32_t ai = 0; ai < arm_count; ++ai) {
                            IrBlock *eb = ir_func_add_block(f, "unsw_pre");
                            IrInst *ebr = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);

                            ebr->u.br.target = arm_hdrs[ai];
                            memset(&ebr->u.br.args, 0, sizeof ebr->u.br.args);

                            for (uint32_t pi = 0; pi < pre_args_copy.count; ++pi) {
                                ir_vallist_push(f, &ebr->u.br.args, pre_args_copy.items[pi]);
                            }

                            ir_block_append(eb, ebr);
                            entry_blks[ai] = eb->id;
                        }

                        sw = ir_build_switch(f, pre, dispatch_val, entry_blks[0]);

                        for (uint32_t ci = 0; ci < sw_count; ++ci) {
                            IrBlockId tgt = entry_blks[0];

                            for (uint32_t ai = 0; ai < arm_count; ++ai) {
                                if (arms[ai] == sw_cases[ci].target) {
                                    tgt = entry_blks[ai];
                                    break;
                                }
                            }

                            ir_switch_add_case(f, sw, sw_cases[ci].value, tgt);
                        }
                    }

                    free(sw_cases);
                    free(arm_id);
                    f->cfg_valid = 0;
                    f->dom_valid = 0;
                    return 1;
                }

                free(arm_id);
            }
        }
    }

    // 2. Small-loop conditional unswitching (e.g. invariant `if (spill)` inside an 8-row loop)
    if (lp->block_count > 8u) {
        return 0;
    }

    for (uint32_t k = 0; k < lp->block_count; ++k) {
        const IrBlock *b = f->blocks[lp->blocks[k]];

        total_insts += b->inst_count;

        for (const IrInst *inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL || inst->op == IR_INLINE_ASM || inst->op == IR_SWITCH ||
                inst->op == IR_VA_START || inst->op == IR_SLOT_ADDR ||
                ir_type_is_float(inst->type)) {
                has_disallowed = 1;
            }

            for (uint32_t oi = 0; oi < inst->op_count; ++oi) {
                if (inst->ops[oi] < f->value_count &&
                    ir_type_is_float(f->values[inst->ops[oi]].type)) {
                    has_disallowed = 1;
                }
            }
        }
    }

    if (has_disallowed || total_insts > 24u) {
        return 0;
    }

    for (uint32_t k = 0; k < lp->block_count; ++k) {
        IrBlock *cb = f->blocks[lp->blocks[k]];

        if (!cb->last || cb->last->op != IR_COND_BR) {
            continue;
        }

        IrValId cond_v = cb->last->ops[0];
        IrBlockId t_tgt = cb->last->u.cond_br.true_target;
        IrBlockId f_tgt = cb->last->u.cond_br.false_target;

        if (!val_defined_outside_loop(f, cond_v, lp->in_loop) ||
            !lp->in_loop[t_tgt] || !lp->in_loop[f_tgt] || t_tgt == f_tgt) {
            continue;
        }

        {
            uint32_t orig_blks = f->block_count;
            uint32_t orig_vals = f->value_count;
            IrValId *val_map = malloc(orig_vals * sizeof *val_map);
            IrBlockId *blk_map = malloc(orig_blks * sizeof *blk_map);
            IrValList pre_args_copy;
            IrInst *cbr;

            if (!val_map || !blk_map) {
                free(val_map);
                free(blk_map);
                return 0;
            }

            for (uint32_t vi = 0; vi < orig_vals; ++vi) {
                val_map[vi] = IR_VAL_NONE;
            }

            for (uint32_t bi = 0; bi < orig_blks; ++bi) {
                blk_map[bi] = IR_BLOCK_NONE;
            }

            for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *orig_b = f->blocks[lp->blocks[bi]];
                IrBlock *clone_b = ir_func_add_block(f, "unsw");

                blk_map[orig_b->id] = clone_b->id;

                for (uint32_t pi = 0; pi < orig_b->param_count; ++pi) {
                    IrValId op = orig_b->params[pi];
                    IrValId np = ir_block_add_param(f, clone_b, f->values[op].type, f->values[op].addr_space);

                    val_map[op] = np;
                }
            }

            for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *orig_b = f->blocks[lp->blocks[bi]];
                IrBlock *clone_b = f->blocks[blk_map[orig_b->id]];

                clone_block_insts_unswitch(f, orig_b, clone_b, val_map, orig_vals, blk_map, orig_blks);
            }

            // Second pass: remap any operand whose producer block was cloned after its user block
            for (uint32_t bi = 0; bi < lp->block_count; ++bi) {
                IrBlock *clone_b = f->blocks[blk_map[lp->blocks[bi]]];

                remap_block_vals_and_latch(clone_b, val_map, orig_vals, IR_BLOCK_NONE, IR_BLOCK_NONE);
            }

            // Original loop takes true branch; cloned loop takes false branch
            {
                IrInst *orig_cbr = cb->last;
                IrInst *br_t = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);

                br_t->u.br.target = orig_cbr->u.cond_br.true_target;
                memset(&br_t->u.br.args, 0, sizeof br_t->u.br.args);

                for (uint32_t ai = 0; ai < orig_cbr->u.cond_br.true_args.count; ++ai) {
                    ir_vallist_push(f, &br_t->u.br.args, orig_cbr->u.cond_br.true_args.items[ai]);
                }

                ir_block_remove(cb, orig_cbr);
                ir_block_append(cb, br_t);
            }

            {
                IrBlock *clone_cb = f->blocks[blk_map[cb->id]];
                IrInst *clone_cbr = clone_cb->last;
                IrInst *br_f = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);

                br_f->u.br.target = clone_cbr->u.cond_br.false_target;
                memset(&br_f->u.br.args, 0, sizeof br_f->u.br.args);

                for (uint32_t ai = 0; ai < clone_cbr->u.cond_br.false_args.count; ++ai) {
                    ir_vallist_push(f, &br_f->u.br.args, clone_cbr->u.cond_br.false_args.items[ai]);
                }

                ir_block_remove(clone_cb, clone_cbr);
                ir_block_append(clone_cb, br_f);
            }

            memset(&pre_args_copy, 0, sizeof pre_args_copy);

            for (uint32_t pi = 0; pi < pre->last->u.br.args.count; ++pi) {
                ir_vallist_push(f, &pre_args_copy, pre->last->u.br.args.items[pi]);
            }

            ir_block_remove(pre, pre->last);
            cbr = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
            cbr->ops[0] = cond_v;
            cbr->op_count = 1u;
            cbr->u.cond_br.true_target = hdr->id;
            cbr->u.cond_br.false_target = blk_map[hdr->id];
            memset(&cbr->u.cond_br.true_args, 0, sizeof cbr->u.cond_br.true_args);
            memset(&cbr->u.cond_br.false_args, 0, sizeof cbr->u.cond_br.false_args);

            for (uint32_t pi = 0; pi < pre_args_copy.count; ++pi) {
                ir_vallist_push(f, &cbr->u.cond_br.true_args, pre_args_copy.items[pi]);
                ir_vallist_push(f, &cbr->u.cond_br.false_args, pre_args_copy.items[pi]);
            }

            ir_block_append(pre, cbr);
            free(val_map);
            free(blk_map);
            f->cfg_valid = 0;
            f->dom_valid = 0;
            return 1;
        }
    }

    return 0;
}

void ir_loops_optimize(IrFunc *f, const Parser *p)
{
    LoopInfo *loops = NULL;
    uint32_t lcount = 0;
    uint32_t i;
    int changed = 0;
    int do_licm = !(p && (p->no_value_reuse || p->no_body_optimizations));

    if (!f || f->block_count == 0) {
        return;
    }

    int allow_full_unroll = !p || (!p->no_loop_unroll && !p->no_body_optimizations &&
                                   p->loop_unroll_mode >= OPT_LOOP_UNROLL_FULL);
    int allow_all_unroll = !p || (!p->no_loop_unroll && !p->no_body_optimizations &&
                                  p->loop_unroll_mode >= OPT_LOOP_UNROLL_ALL);

    // Keep small fixed trips visible before cursor conversion loses the integer count
    if (allow_full_unroll) {
        while (unroll_small_constant_loop(f, 64u)) {
            changed = 1;
        }
    }

    collect_loops_with_preheaders(f, &loops, &lcount);

    if (lcount == 0) {
        free_loop_infos(loops, lcount);
        return;
    }

    // Hoist loop-invariant branches and header switches outside loops before LICM and SR
    if (!p || !p->no_body_optimizations) {
        int unswitched;
        unsigned budget = 8u;

        do {
            unswitched = 0;

            for (i = 0; i < lcount; ++i) {
                if (unswitch_one_loop(f, &loops[i])) {
                    unswitched = 1;
                    changed = 1;
                    break;
                }
            }

            if (unswitched) {
                ir_cfg_simplify(f);
                collect_loops_with_preheaders(f, &loops, &lcount);
            }
        } while (unswitched && --budget > 0u);
    }

    if (allow_all_unroll) {
        int expanded;

        do {
            expanded = 0;

            for (i = 0; i < lcount; ++i) {
                if (unroll_small_indexed_scan(f, &loops[i])) {
                    expanded = 1;
                    changed = 1;
                    break;
                }
            }

            if (expanded) {
                ir_cfg_simplify(f);
                collect_loops_with_preheaders(f, &loops, &lcount);
            }
        } while (expanded);
    }

    // Fuse adjacent identical counted loops before SR/rotation so GVN merges redundant checks
    if (lcount > 1 && (!p || !p->no_body_optimizations)) {
        unsigned remaining = lcount - 1;

        while (remaining && fuse_adjacent_counted_loops(f, loops, lcount, NULL)) {
            --remaining;
            changed = 1;
            ir_cfg_simplify(f);
            collect_loops_with_preheaders(f, &loops, &lcount);
        }
    }

    for (i = 0; i < lcount; ++i) {
        if (allow_all_unroll && unroll_strided_word_fill(f, p, &loops[i])) {
            changed = 1;
            continue;
        }

        if ((!p || (!p->no_loop_index_retention && !p->no_body_optimizations)) &&
            compress_wide_counter(f, &loops[i])) {
            changed = 1;
        }

        if ((!p || !p->no_body_optimizations) && simplify_local_pointer_table(f, &loops[i])) {
            changed = 1;
            continue;
        }

        if (allow_full_unroll && unroll_local_array_fill(f, &loops[i])) {
            changed = 1;
            continue;
        }

        if (p && allow_all_unroll && widen_constant_array_fill(f, p, &loops[i])) {
            if (do_licm) {
                run_licm(f, &loops[i]);
            }

            changed = 1;
            continue;
        }

        if (p && !p->no_strength_reduction && !p->no_body_optimizations &&
            widen_fixed_byte_scan(f, p, &loops[i])) {
            changed = 1;
        }

        if (p && !p->no_copy_selection && select_counted_byte_copy(f, p, &loops[i])) {
            changed = 1;
            continue;
        }

        if ((!p || (!p->no_loop_index_retention && !p->no_body_optimizations)) && widen_byte_countdown(f, &loops[i])) {
            changed = 1;
        }

        if ((!p || (!p->no_loop_index_retention && !p->no_body_optimizations)) && bias_word_countdown(f, &loops[i])) {
            changed = 1;
        }

        if (do_licm) {
            if (run_licm(f, &loops[i])) {
                changed = 1;
            }
        }

        if ((!p || !p->no_body_optimizations) && clip_counted_loop(f, &loops[i])) {
            changed = 1;
        }

        if (allow_all_unroll && unroll_counted_update(f, &loops[i])) {
            changed = 1;
        }

        if ((!p || (!p->no_register_loops && !p->no_body_optimizations)) && carry_updated_fields(f, &loops[i])) {
            changed = 1;
        }

        if ((!p || (!p->no_strength_reduction && !p->no_body_optimizations)) &&
            pack_invariant_signed_products(f, &loops[i])) {
            changed = 1;
        }

        if ((!p || (!p->no_strength_reduction && !p->no_body_optimizations && !p->no_indexed_operands)) &&
            share_static_indices(f, p, loops, lcount, i)) {
            changed = 1;
        }

        if (run_strength_reduction_and_lftr(f, p, &loops[i])) {
            changed = 1;
        }
    }

    // Rotate simple header-tested loops so latches branch directly back to loop body
    if (!p || !p->no_body_optimizations) {
        uint32_t rot;
        uint32_t rotation_budget = f->block_count;

        if (changed) {
            ir_dce(f);
        }

        for (rot = 0; rot < rotation_budget; ++rot) {
            int rotated = 0;

            collect_loops_with_preheaders(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if ((!p || (!p->no_register_loops && !p->no_indexed_operands)) && index_far_streams(f, &loops[i], 1)) {
                    changed = 1;
                }

                changed |= sink_header_pointer_steps(f, f->blocks[loops[i].header]);

                int eliminate_index = (!p || !p->no_index_elimination) &&
                                      !loop_has_volatile_memory(f, &loops[i]);

                if (rotate_simple_loop(f, &loops[i], eliminate_index)) {
                    changed = 1;
                    rotated = 1;
                    ir_cfg_simplify(f);
                    break;
                }
            }

            if (!rotated) {
                break;
            }
        }
    }

    // Unswitch rotated loops whose header now directly dispatches on a loop-invariant branch or switch
    if (!p || !p->no_body_optimizations) {
        int unswitched;
        unsigned budget = 8u;

        do {
            unswitched = 0;
            collect_loops_with_preheaders(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if (unswitch_one_loop(f, &loops[i])) {
                    unswitched = 1;
                    changed = 1;
                    break;
                }
            }

            if (unswitched) {
                ir_cfg_simplify(f);
            }
        } while (unswitched && --budget > 0u);
    }

    if (!p || (!p->no_register_loops && !p->no_indexed_operands && !p->no_body_optimizations)) {
        int indexed;

        do {
            free_loop_infos(loops, lcount);
            loops = NULL;
            lcount = 0;
            indexed = 0;
            collect_natural_loops(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if (derive_exit_count_from_cursor(f, &loops[i]) || index_far_streams(f, &loops[i], 0)) {
                    changed = 1;
                    indexed = 1;
                    break;
                }
            }
        } while (indexed);
    }

    // Unroll tiny read-only pointer-scan loops into two or four lanes. Each one leaves its rolled loop behind for the
    // remainder, which no longer qualifies, so keep going until every scan in the function is done
    if (allow_all_unroll) {
        uint32_t budget = 8u;
        int unrolled;

        do {
            unrolled = 0;
            collect_loops_with_preheaders(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if (unroll_pointer_scan_loop(f, &loops[i])) {
                    changed = 1;
                    unrolled = 1;
                    break;
                }
            }
        } while (unrolled && --budget > 0u);
    }

    // Unroll read-only loops that fold records into carried values, such as running minimums and maximums
    if (allow_all_unroll) {
        uint32_t budget = 8u;
        int unrolled;

        do {
            unrolled = 0;
            collect_loops_with_preheaders(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if (unroll_pointer_reduction_loop(f, &loops[i])) {
                    changed = 1;
                    unrolled = 1;
                    break;
                }
            }
        } while (unrolled && --budget > 0u);
    }

    if (!p || (!p->no_strength_reduction && !p->no_body_optimizations)) {
        ir_func_compute_doms(f);
        ir_func_recompute_uses(f);

        for (i = 0; i < f->block_count; ++i) {
            if (f->blocks[i]->reachable && bias_strided_cursor(f, f->blocks[i])) {
                changed = 1;
                ir_func_recompute_uses(f);
            }
        }

        changed |= widen_counted_byte_scans(f);

        // Rotation moves exit tests off counters, which can leave a counter only read with an offset
        collect_loops_with_preheaders(f, &loops, &lcount);

        for (i = 0; i < lcount; ++i) {
            if (rebase_offset_counter(f, &loops[i]) || test_updated_scaled_index(f, &loops[i])) {
                changed = 1;
            }
        }

        if (strength_reduce_append_cursors(f)) {
            changed = 1;
        }

        // Cursors over declared objects step an offset instead, once nothing else reshapes them
        if (!f->parser || !f->parser->no_indexed_operands) {
            collect_loops_with_preheaders(f, &loops, &lcount);

            for (i = 0; i < lcount; ++i) {
                if (index_symbol_cursors(f, &loops[i])) {
                    changed = 1;
                }
            }
        }
    }

    free_loop_infos(loops, lcount);

    if (changed) {
        ir_cfg_simplify(f);
        ir_dce(f);
        // Recompute loop depths after any CFG/DCE changes so mir_regalloc gets exact weights
        collect_natural_loops(f, &loops, &lcount);

        free_loop_infos(loops, lcount);
    }
}
