// Dominator-frontier SSA promotion (mem2reg) and trivial block-param cleanup

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

typedef struct {
    IrBlockId *items;
    uint32_t count;
    uint32_t cap;
} BlockList;

static void bl_push(BlockList *bl, IrBlockId bid)
{
    uint32_t i;

    for (i = 0; i < bl->count; ++i) {
        if (bl->items[i] == bid) {
            return;
        }
    }

    if (bl->count == bl->cap) {
        uint32_t new_cap = bl->cap ? bl->cap * 2u : 4u;
        IrBlockId *grown = realloc(bl->items, new_cap * sizeof *grown);

        if (!grown) {
            fputs("zicc: out of memory in mem2reg\n", stderr);
            exit(EXIT_FAILURE);
        }

        bl->items = grown;
        bl->cap = new_cap;
    }

    bl->items[bl->count++] = bid;
}

typedef struct {
    IrValId *items;
    uint32_t count;
    uint32_t cap;
} ValStack;

static void vs_push(ValStack *vs, IrValId v)
{
    if (vs->count == vs->cap) {
        uint32_t new_cap = vs->cap ? vs->cap * 2u : 8u;
        IrValId *grown = realloc(vs->items, new_cap * sizeof *grown);

        if (!grown) {
            fputs("zicc: out of memory in mem2reg stack\n", stderr);
            exit(EXIT_FAILURE);
        }

        vs->items = grown;
        vs->cap = new_cap;
    }

    vs->items[vs->count++] = v;
}

typedef struct {
    IrFunc *f;
    uint32_t promo_count;
    IrSlotId *promo_slots; // dense promo index -> IrSlotId
    int32_t *slot_to_promo; // IrSlotId -> dense promo index (or -1)

    // Per-block, per-promo-slot added block param (block * promo_count + pi)
    IrValId *block_params;
    // Order in which promo slots were added as params to each block
    uint32_t *block_param_order; // block * promo_count + k -> promo index
    uint32_t *block_param_counts;

    BlockList *dom_children;
    ValStack *stacks;
    IrValId *undefs; // cached entry IR_UNDEF per promo slot
    IrValId *remap;
    uint32_t remap_count;
} RenameCtx;

static IrValId remap_resolve(IrValId *remap, uint32_t remap_count, IrValId v)
{
    IrValId cur = v;

    while (cur < remap_count && remap[cur] != cur) {
        cur = remap[cur];
    }

    while (v < remap_count && remap[v] != cur) {
        IrValId next = remap[v];

        remap[v] = cur;
        v = next;
    }

    return cur;
}

static IrValId current_val(RenameCtx *rc, uint32_t pi)
{
    if (rc->stacks[pi].count > 0) {
        return rc->stacks[pi].items[rc->stacks[pi].count - 1u];
    }

    if (rc->undefs[pi] == IR_VAL_NONE) {
        IrSlot *slot = &rc->f->slots[rc->promo_slots[pi]];
        IrBlock *entry = rc->f->blocks[0];
        IrInst *u = ir_inst_create(rc->f, IR_UNDEF, slot->scalar_type, slot->scalar_addr_space);

        // Insert undef at the start of entry block so it dominates everything
        ir_block_insert_before(entry, entry->first, u);
        rc->f->values[u->result].def_block = 0;
        rc->undefs[pi] = u->result;
    }

    return rc->undefs[pi];
}

static void append_edge_args(RenameCtx *rc, IrBlockId target, IrValList *edge_args)
{
    uint32_t count = rc->block_param_counts[target];
    uint32_t k;

    for (k = 0; k < count; ++k) {
        uint32_t pi = rc->block_param_order[target * rc->promo_count + k];
        IrValId val = current_val(rc, pi);

        ir_vallist_push(rc->f, edge_args, val);
    }
}

// One open block in the rename walk and the stack depths it puts back after its children
typedef struct {
    IrBlockId bid;
    uint32_t next_child;         // index of the next dominator child to visit
    uint32_t *saved_depths;
} RenameFrame;

// Rename one block's slot reads and writes, then fill its outgoing branch arguments
static void rename_enter_block(RenameCtx *rc, IrBlockId bid, RenameFrame *frame)
{
    IrBlock *b = rc->f->blocks[bid];
    IrInst *inst;
    uint32_t *saved_depths = malloc(rc->promo_count * sizeof *saved_depths);
    uint32_t pi;

    frame->bid = bid;
    frame->next_child = 0;
    frame->saved_depths = saved_depths;

    if (!saved_depths) {
        fputs("zicc: out of memory in mem2reg rename\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (pi = 0; pi < rc->promo_count; ++pi) {
        IrValId pval = rc->block_params[bid * rc->promo_count + pi];

        saved_depths[pi] = rc->stacks[pi].count;

        if (pval != IR_VAL_NONE) {
            vs_push(&rc->stacks[pi], pval);
        }
    }

    inst = b->first;

    while (inst) {
        IrInst *next = inst->next;

        if (inst->op == IR_SLOT_LOAD) {
            int32_t idx = rc->slot_to_promo[inst->u.slot.slot_id];

            if (idx >= 0) {
                IrValId replacement = remap_resolve(rc->remap, rc->remap_count,
                                                    current_val(rc, (uint32_t)idx));

                if (inst->result < rc->remap_count) {
                    rc->remap[inst->result] = replacement;
                } else {
                    ir_func_replace_all_uses(rc->f, inst->result, replacement);
                }

                ir_block_remove(b, inst);
            }
        } else if (inst->op == IR_SLOT_STORE) {
            int32_t idx = rc->slot_to_promo[inst->u.slot.slot_id];

            if (idx >= 0) {
                IrValId stored = remap_resolve(rc->remap, rc->remap_count, inst->ops[0]);

                vs_push(&rc->stacks[(uint32_t)idx], stored);
                ir_block_remove(b, inst);
            }
        }

        inst = next;
    }

    if (b->last) {
        IrInst *term = b->last;

        if (term->op == IR_BR) {
            append_edge_args(rc, term->u.br.target, &term->u.br.args);
        } else if (term->op == IR_COND_BR) {
            append_edge_args(rc, term->u.cond_br.true_target, &term->u.cond_br.true_args);
            append_edge_args(rc, term->u.cond_br.false_target, &term->u.cond_br.false_args);
        }
    }
}

// Pop the values a finished block pushed so its next sibling sees the parent's values
static void rename_leave_block(RenameCtx *rc, RenameFrame *frame)
{
    uint32_t pi;

    for (pi = 0; pi < rc->promo_count; ++pi) {
        rc->stacks[pi].count = frame->saved_depths[pi];
    }

    free(frame->saved_depths);
}

// Rename in dominator-tree preorder with a heap stack, since a long if-goto chain
// makes the tree thousands of blocks deep and recursion would overflow the C stack
static void rename_dom_tree(RenameCtx *rc, IrBlockId root)
{
    RenameFrame *frames = malloc(sizeof *frames);
    uint32_t depth = 1;
    uint32_t cap = 1;

    if (!frames) {
        fputs("zicc: out of memory in mem2reg rename\n", stderr);
        exit(EXIT_FAILURE);
    }

    rename_enter_block(rc, root, &frames[0]);

    while (depth > 0) {
        RenameFrame *top = &frames[depth - 1];
        const BlockList *children = &rc->dom_children[top->bid];
        IrBlockId child;

        if (top->next_child == children->count) {
            rename_leave_block(rc, top);
            --depth;
            continue;
        }

        child = children->items[top->next_child];
        ++top->next_child;

        if (depth == cap) {
            RenameFrame *grown = realloc(frames, cap * 2u * sizeof *frames);

            if (!grown) {
                fputs("zicc: out of memory in mem2reg rename\n", stderr);
                exit(EXIT_FAILURE);
            }

            frames = grown;
            cap *= 2u;
        }

        rename_enter_block(rc, child, &frames[depth]);
        ++depth;
    }

    free(frames);
}

static void eliminate_dead_instructions(IrFunc *f)
{
    int changed = 1;

    while (changed) {
        uint32_t bi;

        changed = 0;
        ir_func_recompute_uses(f);

        for (bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];
            IrInst *inst = b->first;

            while (inst) {
                IrInst *next = inst->next;

                if (inst->result != IR_VAL_NONE && f->values[inst->result].use_count == 0 &&
                    !ir_op_has_side_effect(inst->op)) {
                    if (inst->op == IR_LOAD && (inst->u.mem.flags & IR_MEM_VOLATILE)) {
                        inst = next;
                        continue;
                    }

                    if (inst->op == IR_SLOT_LOAD && (inst->u.slot.mem_flags & IR_MEM_VOLATILE)) {
                        inst = next;
                        continue;
                    }

                    ir_block_remove(b, inst);
                    changed = 1;
                }

                inst = next;
            }
        }
    }
}

// Compute backward slot liveness: live_in[b] = 1 iff slot sid may be read before overwrite from b
static void compute_slot_live_in(const IrFunc *f, IrSlotId sid, uint8_t *live_in)
{
    uint32_t n = f->block_count;
    uint8_t *def_in = calloc(n, 1);
    IrBlockId *q = malloc(n * sizeof *q);
    uint32_t qtop = 0;
    uint32_t bi;

    if (!def_in || !q) {
        fputs("zicc: out of memory in mem2reg liveness\n", stderr);
        exit(EXIT_FAILURE);
    }

    memset(live_in, 0, n);

    for (bi = 0; bi < n; ++bi) {
        const IrInst *inst;

        if (!f->blocks[bi]->reachable) {
            continue;
        }

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_SLOT_LOAD && inst->u.slot.slot_id == sid) {
                if (!def_in[bi] && !live_in[bi]) {
                    live_in[bi] = 1;
                    q[qtop++] = bi;
                }
            } else if (inst->op == IR_SLOT_STORE && inst->u.slot.slot_id == sid) {
                def_in[bi] = 1;
            }
        }
    }

    while (qtop > 0) {
        IrBlockId cur = q[--qtop];
        const IrBlock *b = f->blocks[cur];
        uint32_t p;

        for (p = 0; p < b->pred_count; ++p) {
            IrBlockId pid = b->preds[p];

            if (f->blocks[pid]->reachable && !def_in[pid] && !live_in[pid]) {
                live_in[pid] = 1;
                q[qtop++] = pid;
            }
        }
    }

    free(def_in);
    free(q);
}

static void simplify_trivial_block_params(IrFunc *f)
{
    int changed = 1;

    while (changed) {
        uint32_t bi;

        changed = 0;

        for (bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];
            uint32_t p = 0;

            if (!b->reachable || b->param_count == 0) {
                continue;
            }

            while (p < b->param_count) {
                IrValId param_id = b->params[p];
                IrValId unique = IR_VAL_NONE;
                int trivial = 1;
                uint32_t pi;

                for (pi = 0; pi < b->pred_count; ++pi) {
                    IrBlock *pred = f->blocks[b->preds[pi]];
                    IrInst *term = pred->last;
                    IrValList *lists[2];
                    uint32_t list_count = 0;
                    uint32_t li;

                    if (!pred->reachable || !term) {
                        continue;
                    }

                    if (term->op == IR_BR && term->u.br.target == bi) {
                        lists[list_count++] = &term->u.br.args;
                    } else if (term->op == IR_COND_BR) {
                        if (term->u.cond_br.true_target == bi) {
                            lists[list_count++] = &term->u.cond_br.true_args;
                        }

                        if (term->u.cond_br.false_target == bi) {
                            lists[list_count++] = &term->u.cond_br.false_args;
                        }
                    }

                    for (li = 0; li < list_count; ++li) {
                        IrValId arg = lists[li]->items[p];

                        if (arg == param_id) {
                            continue;
                        }

                        if (unique == IR_VAL_NONE) {
                            unique = arg;
                        } else if (unique != arg) {
                            trivial = 0;
                        }
                    }
                }

                if (trivial && unique != IR_VAL_NONE) {
                    uint32_t k;

                    ir_func_replace_all_uses(f, param_id, unique);

                    for (k = p + 1u; k < b->param_count; ++k) {
                        b->params[k - 1u] = b->params[k];
                        f->values[b->params[k - 1u]].def_param_index = k - 1u;
                    }

                    --b->param_count;

                    // Remove argument p from every incoming edge to block bi
                    for (pi = 0; pi < b->pred_count; ++pi) {
                        IrBlock *pred = f->blocks[b->preds[pi]];
                        IrInst *term = pred->last;
                        IrValList *lists[2];
                        uint32_t list_count = 0;
                        uint32_t li;

                        if (!term) {
                            continue;
                        }

                        if (term->op == IR_BR && term->u.br.target == bi) {
                            lists[list_count++] = &term->u.br.args;
                        } else if (term->op == IR_COND_BR) {
                            if (term->u.cond_br.true_target == bi) {
                                lists[list_count++] = &term->u.cond_br.true_args;
                            }

                            if (term->u.cond_br.false_target == bi) {
                                lists[list_count++] = &term->u.cond_br.false_args;
                            }
                        }

                        for (li = 0; li < list_count; ++li) {
                            IrValList *al = lists[li];

                            for (k = p + 1u; k < al->count; ++k) {
                                al->items[k - 1u] = al->items[k];
                            }

                            if (al->count > 0) {
                                --al->count;
                            }
                        }
                    }

                    changed = 1;
                    continue;
                }

                ++p;
            }
        }
    }
}

static IrSlotId direct_scalar_slot(const IrFunc *f, const IrInst *inst)
{
    const IrInst *address;
    const IrSlot *slot;
    IrType type;

    if ((inst->op != IR_LOAD && inst->op != IR_STORE) ||
        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return IR_SLOT_NONE;
    }

    address = f->values[inst->ops[0]].def_inst;

    if (!address || address->op != IR_SLOT_ADDR || address->u.slot.offset) {
        return IR_SLOT_NONE;
    }

    slot = &f->slots[address->u.slot.slot_id];
    type = inst->op == IR_LOAD ? inst->type : f->values[inst->ops[1]].type;

    if (slot->is_volatile || slot->is_aggregate || slot->uses_incoming_stack || slot->promoted ||
        type != slot->scalar_type || inst->u.mem.access_bytes != slot->size) {
        return IR_SLOT_NONE;
    }

    return slot->id;
}

int ir_recover_scalar_slots(IrFunc *f)
{
    typedef struct { uint32_t address_uses, direct_uses; } SlotUses;
    SlotUses *uses;
    int changed = 0;

    if (!f->slot_count) {
        return 0;
    }

    uses = calloc(f->slot_count, sizeof *uses);

    if (!uses) {
        fputs("zicc: out of memory recovering scalar stack slots\n", stderr);
        exit(EXIT_FAILURE);
    }

    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        for (const IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            IrSlotId slot = direct_scalar_slot(f, inst);

            if (inst->op == IR_INLINE_ASM) {
                free(uses);
                return 0;
            }

            if (inst->op == IR_SLOT_ADDR) {
                uses[inst->u.slot.slot_id].address_uses += f->values[inst->result].use_count;
            } else if (slot != IR_SLOT_NONE) {
                ++uses[slot].direct_uses;
            }
        }
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        for (IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            IrSlotId slot = direct_scalar_slot(f, inst);
            uint32_t flags;

            if (slot == IR_SLOT_NONE || uses[slot].address_uses != uses[slot].direct_uses) {
                continue;
            }

            flags = inst->u.mem.flags;

            if (inst->op == IR_STORE) {
                inst->op = IR_SLOT_STORE;
                inst->addr_space = AS_NONE;
                inst->ops[0] = inst->ops[1];
                inst->op_count = 1;
            } else {
                inst->op = IR_SLOT_LOAD;
                inst->op_count = 0;
            }

            inst->u.slot.slot_id = slot;
            inst->u.slot.offset = 0;
            inst->u.slot.mem_flags = flags;
            f->slots[slot].addr_taken = 0;
            changed = 1;
        }
    }

    free(uses);

    if (changed) {
        ir_dce(f);
    }

    return changed;
}

void ir_mem2reg(IrFunc *f)
{
    uint32_t n;
    uint32_t s;
    uint32_t bi;
    uint8_t *promotable;
    uint8_t *switch_target;
    BlockList *df;
    BlockList *dom_children;
    RenameCtx rc;

    if (!f || f->block_count == 0) {
        return;
    }

    ir_func_compute_doms(f);
    n = f->block_count;

    if (f->slot_count == 0) {
        simplify_trivial_block_params(f);
        eliminate_dead_instructions(f);
        return;
    }

    promotable = calloc(f->slot_count, sizeof *promotable);
    switch_target = calloc(n, sizeof *switch_target);
    df = calloc(n, sizeof *df);
    dom_children = calloc(n, sizeof *dom_children);

    if (!promotable || !switch_target || !df || !dom_children) {
        fputs("zicc: out of memory in mem2reg\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (s = 0; s < f->slot_count; ++s) {
        const IrSlot *slot = &f->slots[s];

        if (!slot->addr_taken && !slot->is_volatile && !slot->is_aggregate &&
            !slot->promoted && slot->scalar_type != IR_VOID) {
            promotable[s] = 1;
        }
    }

    // Disqualify any slot accessed with non-zero offset, mismatched type, volatile, or slot_addr
    for (bi = 0; bi < n; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst;

        if (!b->reachable) {
            continue;
        }

        if (b->last && b->last->op == IR_SWITCH) {
            uint32_t c;

            if (b->last->u.sw.default_target < n) {
                switch_target[b->last->u.sw.default_target] = 1;
            }

            for (c = 0; c < b->last->u.sw.case_count; ++c) {
                if (b->last->u.sw.cases[c].target < n) {
                    switch_target[b->last->u.sw.cases[c].target] = 1;
                }
            }
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_SLOT_ADDR) {
                promotable[inst->u.slot.slot_id] = 0;
            } else if (inst->op == IR_SLOT_LOAD) {
                IrSlotId sid = inst->u.slot.slot_id;

                if (inst->u.slot.offset != 0 || (inst->u.slot.mem_flags & IR_MEM_VOLATILE) ||
                    inst->type != f->slots[sid].scalar_type) {
                    promotable[sid] = 0;
                }
            } else if (inst->op == IR_SLOT_STORE) {
                IrSlotId sid = inst->u.slot.slot_id;

                if (inst->u.slot.offset != 0 || (inst->u.slot.mem_flags & IR_MEM_VOLATILE) ||
                    f->values[inst->ops[0]].type != f->slots[sid].scalar_type) {
                    promotable[sid] = 0;
                }
            }
        }
    }

    // Build dominator tree children and dominance frontiers
    for (bi = 0; bi < n; ++bi) {
        IrBlock *b = f->blocks[bi];
        uint32_t p;

        if (!b->reachable) {
            continue;
        }

        if (bi != 0 && b->idom != IR_BLOCK_NONE) {
            bl_push(&dom_children[b->idom], bi);
        }

        if (b->pred_count >= 2u) {
            for (p = 0; p < b->pred_count; ++p) {
                IrBlockId runner = b->preds[p];

                if (!f->blocks[runner]->reachable) {
                    continue;
                }

                while (runner != b->idom && runner != IR_BLOCK_NONE) {
                    bl_push(&df[runner], bi);

                    if (runner == 0) {
                        break;
                    }

                    runner = f->blocks[runner]->idom;
                }
            }
        }
    }

    // Disqualify slots whose iterated dominance frontier includes a switch target
    for (s = 0; s < f->slot_count; ++s) {
        uint8_t *in_work;
        uint8_t *has_phi;
        IrBlockId *work;
        uint32_t wtop = 0;
        int ok = 1;

        if (!promotable[s]) {
            continue;
        }

        in_work = calloc(n, sizeof *in_work);
        has_phi = calloc(n, sizeof *has_phi);
        work = malloc(n * sizeof *work);

        for (bi = 0; bi < n; ++bi) {
            IrInst *inst;

            if (!f->blocks[bi]->reachable) {
                continue;
            }

            for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
                if (inst->op == IR_SLOT_STORE && inst->u.slot.slot_id == s) {
                    if (!in_work[bi]) {
                        in_work[bi] = 1;
                        work[wtop++] = bi;
                    }

                    break;
                }
            }
        }

        while (wtop > 0) {
            IrBlockId x = work[--wtop];
            uint32_t k;

            for (k = 0; k < df[x].count; ++k) {
                IrBlockId y = df[x].items[k];

                if (!has_phi[y]) {
                    has_phi[y] = 1;

                    if (switch_target[y]) {
                        ok = 0;
                    }

                    if (!in_work[y]) {
                        in_work[y] = 1;
                        work[wtop++] = y;
                    }
                }
            }
        }

        if (!ok) {
            promotable[s] = 0;
        }

        free(in_work);
        free(has_phi);
        free(work);
    }

    memset(&rc, 0, sizeof rc);
    rc.f = f;
    rc.dom_children = dom_children;
    rc.slot_to_promo = malloc(f->slot_count * sizeof *rc.slot_to_promo);
    rc.promo_slots = malloc(f->slot_count * sizeof *rc.promo_slots);

    for (s = 0; s < f->slot_count; ++s) {
        if (promotable[s]) {
            rc.slot_to_promo[s] = (int32_t)rc.promo_count;
            rc.promo_slots[rc.promo_count++] = s;
        } else {
            rc.slot_to_promo[s] = -1;
        }
    }

    if (rc.promo_count > 0) {
        uint32_t pi;

        rc.block_params = calloc((size_t)n * rc.promo_count, sizeof *rc.block_params);
        rc.block_param_order = calloc((size_t)n * rc.promo_count, sizeof *rc.block_param_order);
        rc.block_param_counts = calloc(n, sizeof *rc.block_param_counts);
        rc.stacks = calloc(rc.promo_count, sizeof *rc.stacks);
        rc.undefs = calloc(rc.promo_count, sizeof *rc.undefs);

        // Place block parameters at iterated dominance frontiers only where the slot is live-in (pruned SSA)
        for (pi = 0; pi < rc.promo_count; ++pi) {
            IrSlotId sid = rc.promo_slots[pi];
            IrSlot *slot = &f->slots[sid];
            uint8_t *live_in = calloc(n, 1);
            uint8_t *in_work = calloc(n, sizeof *in_work);
            uint8_t *has_phi = calloc(n, sizeof *has_phi);
            IrBlockId *work = malloc(n * sizeof *work);
            uint32_t wtop = 0;

            compute_slot_live_in(f, sid, live_in);

            for (bi = 0; bi < n; ++bi) {
                IrInst *inst;

                if (!f->blocks[bi]->reachable) {
                    continue;
                }

                for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
                    if (inst->op == IR_SLOT_STORE && inst->u.slot.slot_id == sid) {
                        if (!in_work[bi]) {
                            in_work[bi] = 1;
                            work[wtop++] = bi;
                        }

                        break;
                    }
                }
            }

            while (wtop > 0) {
                IrBlockId x = work[--wtop];
                uint32_t k;

                for (k = 0; k < df[x].count; ++k) {
                    IrBlockId y = df[x].items[k];

                    if (!has_phi[y] && live_in[y]) {
                        IrValId pval;

                        has_phi[y] = 1;
                        pval = ir_block_add_param(f, f->blocks[y], slot->scalar_type,
                                                  slot->scalar_addr_space);
                        rc.block_params[y * rc.promo_count + pi] = pval;
                        rc.block_param_order[y * rc.promo_count + rc.block_param_counts[y]++] = pi;

                        if (!in_work[y]) {
                            in_work[y] = 1;
                            work[wtop++] = y;
                        }
                    }
                }
            }

            free(live_in);
            free(in_work);
            free(has_phi);
            free(work);
        }

        // Rename loads/stores and fill branch arguments in dominator-tree preorder
        rc.remap_count = f->value_count;
        rc.remap = malloc((rc.remap_count ? rc.remap_count : 1u) * sizeof *rc.remap);

        if (!rc.remap) {
            fputs("zicc: out of memory in mem2reg remap\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (uint32_t vi = 0; vi < rc.remap_count; ++vi) {
            rc.remap[vi] = vi;
        }

        rename_dom_tree(&rc, 0);
        ir_func_apply_remap(f, rc.remap, rc.remap_count);
        free(rc.remap);

        // Clear unreachable blocks so stale branches cannot violate block-param arg counts
        for (bi = 0; bi < n; ++bi) {
            IrBlock *b = f->blocks[bi];

            if (b->reachable) {
                continue;
            }

            while (b->first) {
                ir_block_remove(b, b->first);
            }

            b->param_count = 0;
            ir_build_unreachable(f, b);
        }

        for (pi = 0; pi < rc.promo_count; ++pi) {
            f->slots[rc.promo_slots[pi]].promoted = 1;
            free(rc.stacks[pi].items);
        }

        free(rc.block_params);
        free(rc.block_param_order);
        free(rc.block_param_counts);
        free(rc.stacks);
        free(rc.undefs);
    }

    free(rc.slot_to_promo);
    free(rc.promo_slots);
    free(promotable);
    free(switch_target);

    for (bi = 0; bi < n; ++bi) {
        free(df[bi].items);
        free(dom_children[bi].items);
    }

    free(df);
    free(dom_children);

    simplify_trivial_block_params(f);
    eliminate_dead_instructions(f);
}
