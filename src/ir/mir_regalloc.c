// 3-tier loop-weighted allocator (X/Y -> DP scratch $02..$21 -> packed stack slots) + copy coalescing

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

// Cycles saved by removing one copy from a stack slot into a direct page word or an index register
#define COPY_CYCLES_DP 9u
#define COPY_CYCLES_INDEX 6u

static int bit_test(const uint32_t *bits, uint32_t idx)
{
    return (bits[idx >> 5] & (1u << (idx & 31u))) != 0;
}

static void bit_set(uint32_t *bits, uint32_t idx)
{
    bits[idx >> 5] |= (1u << (idx & 31u));
}

static void bit_clear(uint32_t *bits, uint32_t idx)
{
    bits[idx >> 5] &= ~(1u << (idx & 31u));
}

// The lowest vreg at or above from whose bit is set, or nv when none is left. Empty words
// are skipped whole, so walking a sparse set costs far less than testing every vreg
static uint32_t next_set_vreg(const uint32_t *bits, uint32_t nv, uint32_t from)
{
    while (from < nv) {
        uint32_t word = bits[from >> 5] >> (from & 31u);

        if (word == 0u) {
            from = (from | 31u) + 1u; // start of the next word
            continue;
        }

        while (!(word & 1u)) {
            word >>= 1;
            ++from;
        }

        return from < nv ? from : nv;
    }

    return nv;
}

uint32_t mir_block_weight(const MirBlock *block)
{
    uint32_t weight = 1u;

    for (uint32_t depth = 0; depth < block->loop_depth && depth < 4u; ++depth) {
        weight *= 10u;
    }

    // A versioned fallback should not take scratch away from the loop it protects
    return block->cold && weight > 1u ? weight / 10u : weight;
}

int mir_inst_writes_vreg(const MirInst *inst, uint32_t *out_vr)
{
    if (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) {
        if (inst->src.kind == MOP_VREG) {
            *out_vr = inst->src.vreg;
            return 1;
        }
    } else if (inst->op == MP_COPY && inst->dst.kind == MOP_VREG) {
        *out_vr = inst->dst.vreg;
        return 1;
    }

    return 0;
}

int mir_inst_reads_vreg(const MirInst *inst, uint32_t *out_vr)
{
    if (inst->op == M65_STA || inst->op == M65_STX || inst->op == M65_STY || inst->op == M65_STZ) {
        return 0;
    }

    if (inst->src.kind == MOP_VREG) {
        *out_vr = inst->src.vreg;
        return 1;
    }

    return 0;
}

static uint32_t phys_bit(MirPhysReg r)
{
    if (r == REG_X) {
        return MR_X;
    }

    if (r == REG_Y) {
        return MR_Y;
    }

    return 0u;
}

static uint32_t inst_phys_defs(const MirInst *inst)
{
    uint32_t d = (inst->defs | inst->clobbers) & (MR_X | MR_Y);

    if (inst->op == MP_COPY && inst->dst.kind == MOP_PHYS) {
        d |= phys_bit(inst->dst.phys);
    }

    return d;
}

static uint32_t inst_phys_uses(const MirFunc *mf, const MirInst *inst)
{
    uint32_t u = inst->uses & (MR_X | MR_Y);

    if (inst->op == MP_COPY && inst->src.kind == MOP_PHYS) {
        u |= phys_bit(inst->src.phys);
    }

    if (inst->op == MP_CALL || inst->op == MP_TAILCALL) {
        if (inst->aux & 0x100u) {
            u |= (inst->aux & MR_X);
        } else if (inst->op == MP_CALL && mir_helper_dp_clobbers(inst->src.sym, NULL)) {
            // Runtime arithmetic helpers take their inputs in scratch, as the peephole pass assumes
        } else {
            u |= MR_X;
        }
    } else if (inst->op == M65_JSR || inst->op == M65_JSL || inst->op == M65_JML) {
        u |= MR_X;
    }

    if (inst->op == M65_RTS || inst->op == M65_RTL) {
        u |= mir_return_uses(mf) & MR_X;
    }

    return u;
}

// A pointer copied into X only to address the next load or store can use (dp) or Y instead once
// it has a home, so that copy and access do not count as using X while values are placed
enum {
    SOFT_X_COPY = 1,
    SOFT_X_ACCESS = 2,
    SOFT_X_MAX = 64 // soft copies considered per function
};

static const uint8_t *soft_x_marks; // per instruction id, only while mir_regalloc runs
static uint32_t soft_x_limit;

static uint8_t soft_x_mark(const MirInst *inst)
{
    return soft_x_marks && inst->id < soft_x_limit ? soft_x_marks[inst->id] : 0u;
}

static uint32_t inst_alloc_phys_defs(const MirInst *inst)
{
    uint32_t d = inst_phys_defs(inst);

    return soft_x_mark(inst) & SOFT_X_COPY ? d & ~MR_X : d;
}

static uint32_t inst_alloc_phys_uses(const MirFunc *mf, const MirInst *inst)
{
    uint32_t u = inst_phys_uses(mf, inst);

    return soft_x_mark(inst) & SOFT_X_ACCESS ? u & ~MR_X : u;
}

static int is_pointer_access(const MirInst *inst)
{
    return (inst->op == M65_LDA || inst->op == M65_STA) && inst->mode == AM_ABS_X &&
           inst->src.kind == MOP_SYM && inst->src.sym && !strcmp(inst->src.sym, "$0000") &&
           !inst->src.offset && !inst->is_volatile;
}

// A load of the stored value may sit between the copy and the store. It writes no value, so
// nothing can take over the pointer's home before the access
static int keeps_pointer_home(const MirInst *inst)
{
    return inst->op == M65_LDA && !inst->stack_delta && !((inst->uses | inst->defs) & MR_X) &&
           inst->mode != AM_ABS_X && inst->mode != AM_DP_X && inst->mode != AM_LONG_X;
}

static uint8_t *find_soft_x_copies(MirFunc *mf)
{
    uint32_t nb = mf->block_count;
    uint8_t *marks = calloc(mf->next_inst_id + 1u, 1);
    uint8_t *x_in = calloc(nb ? nb : 1u, 1);
    int changed = 1;

    if (!marks || !x_in) {
        fputs("zicc: out of memory in mir_regalloc\n", stderr);
        exit(EXIT_FAILURE);
    }

    // Where X still holds a value something will read
    while (changed) {
        changed = 0;

        for (uint32_t bi = nb; bi > 0; --bi) {
            const MirBlock *b = mf->blocks[bi - 1u];
            int falls_through = !b->last || !mir_op_is_terminator(b->last->op);
            uint8_t live = falls_through && bi < nb ? x_in[bi] : 0u;

            for (const MirInst *inst = b->last; inst; inst = inst->prev) {
                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block < nb) {
                    live |= x_in[inst->src.label_block];
                } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                           inst->src.kind == MOP_IMM &&
                           (uint32_t)inst->src.imm < mf->jump_table_count) {
                    const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                    for (uint32_t ei = 0; ei < jt->count; ++ei) {
                        live |= x_in[jt->targets[ei]->id];
                    }
                }

                if (inst_phys_defs(inst) & MR_X) {
                    live = 0;
                }

                if (inst_phys_uses(mf, inst) & MR_X) {
                    live = 1;
                }
            }

            if (live != x_in[bi - 1u]) {
                x_in[bi - 1u] = live;
                changed = 1;
            }
        }
    }

    for (uint32_t bi = 0; bi < nb; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        int falls_through = !b->last || !mir_op_is_terminator(b->last->op);
        uint8_t live = falls_through && bi + 1u < nb ? x_in[bi + 1u] : 0u;

        for (const MirInst *inst = b->last; inst; inst = inst->prev) {
            const MirInst *copy = inst->prev;

            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL && inst->src.label_block < nb) {
                live |= x_in[inst->src.label_block];
            } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                       inst->src.kind == MOP_IMM &&
                       (uint32_t)inst->src.imm < mf->jump_table_count) {
                const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                for (uint32_t ei = 0; ei < jt->count; ++ei) {
                    live |= x_in[jt->targets[ei]->id];
                }
            }

            if (copy && copy->op != MP_COPY && keeps_pointer_home(copy)) {
                copy = copy->prev;
            }

            // X must be dead after the access, so only the access reads the copied pointer
            if (!live && is_pointer_access(inst) && copy && copy->op == MP_COPY &&
                copy->dst.kind == MOP_PHYS && copy->dst.phys == REG_X && copy->src.kind == MOP_VREG &&
                mf->vregs[copy->src.vreg].byte_width == 2u && mf->vregs[copy->src.vreg].reg_class != RC_DP_PTR) {
                marks[copy->id] = SOFT_X_COPY;
                marks[inst->id] = SOFT_X_ACCESS;
            }

            if (inst_phys_defs(inst) & MR_X) {
                live = 0;
            }

            if (inst_phys_uses(mf, inst) & MR_X) {
                live = 1;
            }
        }
    }

    free(x_in);
    return marks;
}

// Give each soft pointer access the form its pointer's home allows
static void resolve_soft_x_copies(MirFunc *mf)
{
    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;

        while (inst) {
            MirInst *next = inst->next;
            MirInst *access = next;
            const MirVReg *pointer;

            if (!(soft_x_mark(inst) & SOFT_X_COPY)) {
                inst = next;
                continue;
            }

            if (!(soft_x_mark(access) & SOFT_X_ACCESS)) {
                access = access->next;
            }

            pointer = &mf->vregs[inst->src.vreg];

            if (pointer->tier == TIER_PHYS && pointer->loc == REG_X) {
                // The copy is a no-op and the access reads the pointer from X
            } else if (pointer->tier == TIER_DP) {
                access->mode = AM_IND_DP;
                access->src = mop_dp((uint8_t)(2u + pointer->loc * 2u));
                mir_block_remove(b, inst);
                mir_inst_compute_effects(access);
            } else if (pointer->tier == TIER_PHYS && pointer->loc == REG_Y) {
                access->mode = AM_ABS_Y;
                mir_block_remove(b, inst);
                mir_inst_compute_effects(access);
            } else {
                // Soft pointers are placed first with free DP words, so they never land on the stack
                fputs("zicc: internal error placing a pointer copy\n", stderr);
                exit(EXIT_FAILURE);
            }

            inst = next;
        }
    }
}

static uint32_t inst_direct_dp_write_mask(const MirInst *inst)
{
    if ((inst->mode == AM_IND_LONG_Y && inst->aux > 0) || inst->op == MP_MVN) {
        return 1u << 2; // reserve z:$06 for live-Y save/restore during expansion
    }

    return (inst->defs & MR_ALL_DP) >> MR_DP_SHIFT;
}

static uint32_t inst_direct_dp_read_mask(const MirFunc *mf, const MirInst *inst)
{
    uint32_t uses = inst->uses;

    if (inst->op == M65_RTS || inst->op == M65_RTL) {
        uses |= mir_return_uses(mf);
    }

    return (uses & MR_ALL_DP) >> MR_DP_SHIFT;
}

static uint32_t uf_find(uint32_t *parent, uint32_t x)
{
    while (parent[x] != x) {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }

    return x;
}

static uint32_t popcount16(uint32_t mask)
{
    uint32_t c = 0;

    mask &= 0xFFFFu;

    while (mask) {
        mask &= mask - 1u;
        ++c;
    }

    return c;
}

static void resolve_opnd(const MirFunc *mf, MirOpnd *o, MirMode *out_mode)
{
    if (o->kind == MOP_VREG) {
        const MirVReg *vr = &mf->vregs[o->vreg];

        if (vr->tier == TIER_PHYS) {
            *o = mop_phys((MirPhysReg)vr->loc);
            *out_mode = AM_IMP;
        } else if (vr->tier == TIER_DP) {
            *o = mop_dp((uint8_t)(2u + vr->loc * 2u));
            *out_mode = AM_DP;
        } else {
            *o = mop_stack(vr->loc, 0);
            *out_mode = AM_STACK;
        }
    } else if (o->kind == MOP_IMM) {
        *out_mode = AM_IMM;
    } else if (o->kind == MOP_DP_SLOT) {
        *out_mode = AM_DP;
    } else if (o->kind == MOP_STACK_SLOT) {
        *out_mode = AM_STACK;
    } else {
        *out_mode = AM_IMP;
    }
}

static void lower_copy_inst(MirFunc *mf, MirBlock *b, MirInst *inst)
{
    MirOpnd dst = inst->dst;
    MirOpnd src = inst->src;
    MirMode dst_mode = AM_IMP;
    MirMode src_mode = AM_IMP;

    resolve_opnd(mf, &dst, &dst_mode);
    resolve_opnd(mf, &src, &src_mode);

    // Self-copy removal
    if (dst.kind == src.kind) {
        if ((dst.kind == MOP_PHYS && dst.phys == src.phys) ||
            (dst.kind == MOP_DP_SLOT && dst.dp_addr == src.dp_addr) ||
            (dst.kind == MOP_STACK_SLOT && dst.slot_id == src.slot_id &&
             dst.offset == src.offset)) {
            mir_block_remove(b, inst);
            return;
        }
    }

    // Physical register -> physical register
    if (dst.kind == MOP_PHYS && src.kind == MOP_PHYS) {
        MirOp op = M65_NOP;
        MirWidthReq wreq = MW_A16;

        if (dst.phys == REG_X && src.phys == REG_A) {
            op = M65_TAX;
        } else if (dst.phys == REG_Y && src.phys == REG_A) {
            op = M65_TAY;
        } else if (dst.phys == REG_A && src.phys == REG_X) {
            op = M65_TXA;
        } else if (dst.phys == REG_A && src.phys == REG_Y) {
            op = M65_TYA;
        } else if (dst.phys == REG_Y && src.phys == REG_X) {
            op = M65_TXY;
            wreq = MW_ANY;
        } else if (dst.phys == REG_X && src.phys == REG_Y) {
            op = M65_TYX;
            wreq = MW_ANY;
        }

        inst->op = op;
        inst->mode = AM_IMP;
        inst->width_req = wreq;
        inst->dst = mop_none();
        inst->src = mop_none();
        mir_inst_compute_effects(inst);
        return;
    }

    // Memory/imm -> physical register X or Y
    if (dst.kind == MOP_PHYS && (dst.phys == REG_X || dst.phys == REG_Y)) {
        MirOp ld_op = (dst.phys == REG_X) ? M65_LDX : M65_LDY;
        MirOp tr_op = (dst.phys == REG_X) ? M65_TAX : M65_TAY;

        if (mir_op_mode_valid(ld_op, src_mode)) {
            inst->op = ld_op;
            inst->mode = src_mode;
            inst->width_req = MW_ANY;
            inst->dst = mop_none();
            inst->src = src;
            mir_inst_compute_effects(inst);
            return;
        }

        // Stack slot -> X/Y via A (lda n,s; tax/tay)
        {
            MirInst *tr = mir_inst_create(mf, tr_op, AM_IMP, MW_A16, mop_none());

            inst->op = M65_LDA;
            inst->mode = src_mode;
            inst->width_req = MW_A16;
            inst->dst = mop_none();
            inst->src = src;
            mir_inst_compute_effects(inst);
            mir_block_insert_after(b, inst, tr);
            return;
        }
    }

    // Memory/imm -> physical register A
    if (dst.kind == MOP_PHYS && dst.phys == REG_A) {
        inst->op = M65_LDA;
        inst->mode = src_mode;
        inst->width_req = MW_A16;
        inst->dst = mop_none();
        inst->src = src;
        mir_inst_compute_effects(inst);
        return;
    }

    // Physical register -> memory (DP or stack)
    if (src.kind == MOP_PHYS) {
        if (src.phys == REG_A) {
            inst->op = M65_STA;
            inst->mode = dst_mode;
            inst->width_req = MW_A16;
            inst->dst = mop_none();
            inst->src = dst;
            mir_inst_compute_effects(inst);
            return;
        }

        if ((src.phys == REG_X || src.phys == REG_Y) && dst_mode == AM_DP) {
            inst->op = (src.phys == REG_X) ? M65_STX : M65_STY;
            inst->mode = AM_DP;
            inst->width_req = MW_ANY;
            inst->dst = mop_none();
            inst->src = dst;
            mir_inst_compute_effects(inst);
            return;
        }

        // X/Y -> stack via A (txa/tya; sta n,s)
        {
            MirInst *st = mir_inst_create(mf, M65_STA, dst_mode, MW_A16, dst);

            inst->op = (src.phys == REG_X) ? M65_TXA : M65_TYA;
            inst->mode = AM_IMP;
            inst->width_req = MW_A16;
            inst->dst = mop_none();
            inst->src = mop_none();
            mir_inst_compute_effects(inst);
            mir_block_insert_after(b, inst, st);
            return;
        }
    }

    // Immediate 0 -> DP slot via STZ
    if (src.kind == MOP_IMM && !src.sym && src.imm == 0 && dst_mode == AM_DP) {
        inst->op = M65_STZ;
        inst->mode = AM_DP;
        inst->width_req = MW_A16;
        inst->dst = mop_none();
        inst->src = dst;
        mir_inst_compute_effects(inst);
        return;
    }

    // General memory/imm -> memory move via A (lda src; sta dst)
    {
        MirInst *st = mir_inst_create(mf, M65_STA, dst_mode, MW_A16, dst);

        inst->op = M65_LDA;
        inst->mode = src_mode;
        inst->width_req = MW_A16;
        inst->dst = mop_none();
        inst->src = src;
        mir_inst_compute_effects(inst);
        mir_block_insert_after(b, inst, st);
    }
}

// A store to program memory leaves the loaded virtual value and its flags in A
static void reuse_stored_accumulators(MirBlock *block)
{
    const MirInst *load = NULL;
    MirInst *inst = block->first;

    while (inst) {
        MirInst *next = inst->next;

        if (inst->op == M65_LDA && inst->src.kind == MOP_VREG && !inst->is_volatile) {
            if (load && load->src.vreg == inst->src.vreg && load->width_req == inst->width_req) {
                mir_block_remove(block, inst);
            } else {
                load = inst;
            }
        } else if (inst->op != M65_STA || inst->src.kind == MOP_VREG || inst->aux ||
                   (inst->mode != AM_ABS && inst->mode != AM_ABS_X &&
                    inst->mode != AM_LONG && inst->mode != AM_LONG_X &&
                    inst->mode != AM_IND_DP && inst->mode != AM_IND_DP_Y &&
                    inst->mode != AM_IND_LONG && inst->mode != AM_IND_LONG_Y)) {
            load = NULL;
        }

        inst = next;
    }
}

// A cold memory-only ALU operand can use a copy of a hot index already passing through A
static void split_cold_index_reads(MirFunc *mf)
{
    uint32_t count = mf->vreg_count;
    uint8_t *hot = calloc(count ? count : 1u, 1);

    if (!hot) {
        fputs("zicc: out of memory collecting index uses\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        if (block->loop_depth) {
            for (MirInst *inst = block->first; inst; inst = inst->next) {
                if (inst->op == MP_COPY && inst->src.kind == MOP_VREG && inst->dst.kind == MOP_PHYS &&
                    (inst->dst.phys == REG_X || inst->dst.phys == REG_Y)) {
                    hot[inst->src.vreg] = 1;
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        if (block->loop_depth) {
            continue;
        }

        for (MirInst *load = block->first; load; load = load->next) {
            uint32_t v, temp = 0;

            if (load->op != M65_LDA || load->mode != AM_DP || load->width_req != MW_A16 ||
                load->src.kind != MOP_VREG || load->src.vreg >= count || !hot[load->src.vreg]) {
                continue;
            }

            v = load->src.vreg;

            for (MirInst *inst = load->next; inst; inst = inst->next) {
                uint32_t written;

                if (mir_op_is_branch(inst->op) || mir_op_is_terminator(inst->op) || inst->op == MP_RAW ||
                    (mir_inst_writes_vreg(inst, &written) && written == v)) {
                    break;
                }

                if (inst->src.kind != MOP_VREG || inst->src.vreg != v || inst->mode != AM_DP ||
                    (inst->op != M65_ADC && inst->op != M65_SBC && inst->op != M65_CMP &&
                     inst->op != M65_AND && inst->op != M65_ORA && inst->op != M65_EOR)) {
                    continue;
                }

                if (!temp) {
                    MirInst *save;

                    temp = mir_func_add_vreg(mf, RC_DP_WORD, 2u, 0);
                    save = mir_inst_create(mf, M65_STA, AM_DP, MW_A16, mop_vreg(temp));
                    mir_block_insert_after(block, load, save);
                }

                inst->src = mop_vreg(temp);
                mir_inst_compute_effects(inst);
            }
        }
    }

    free(hot);
}

// Scratch space for walking the blocks after a definition
typedef struct {
    uint32_t *stack;
    uint32_t *seen; // the walk number that last visited each block
    uint32_t walk;
} XReloadWalk;

// Whether every path from this point next writes X by copying the given index back into it
static int x_reloads_index_next(const MirFunc *mf, XReloadWalk *walk, uint32_t block, const MirInst *from,
                                uint32_t index)
{
    uint32_t depth = 0;
    const MirInst *mi = from;
    int reloads = 0;

    ++walk->walk;

    for (;;) {
        const MirBlock *b = mf->blocks[block];
        int stopped = 0;

        for (; mi; mi = mi->next) {
            if (mi->op == MP_COPY && mi->dst.kind == MOP_PHYS && mi->dst.phys == REG_X &&
                mi->src.kind == MOP_VREG && mi->src.vreg == index) {
                const MirInst *user = mi->next;

                while (user && !(user->uses & MR_X)) {
                    user = user->next;
                }

                // A reload feeding a plain pointer read can become (dp) later, so only array reads count
                if (user && (user->mode == AM_ABS_X || user->mode == AM_LONG_X) &&
                    user->src.kind == MOP_SYM && user->src.sym && mir_user_symbol(user->src.sym)) {
                    reloads = 1;
                    stopped = 1;
                    break;
                }
            }

            // Any other write to X means this path would not need the index again
            if (inst_phys_defs(mi) & MR_X) {
                return 0;
            }
        }

        if (!stopped && !b->succ_count) {
            return 0;
        }

        // Keep looking through successors until X is written
        for (uint32_t si = 0; !stopped && si < b->succ_count; ++si) {
            uint32_t next = b->succs[si];

            if (next < mf->block_count && walk->seen[next] != walk->walk) {
                walk->seen[next] = walk->walk;
                walk->stack[depth++] = next;
            }
        }

        if (!depth) {
            return reloads;
        }

        block = walk->stack[--depth];
        mi = mf->blocks[block]->first;
    }
}

// The value a word store steps by 1 through 4 from, as lda v / clc / adc #2 / sta w or lda v / inc / sta w
static uint32_t stepped_source(const MirInst *store)
{
    const MirInst *inst = store->prev;
    uint32_t source = 0;

    if (!inst || store->op != M65_STA || store->mode != AM_DP || store->width_req != MW_A16) {
        return 0;
    }

    if (inst->op == M65_ADC && inst->mode == AM_IMM && inst->src.kind == MOP_IMM &&
        !inst->src.sym && inst->src.imm >= 1 && inst->src.imm <= 4 &&
        inst->prev && inst->prev->op == M65_CLC) {
        inst = inst->prev->prev;
    } else if (inst->op == M65_INC && inst->mode == AM_ACC) {
        inst = inst->prev;

        if (inst && inst->op == M65_INC && inst->mode == AM_ACC) {
            inst = inst->prev;
        }
    } else {
        return 0;
    }

    if (!inst || inst->op != M65_LDA || inst->mode != AM_DP || inst->width_req != MW_A16 ||
        !mir_inst_reads_vreg(inst, &source)) {
        return 0;
    }

    return source;
}

// The 1-based slot of an uncolored soft pointer that giving DP word w to vr would leave without a
// free word for itself and each uncolored soft pointer it overlaps, or 0 when every one keeps room
static uint32_t soft_pointer_blocking(const MirFunc *mf, const uint32_t *interfere, uint32_t words,
                                   uint32_t vr, uint8_t w, const uint32_t *pointer,
                                   const uint16_t *taken, uint32_t count, const uint32_t *forbidden)
{
    for (uint32_t j = 0; j < count; ++j) {
        uint32_t own = pointer[j];
        uint32_t used = forbidden[own] | taken[j];
        uint32_t need = 1;

        if (mf->vregs[own].tier != TIER_UNASSIGNED || (used & (1u << w)) ||
            !bit_test(interfere + (size_t)own * words, vr)) {
            continue;
        }

        for (uint32_t k = 0; k < count; ++k) {
            if (k != j && mf->vregs[pointer[k]].tier == TIER_UNASSIGNED &&
                bit_test(interfere + (size_t)own * words, pointer[k])) {
                ++need;
            }
        }

        if (popcount16(~used) <= need) {
            return j + 1u;
        }
    }

    return 0;
}

// Turn a soft pointer's copies back into real X writes when nothing live across them holds X yet
static int demote_soft_pointer(MirFunc *mf, uint32_t pointer, uint32_t *parent, uint8_t *marks,
                               MirInst *const *copies, MirInst *const *accesses, uint32_t count,
                               const uint32_t *live, uint32_t words, uint32_t nv,
                               uint32_t *phys_forbidden)
{
    for (uint32_t k = 0; k < count; ++k) {
        if (!marks[copies[k]->id] || uf_find(parent, copies[k]->src.vreg) != pointer) {
            continue;
        }

        for (uint32_t u = 1; u < nv; ++u) {
            uint32_t other = uf_find(parent, u);

            if (bit_test(live + (size_t)k * words, u) && other != pointer &&
                mf->vregs[other].tier == TIER_PHYS && mf->vregs[other].loc == REG_X) {
                return 0;
            }
        }
    }

    for (uint32_t k = 0; k < count; ++k) {
        if (!marks[copies[k]->id] || uf_find(parent, copies[k]->src.vreg) != pointer) {
            continue;
        }

        marks[copies[k]->id] = 0;
        marks[accesses[k]->id] = 0;

        for (uint32_t u = 1; u < nv; ++u) {
            if (bit_test(live + (size_t)k * words, u) && uf_find(parent, u) != pointer) {
                phys_forbidden[uf_find(parent, u)] |= MR_X;
            }
        }
    }

    return 1;
}

void mir_regalloc(MirFunc *mf, const Parser *p, const IrEmitCallbacks *cb, void *ctx)
{
    uint32_t nv = mf->vreg_count;
    uint32_t nb = mf->block_count;
    uint32_t words;
    uint32_t *live_in;
    uint32_t *live_out;
    uint32_t *block_use;
    uint32_t *block_def;
    uint32_t *phys_in;
    uint32_t *phys_out;
    uint32_t *phys_buse;
    uint32_t *phys_bdef;
    uint32_t *dp_in;
    uint32_t *dp_out;
    uint32_t *interfere;
    uint32_t *dp_forbidden;
    uint32_t *phys_forbidden;
    uint8_t *vreg_no_phys;
    uint8_t *vreg_in_loop;
    uint32_t *weight;
    uint32_t *pref_x;
    uint32_t *pref_y;
    uint8_t *pref_dp;
    uint32_t *home_slot; // incoming stack word a value may keep as its own home, plus one
    MirInst **home_store;
    uint8_t *home_used;
    uint8_t *prefer_slot; // argument that is cheaper to read where the caller put it
    uint32_t *parent;
    uint32_t *order;
    uint32_t bi;
    uint32_t i;
    int changed = 1;
    uint32_t dp_written_total = 0;
    int allow_dp = (p == NULL) || !p->no_dp_homes;
    uint8_t *soft_marks = NULL;
    MirInst *soft_copy[SOFT_X_MAX];
    MirInst *soft_access[SOFT_X_MAX];
    uint32_t soft_weight[SOFT_X_MAX]; // loop weight of the block holding each soft copy
    uint32_t *soft_live = NULL; // values live across each soft copy
    uint32_t soft_count = 0;
    uint8_t *soft_first = NULL; // accepted soft pointer representatives
    uint32_t soft_pointer[SOFT_X_MAX]; // accepted soft pointers, each needing a DP word if not X or Y
    uint16_t soft_taken[SOFT_X_MAX]; // DP words already held by values overlapping each one
    uint32_t soft_pointer_count = 0;
    uint32_t step_from[SOFT_X_MAX]; // loop values stepped by 1 through 4 into another value
    uint32_t step_to[SOFT_X_MAX];
    uint32_t step_weight[SOFT_X_MAX];
    uint32_t step_count = 0;
    int reserve_y_for_frame = p && p->no_stack_frames;

    (void)cb;
    (void)ctx;

    mf->force_y_frame = (uint8_t)reserve_y_for_frame;

    for (bi = 0; bi < nb; ++bi) {
        reuse_stored_accumulators(mf->blocks[bi]);
    }

    split_cold_index_reads(mf);
    mir_split_cold_call_values(mf);
    nv = mf->vreg_count;
    mir_func_rebuild_cfg(mf);

    if (nv <= 1u) {
        for (bi = 0; bi < nb; ++bi) {
            MirInst *inst = mf->blocks[bi]->first;

            while (inst) {
                MirInst *next = inst->next;

                dp_written_total |= inst_direct_dp_write_mask(inst);

                if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
                    (inst->op == M65_JML && inst->mode == AM_IND_LONG)) {
                    uint32_t cw = (inst->clobbers & MR_ALL_DP) >> MR_DP_SHIFT;

                    dp_written_total |= cw;

                    if (cw == 0xFFFFu) {
                        mf->has_unknown_call = 1;
                    }
                }

                if (inst->op == MP_COPY) {
                    lower_copy_inst(mf, mf->blocks[bi], inst);
                }

                inst = next;
            }
        }

        mf->dp_used_mask |= dp_written_total;
        mf->regalloc_done = 1;
        return;
    }

    // Reserve Y if existing non-spill slots + params could push stack frame near Y-frame limit
    {
        uint32_t est_frame = 0;
        int32_t max_param = 0;

        for (i = 0; i < mf->slot_count; ++i) {
            if (mf->slots[i].is_param) {
                int32_t pe = mf->slots[i].param_offset + (int32_t)mf->slots[i].size;

                if (pe > max_param) {
                    max_param = pe;
                }
            } else {
                est_frame += (mf->slots[i].size + 1u) & ~1u;
            }
        }

        if (est_frame + (uint32_t)max_param + 64u > 230u) {
            reserve_y_for_frame = 1;
        }
    }

    words = (nv + 31u) / 32u;

    // Pointer copies that may become (dp), at most SOFT_X_MAX per function
    if (allow_dp && !mf->is_interrupt) {
        soft_marks = find_soft_x_copies(mf);
        soft_x_marks = soft_marks;
        soft_x_limit = mf->next_inst_id + 1u;

        for (bi = 0; bi < nb; ++bi) {
            for (MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                MirInst *access = inst->next;

                if (!(soft_marks[inst->id] & SOFT_X_COPY)) {
                    continue;
                }

                if (!(soft_marks[access->id] & SOFT_X_ACCESS)) {
                    access = access->next;
                }

                if (soft_count == SOFT_X_MAX) {
                    soft_marks[inst->id] = 0;
                    soft_marks[access->id] = 0;
                    continue;
                }

                soft_weight[soft_count] = mir_block_weight(mf->blocks[bi]);

                soft_copy[soft_count] = inst;
                soft_access[soft_count++] = access;
            }
        }

        soft_live = calloc((size_t)(soft_count ? soft_count : 1u) * words, sizeof *soft_live);

        if (!soft_live) {
            fputs("zicc: out of memory in mir_regalloc\n", stderr);
            exit(EXIT_FAILURE);
        }
    }

    live_in = calloc((size_t)nb * words, sizeof *live_in);
    live_out = calloc((size_t)nb * words, sizeof *live_out);
    block_use = calloc((size_t)nb * words, sizeof *block_use);
    block_def = calloc((size_t)nb * words, sizeof *block_def);
    phys_in = calloc(nb ? nb : 1u, sizeof *phys_in);
    phys_out = calloc(nb ? nb : 1u, sizeof *phys_out);
    phys_buse = calloc(nb ? nb : 1u, sizeof *phys_buse);
    phys_bdef = calloc(nb ? nb : 1u, sizeof *phys_bdef);
    dp_in = calloc(nb ? nb : 1u, sizeof *dp_in);
    dp_out = calloc(nb ? nb : 1u, sizeof *dp_out);
    interfere = calloc((size_t)nv * words, sizeof *interfere);
    dp_forbidden = calloc(nv, sizeof *dp_forbidden);
    phys_forbidden = calloc(nv, sizeof *phys_forbidden);
    vreg_no_phys = calloc(nv, sizeof *vreg_no_phys);
    vreg_in_loop = calloc(nv, sizeof *vreg_in_loop);
    weight = calloc(nv, sizeof *weight);
    pref_x = calloc(nv, sizeof *pref_x);
    pref_y = calloc(nv, sizeof *pref_y);
    pref_dp = calloc(nv, sizeof *pref_dp);
    home_slot = calloc(nv, sizeof *home_slot);
    home_store = calloc(nv, sizeof *home_store);
    home_used = calloc(nv, sizeof *home_used);
    prefer_slot = calloc(nv, sizeof *prefer_slot);
    parent = calloc(nv, sizeof *parent);
    order = calloc(nv, sizeof *order);

    if (!live_in || !live_out || !block_use || !block_def ||
        !phys_in || !phys_out || !phys_buse || !phys_bdef ||
        !dp_in || !dp_out ||
        !interfere || !dp_forbidden || !phys_forbidden || !vreg_no_phys ||
        !vreg_in_loop || !weight || !pref_x || !pref_y || !pref_dp || !home_slot || !home_store ||
        !home_used || !prefer_slot || !parent || !order) {
        fputs("zicc: out of memory in mir_regalloc\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (i = 0; i < nv; ++i) {
        parent[i] = i;
    }

    // Build upward-exposed uses, defs, loop weights, and physical-register eligibility
    for (bi = 0; bi < nb; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst;
        uint32_t *buse = block_use + (size_t)bi * words;
        uint32_t *bdef = block_def + (size_t)bi * words;
        uint32_t w = mir_block_weight(b);

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t vr;
            uint32_t pu = inst_alloc_phys_uses(mf, inst);
            uint32_t pd = inst_alloc_phys_defs(inst);

            phys_buse[bi] |= (pu & ~phys_bdef[bi]);
            phys_bdef[bi] |= pd;

            if (mir_inst_reads_vreg(inst, &vr)) {
                weight[vr] += w;

                if (b->loop_depth > 0) {
                    vreg_in_loop[vr] = 1;
                }

                if (!bit_test(bdef, vr)) {
                    bit_set(buse, vr);
                }

                if (inst->op == MP_COPY) {
                    if (inst->dst.kind == MOP_PHYS && inst->dst.phys == REG_X) {
                        pref_x[vr] += w * 4u;
                    } else if (inst->dst.kind == MOP_PHYS && inst->dst.phys == REG_Y) {
                        pref_y[vr] += w * 4u;
                    }
                } else if (!(inst->op == M65_LDA && inst->mode == AM_DP &&
                             (inst->width_req == MW_A16 || inst->width_req == MW_A8))) {
                    // ALU/CMP memory operand cannot live directly in X or Y
                    vreg_no_phys[vr] = 1;
                }
            }

            if (mir_inst_writes_vreg(inst, &vr)) {
                uint32_t source = b->loop_depth ? stepped_source(inst) : 0u;

                if (source && step_count < SOFT_X_MAX) {
                    step_from[step_count] = source;
                    step_to[step_count] = vr;
                    step_weight[step_count++] = w;
                }

                weight[vr] += w;

                if (b->loop_depth > 0) {
                    vreg_in_loop[vr] = 1;
                }

                bit_set(bdef, vr);

                if (inst->op == MP_COPY) {
                    if (inst->src.kind == MOP_PHYS && inst->src.phys == REG_X) {
                        pref_x[vr] += w * 4u;
                    } else if (inst->src.kind == MOP_PHYS && inst->src.phys == REG_Y) {
                        pref_y[vr] += w * 4u;
                    }
                } else if (!(inst->op == M65_STA && inst->mode == AM_DP &&
                             inst->width_req == MW_A16)) {
                    vreg_no_phys[vr] = 1;
                }
            }
        }
    }

    // Exact backward instruction-level liveness dataflow (handles mid-block branches)
    {
        uint32_t *cur_live = calloc(words, sizeof *cur_live);

        if (!cur_live) {
            fputs("zicc: out of memory in mir_regalloc\n", stderr);
            exit(EXIT_FAILURE);
        }

        while (changed) {
            changed = 0;

            for (bi = nb; bi > 0; --bi) {
                uint32_t b_id = bi - 1u;
                MirBlock *b = mf->blocks[b_id];
                MirInst *inst;
                int falls_through = (!b->last || !mir_op_is_terminator(b->last->op));
                uint32_t cur_p = 0u;
                uint32_t cur_dp = 0u;
                uint32_t k;

                memset(cur_live, 0, words * sizeof *cur_live);

                if (falls_through && b_id + 1u < nb) {
                    cur_p = phys_in[b_id + 1u];
                    cur_dp = dp_in[b_id + 1u];
                    memcpy(cur_live, live_in + (size_t)(b_id + 1u) * words,
                           words * sizeof *cur_live);
                }

                phys_out[b_id] = cur_p;
                dp_out[b_id] = cur_dp;
                memcpy(live_out + (size_t)b_id * words, cur_live, words * sizeof *cur_live);

                for (inst = b->last; inst; inst = inst->prev) {
                    uint32_t wvr = 0;
                    uint32_t rvr = 0;
                    uint32_t clob_d = inst_direct_dp_write_mask(inst);
                    uint32_t use_d = inst_direct_dp_read_mask(mf, inst);

                    if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                        inst->src.label_block < nb) {
                        uint32_t tid = inst->src.label_block;
                        uint32_t *tin = live_in + (size_t)tid * words;

                        cur_p |= phys_in[tid];
                        cur_dp |= dp_in[tid];

                        for (k = 0; k < words; ++k) {
                            cur_live[k] |= tin[k];
                        }
                    } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                               inst->src.kind == MOP_IMM &&
                               (uint32_t)inst->src.imm < mf->jump_table_count) {
                        const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                        for (uint32_t ei = 0; ei < jt->count; ++ei) {
                            uint32_t tid = jt->targets[ei]->id;
                            uint32_t *tin = live_in + (size_t)tid * words;

                            cur_p |= phys_in[tid];
                            cur_dp |= dp_in[tid];

                            for (k = 0; k < words; ++k) {
                                cur_live[k] |= tin[k];
                            }
                        }
                    }

                    if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
                        (inst->op == M65_JML && inst->mode == AM_IND_LONG)) {
                        clob_d |= (inst->clobbers & MR_ALL_DP) >> MR_DP_SHIFT;
                    }

                    if (mir_inst_writes_vreg(inst, &wvr)) {
                        bit_clear(cur_live, wvr);
                    }

                    if (mir_inst_reads_vreg(inst, &rvr)) {
                        bit_set(cur_live, rvr);
                    }

                    cur_p = (cur_p & ~inst_alloc_phys_defs(inst)) | inst_alloc_phys_uses(mf, inst);
                    cur_dp = (cur_dp & ~clob_d) | use_d;
                }

                if (cur_p != phys_in[b_id]) {
                    phys_in[b_id] = cur_p;
                    changed = 1;
                }

                if (cur_dp != dp_in[b_id]) {
                    dp_in[b_id] = cur_dp;
                    changed = 1;
                }

                {
                    uint32_t *lin = live_in + (size_t)b_id * words;

                    for (k = 0; k < words; ++k) {
                        if (cur_live[k] != lin[k]) {
                            lin[k] = cur_live[k];
                            changed = 1;
                        }
                    }
                }
            }
        }

        free(cur_live);
    }

    // Backward walk per block: exact interference graph + DP/phys clobber masks
    {
        uint32_t *live = calloc(words, sizeof *live);

        for (bi = 0; bi < nb; ++bi) {
            MirBlock *b = mf->blocks[bi];
            MirInst *inst;
            uint32_t live_p = phys_out[bi];
            uint32_t live_dp = dp_out[bi];

            memcpy(live, live_out + (size_t)bi * words, words * sizeof *live);

            for (inst = b->last; inst; inst = inst->prev) {
                uint32_t wvr = 0;
                uint32_t rvr = 0;
                int has_w = mir_inst_writes_vreg(inst, &wvr);
                int has_r = mir_inst_reads_vreg(inst, &rvr);
                uint32_t clob_dp = inst_direct_dp_write_mask(inst);
                uint32_t use_dp = inst_direct_dp_read_mask(mf, inst);
                uint32_t pdefs = inst_alloc_phys_defs(inst);
                uint32_t puses = inst_alloc_phys_uses(mf, inst);

                // Remember what lives across a soft copy in case it has to write X after all
                if (soft_x_mark(inst) & SOFT_X_COPY) {
                    for (uint32_t k = 0; k < soft_count; ++k) {
                        if (soft_copy[k] == inst) {
                            memcpy(soft_live + (size_t)k * words, live, words * sizeof *live);
                        }
                    }
                }

                if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL &&
                    inst->src.label_block < nb) {
                    uint32_t tid = inst->src.label_block;
                    uint32_t *tin = live_in + (size_t)tid * words;
                    uint32_t k;

                    live_p |= phys_in[tid];
                    live_dp |= dp_in[tid];

                    for (k = 0; k < words; ++k) {
                        live[k] |= tin[k];
                    }
                } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                           inst->src.kind == MOP_IMM &&
                           (uint32_t)inst->src.imm < mf->jump_table_count) {
                    const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                    for (uint32_t ei = 0; ei < jt->count; ++ei) {
                        uint32_t tid = jt->targets[ei]->id;
                        uint32_t *tin = live_in + (size_t)tid * words;
                        uint32_t k;

                        live_p |= phys_in[tid];
                        live_dp |= dp_in[tid];

                        for (k = 0; k < words; ++k) {
                            live[k] |= tin[k];
                        }
                    }
                }

                dp_written_total |= clob_dp;

                if (inst->op == MP_CALL || inst->op == MP_TAILCALL ||
                    (inst->op == M65_JML && inst->mode == AM_IND_LONG)) {
                    uint32_t cw = (inst->clobbers & MR_ALL_DP) >> MR_DP_SHIFT;

                    clob_dp |= cw;
                    dp_written_total |= cw;

                    if (cw == 0xFFFFu) {
                        mf->has_unknown_call = 1;
                    }
                }

                if (has_w) {
                    uint32_t u;
                    int is_v2v_copy = (inst->op == MP_COPY && has_r);

                    // Cannot assign wvr to a physical reg or fixed DP slot live right after this def
                    phys_forbidden[wvr] |= live_p;
                    dp_forbidden[wvr] |= live_dp;

                    for (u = next_set_vreg(live, nv, 1u); u < nv; u = next_set_vreg(live, nv, u + 1u)) {
                        if (u != wvr && bit_test(live, u)) {
                            if (is_v2v_copy && u == rvr) {
                                continue;
                            }

                            bit_set(interfere + (size_t)wvr * words, u);
                            bit_set(interfere + (size_t)u * words, wvr);
                        }
                    }

                    bit_clear(live, wvr);
                }

                if (clob_dp != 0u || pdefs != 0u) {
                    uint32_t u;

                    for (u = next_set_vreg(live, nv, 1u); u < nv; u = next_set_vreg(live, nv, u + 1u)) {
                        if (bit_test(live, u)) {
                            dp_forbidden[u] |= clob_dp;

                            if (pdefs != 0u) {
                                uint32_t pf = pdefs;

                                // MP_COPY(P, u) becomes a no-op if u lives in P
                                if (inst->op == MP_COPY && inst->dst.kind == MOP_PHYS &&
                                    has_r && rvr == u) {
                                    pf &= ~phys_bit(inst->dst.phys);
                                }

                                phys_forbidden[u] |= pf;
                            }
                        }
                    }
                }

                if (has_r) {
                    uint32_t u;

                    for (u = next_set_vreg(live, nv, 1u); u < nv; u = next_set_vreg(live, nv, u + 1u)) {
                        if (u != rvr && bit_test(live, u)) {
                            bit_set(interfere + (size_t)rvr * words, u);
                            bit_set(interfere + (size_t)u * words, rvr);
                        }
                    }

                    bit_set(live, rvr);
                }

                live_p = (live_p & ~pdefs) | puses;
                live_dp = (live_dp & ~clob_dp) | use_dp;
            }
        }

        free(live);
    }

    // Loop-depth-prioritized copy coalescing over MP_COPY(dst_vr, src_vr)
    {
        typedef struct {
            uint32_t dst;
            uint32_t src;
            uint32_t depth;
            uint32_t copy_flow; // how often this copy runs
        } CopyCand;

        uint32_t cand_cap = 0;
        uint32_t cand_count = 0;
        CopyCand *cands = NULL;
        // Values written only by copies, such as a running total carried around a loop
        uint8_t *copy_only = calloc(nv ? nv : 1u, 1);
        uint32_t *frequency = mir_estimate_frequency(mf);
        uint32_t *slot_penalty = mir_count_slot_penalty(mf, frequency);

        if (!copy_only) {
            fputs("zicc: out of memory in mir_regalloc\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (bi = 0; bi < nb; ++bi) {
            MirInst *inst;

            for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
                uint32_t wvr = 0;

                if (inst->op == MP_COPY && inst->dst.kind == MOP_VREG &&
                    inst->src.kind == MOP_VREG) {
                    ++cand_cap;
                }

                if (mir_inst_writes_vreg(inst, &wvr) && wvr < nv) {
                    copy_only[wvr] |= inst->op == MP_COPY ? 1u : 2u;
                }
            }
        }

        if (cand_cap > 0) {
            cands = calloc(cand_cap, sizeof *cands);

            if (!cands) {
                fputs("zicc: out of memory in mir_regalloc\n", stderr);
                exit(EXIT_FAILURE);
            }

            for (bi = 0; bi < nb; ++bi) {
                MirBlock *b = mf->blocks[bi];
                MirInst *inst;
                uint32_t prio;
                int is_backedge = 0;

                if (b->last && b->last->op == M65_BRA && b->last->src.kind == MOP_LABEL &&
                    b->last->src.label_block <= b->id) {
                    is_backedge = 1;
                }

                {
                    uint32_t eff_depth = b->loop_depth;

                    if (is_backedge && b->last->src.label_block < nb &&
                        mf->blocks[b->last->src.label_block]->loop_depth > eff_depth) {
                        eff_depth = mf->blocks[b->last->src.label_block]->loop_depth;
                    }

                    prio = eff_depth * 2u + (is_backedge ? 1u : 0u);
                }

                for (inst = b->first; inst; inst = inst->next) {
                    if (inst->op == MP_COPY && inst->dst.kind == MOP_VREG &&
                        inst->src.kind == MOP_VREG) {
                        cands[cand_count].dst = inst->dst.vreg;
                        cands[cand_count].src = inst->src.vreg;
                        cands[cand_count].depth = prio;
                        cands[cand_count].copy_flow = frequency[bi];
                        ++cand_count;
                    }
                }
            }

            // Accumulate total frequency of each (dst, src) copy pair so multi-edge phi copies
            // coalesce before rare single-edge copies at the same loop depth
            for (i = 0; i < cand_count; ++i) {
                uint32_t j;
                uint32_t freq = 0;

                for (j = 0; j < cand_count; ++j) {
                    if ((cands[j].dst == cands[i].dst && cands[j].src == cands[i].src) ||
                        (cands[j].dst == cands[i].src && cands[j].src == cands[i].dst)) {
                        freq += 1u;
                    }
                }

                cands[i].depth = (cands[i].depth << 9) + ((freq < 255u ? freq : 255u) << 1);

                // On equal terms, keep a carried value in one home before merging it with a fresh value. A
                // conditional update then copies on its own rare path instead of on the common one
                if (cands[i].dst < nv && cands[i].src < nv && copy_only[cands[i].dst] == 1u &&
                    copy_only[cands[i].src] == 1u) {
                    cands[i].depth += 1u;
                }
            }

            // Sort by descending loop priority and pair frequency
            for (i = 1; i < cand_count; ++i) {
                CopyCand key = cands[i];
                uint32_t j = i;

                while (j > 0 && cands[j - 1u].depth < key.depth) {
                    cands[j] = cands[j - 1u];
                    --j;
                }

                cands[j] = key;
            }

            for (i = 0; i < cand_count; ++i) {
                uint32_t rd = uf_find(parent, cands[i].dst);
                uint32_t rs = uf_find(parent, cands[i].src);
                uint32_t comb_dp;

                if (rd == rs || bit_test(interfere + (size_t)rd * words, rs)) {
                    continue;
                }

                // Merging a call save slot back into its value would undo the split
                if (mf->vregs[rd].split_save != mf->vregs[rs].split_save) {
                    continue;
                }

                // Keep the scan cursor in Y when a value carried in from another path cannot use it
                if (mf->vregs[rd].prefer_loop_y != mf->vregs[rs].prefer_loop_y) {
                    uint32_t cursor = mf->vregs[rd].prefer_loop_y ? rd : rs;
                    uint32_t other = cursor == rd ? rs : rd;

                    if (!vreg_no_phys[cursor] && !(phys_forbidden[cursor] & MR_Y) &&
                        (vreg_no_phys[other] || (phys_forbidden[other] & MR_Y))) {
                        continue;
                    }
                }

                // A value that lives across a call needs a stack home. Merge a value that could stay in
                // direct page into it only if the copies this removes cost more than the slower accesses
                comb_dp = dp_forbidden[rd] | dp_forbidden[rs];

                if (dp_forbidden[rd] != dp_forbidden[rs] && popcount16(~comb_dp) < 4u) {
                    uint32_t value = popcount16(~dp_forbidden[rs]) > popcount16(~dp_forbidden[rd]) ? rs : rd;
                    int may_use_x = !(phys_forbidden[value] & MR_X);
                    int may_use_y = !(phys_forbidden[value] & MR_Y) && pref_y[value];
                    int may_use_index = !vreg_no_phys[value] && (may_use_x || may_use_y);
                    uint32_t copies = 0;

                    // Once the value has a stack home, its copies to other stack values can go as well
                    for (uint32_t j = 0; j < cand_count; ++j) {
                        uint32_t jd = uf_find(parent, cands[j].dst);
                        uint32_t js = uf_find(parent, cands[j].src);
                        uint32_t other = jd == value ? js : js == value ? jd : 0u;

                        if (other && jd != js && popcount16(~dp_forbidden[other]) < 4u &&
                            !bit_test(interfere + (size_t)jd * words, js)) {
                            copies += cands[j].copy_flow;
                        }
                    }

                    if (slot_penalty[value] > copies * (may_use_index ? COPY_CYCLES_INDEX : COPY_CYCLES_DP)) {
                        continue;
                    }
                }

                // Merge rs into rd
                parent[rs] = rd;
                mf->vregs[rd].prefer_loop_y |= mf->vregs[rs].prefer_loop_y;
                dp_forbidden[rd] = comb_dp;
                phys_forbidden[rd] |= phys_forbidden[rs];
                vreg_no_phys[rd] |= vreg_no_phys[rs];
                vreg_in_loop[rd] |= vreg_in_loop[rs];
                weight[rd] += weight[rs];
                slot_penalty[rd] += slot_penalty[rs];
                pref_x[rd] += pref_x[rs];
                pref_y[rd] += pref_y[rs];

                {
                    uint32_t u;
                    uint32_t k;

                    for (k = 0; k < words; ++k) {
                        interfere[(size_t)rd * words + k] |= interfere[(size_t)rs * words + k];
                    }

                    bit_clear(interfere + (size_t)rd * words, rd);

                    for (u = 1; u < nv; ++u) {
                        if (u != rd && bit_test(interfere + (size_t)u * words, rs)) {
                            bit_set(interfere + (size_t)u * words, rd);
                        }
                    }
                }
            }

            free(cands);
        }

        free(copy_only);
        free(slot_penalty);
        free(frequency);
    }

    // Rewrite vregs to their coalesced union-find representatives
    for (bi = 0; bi < nb; ++bi) {
        MirInst *inst;

        for (inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->src.kind == MOP_VREG) {
                inst->src.vreg = uf_find(parent, inst->src.vreg);

                // Let a helper argument start in the word where its caller needs it
                if (inst->op == M65_LDA && inst->width_req == MW_A16 && inst->next &&
                    inst->next->op == M65_STA && inst->next->mode == AM_DP &&
                    inst->next->width_req == MW_A16 && inst->next->src.kind == MOP_DP_SLOT &&
                    (inst->next->defs & MR_ALL_DP) && !(inst->next->src.dp_addr & 1u) &&
                    !pref_dp[inst->src.vreg]) {
                    pref_dp[inst->src.vreg] = inst->next->src.dp_addr / 2u;
                }
            }

            if (inst->op == MP_COPY && inst->dst.kind == MOP_VREG) {
                inst->dst.vreg = uf_find(parent, inst->dst.vreg);
            }
        }
    }

    if (!mf->is_interrupt) {
        mir_find_param_homes(mf, home_slot, home_store);
        mir_prefer_param_slots(mf, home_slot, home_store, prefer_slot);
    }

    // A cold call save slot is only ever copied, so keep it out of the scarce index registers
    for (i = 1; i < nv; ++i) {
        if (mf->vregs[i].split_save) {
            vreg_no_phys[uf_find(parent, i)] = 1;
        }
    }

    soft_first = calloc(nv, 1);

    if (!soft_first) {
        fputs("zicc: out of memory in mir_regalloc\n", stderr);
        exit(EXIT_FAILURE);
    }

    // An accepted soft pointer must still find a DP word if X and Y are taken. Accept one only while
    // each accepted pointer keeps more free DP words than accepted pointers it overlaps. Coloring
    // keeps that true by refusing other values a word that would break it. A rejected pointer's
    // copies write X again, so whatever lives across them cannot use X
    {
        uint32_t accepted[SOFT_X_MAX];
        uint32_t overlaps[SOFT_X_MAX];
        uint32_t free_words[SOFT_X_MAX];
        uint32_t accepted_count = 0;

        for (uint32_t k = 0; k < soft_count; ++k) {
            uint32_t pointer = uf_find(parent, soft_copy[k]->src.vreg);
            int contested = 0;

            // Without another value that wants X across the copy as much as one copy at this depth,
            // the pointer can keep X itself. A pointer that never lives in a register keeps X cached
            // instead, which only hurts a rival that cannot move to Y
            for (uint32_t u = 1; u < nv && !contested; ++u) {
                uint32_t other = uf_find(parent, u);

                contested = bit_test(soft_live + (size_t)k * words, u) && other != pointer &&
                            pref_x[other] >= soft_weight[k] * 4u &&
                            (!vreg_no_phys[pointer] || reserve_y_for_frame ||
                             (phys_forbidden[other] & MR_Y));
            }

            if (!contested) {
                soft_marks[soft_copy[k]->id] = 0;
                soft_marks[soft_access[k]->id] = 0;

                for (uint32_t u = 1; u < nv; ++u) {
                    if (bit_test(soft_live + (size_t)k * words, u) && uf_find(parent, u) != pointer) {
                        phys_forbidden[uf_find(parent, u)] |= MR_X;
                    }
                }

                continue;
            }

            if (!soft_first[pointer]) {
                uint32_t room = popcount16(~dp_forbidden[pointer] & 0xFFFFu);
                uint32_t crowd = 0;
                int fits = 1;

                for (uint32_t j = 0; j < accepted_count; ++j) {
                    if (bit_test(interfere + (size_t)pointer * words, accepted[j])) {
                        ++crowd;
                        fits &= free_words[j] > overlaps[j] + 1u;
                    }
                }

                soft_first[pointer] = fits && room > crowd ? 1u : 2u;

                if (soft_first[pointer] == 1u) {
                    soft_pointer[soft_pointer_count] = pointer;
                    soft_taken[soft_pointer_count++] = 0;

                    for (uint32_t j = 0; j < accepted_count; ++j) {
                        if (bit_test(interfere + (size_t)pointer * words, accepted[j])) {
                            ++overlaps[j];
                        }
                    }

                    accepted[accepted_count] = pointer;
                    overlaps[accepted_count] = crowd;
                    free_words[accepted_count++] = room;
                }
            }

            if (soft_first[pointer] != 1u) {
                soft_marks[soft_copy[k]->id] = 0;
                soft_marks[soft_access[k]->id] = 0;

                for (uint32_t u = 1; u < nv; ++u) {
                    if (bit_test(soft_live + (size_t)k * words, u) && uf_find(parent, u) != pointer) {
                        phys_forbidden[uf_find(parent, u)] |= MR_X;
                    }
                }
            }
        }

        for (i = 1; i < nv; ++i) {
            soft_first[i] = soft_first[i] == 1u;
        }

        // A soft pointer stepped around its loop saves the load and store of the step in X or Y
        for (uint32_t k = 0; k < step_count; ++k) {
            uint32_t pointer = uf_find(parent, step_from[k]);

            if (soft_first[pointer] && uf_find(parent, step_to[k]) == pointer) {
                pref_x[pointer] += step_weight[k] * 4u;
            }
        }
    }

    // Collect unique representatives and sort by descending loop-weighted priority
    {
        uint32_t count = 0;

        for (i = 1; i < nv; ++i) {
            if (parent[i] == i) {
                // A scan cursor can avoid a load and pointer update on every back edge
                mf->vregs[i].prefer_loop_y &= !reserve_y_for_frame && !vreg_no_phys[i] &&
                                              !(phys_forbidden[i] & MR_Y);
                order[count++] = i;
            }
        }

        for (i = 1; i < count; ++i) {
            uint32_t key = order[i];
            uint32_t key_score = weight[key] + pref_x[key] + pref_y[key];
            uint32_t j = i;

            while (j > 0) {
                uint32_t previous = order[j - 1u];
                unsigned previous_cursor = mf->vregs[previous].prefer_loop_y;
                unsigned key_cursor = mf->vregs[key].prefer_loop_y;

                if (previous_cursor > key_cursor ||
                    (previous_cursor == key_cursor &&
                     weight[previous] + pref_x[previous] + pref_y[previous] >= key_score)) {
                    break;
                }

                order[j] = previous;
                --j;
            }

            order[j] = key;
        }

        // 3-tier greedy coloring: Tier 0 (X/Y) -> Tier 1 (DP $02..$21) -> Tier 2 (Stack)
        {
            static const uint8_t dp_pref[16] = {
                0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
            };
            uint32_t *spill_slots = calloc(nv, sizeof *spill_slots);
            uint32_t spill_count = 0;
            uint32_t *x_cached_owner = calloc(nv, sizeof *x_cached_owner); // index X still holds at a def
            XReloadWalk walk = {
                calloc(mf->block_count + 1u, sizeof *walk.stack),
                calloc(mf->block_count + 1u, sizeof *walk.seen),
                0
            };

            if (!walk.stack || !walk.seen) {
                free(x_cached_owner);
                x_cached_owner = NULL;
            }

            // X often still holds an index copied in for an earlier access. A value placed in X
            // while that index stays live would force the index to be copied in again
            for (uint32_t scan_bi = 0; x_cached_owner && scan_bi < mf->block_count; ++scan_bi) {
                uint32_t holds = 0;

                for (const MirInst *mi = mf->blocks[scan_bi]->first; mi; mi = mi->next) {
                    uint32_t written;

                    if (mi->op == MP_COPY && mi->dst.kind == MOP_PHYS && mi->dst.phys == REG_X &&
                        mi->src.kind == MOP_VREG) {
                        holds = mi->src.vreg;
                        continue;
                    }

                    if (holds && mir_inst_writes_vreg(mi, &written) && written != holds && written < nv &&
                        !x_cached_owner[written] && x_reloads_index_next(mf, &walk, scan_bi, mi->next, holds)) {
                        x_cached_owner[written] = holds;
                    }

                    if (inst_phys_defs(mi) & MR_X) {
                        holds = 0;
                    }
                }
            }

            for (i = 0; i < count; ++i) {
                uint32_t vr = order[i];
                int assigned = 0;
                int keep_far_ptr_in_dp = 0;
                uint32_t far_lo_rep = 0;
                uint32_t far_hi_rep = 0;
                // A helper argument with no register preference is cheaper in the helper's own word
                // than in X, which the helper call wipes anyway
                int helper_argument = pref_dp[vr] && !pref_x[vr] && !pref_y[vr];

                // Keep PTR24 word 0 + word 1 in an adjacent DP pair when possible so [dp],y works directly
                if (allow_dp && !mf->is_interrupt) {
                    uint32_t ptr_lo = 0;
                    uint32_t ptr_hi = 0;

                    if (mf->vregs[vr].reg_class == RC_DP_PTR && vr + 1u < nv) {
                        ptr_lo = vr;
                        ptr_hi = uf_find(parent, vr + 1u);
                    } else if (vr > 1u && mf->vregs[vr - 1u].reg_class == RC_DP_PTR) {
                        ptr_lo = uf_find(parent, vr - 1u);
                        ptr_hi = vr;
                    }

                    if (ptr_lo > 0u && ptr_hi > 0u && ptr_lo != ptr_hi &&
                        bit_test(interfere + (size_t)ptr_lo * words, ptr_hi)) {
                        far_lo_rep = ptr_lo;
                        far_hi_rep = ptr_hi;

                        if (ptr_lo != vr && mf->vregs[ptr_lo].tier == TIER_DP &&
                            mf->vregs[ptr_lo].loc + 1u < 16u) {
                            uint8_t w1 = (uint8_t)(mf->vregs[ptr_lo].loc + 1u);

                            if ((dp_forbidden[vr] & (1u << w1)) == 0u) {
                                uint32_t u;
                                int ok = 1;

                                for (u = next_set_vreg(interfere + (size_t)vr * words, nv, 1u); u < nv;
                                     u = next_set_vreg(interfere + (size_t)vr * words, nv, u + 1u)) {
                                    if (parent[u] == u && mf->vregs[u].tier == TIER_DP &&
                                        mf->vregs[u].loc == w1 &&
                                        bit_test(interfere + (size_t)vr * words, u)) {
                                        ok = 0;
                                        break;
                                    }
                                }

                                if (ok) {
                                    keep_far_ptr_in_dp = 1;
                                }
                            }
                        } else if (ptr_hi != vr && mf->vregs[ptr_hi].tier == TIER_DP &&
                                   mf->vregs[ptr_hi].loc > 0u) {
                            uint8_t w0 = (uint8_t)(mf->vregs[ptr_hi].loc - 1u);

                            if ((dp_forbidden[vr] & (1u << w0)) == 0u) {
                                uint32_t u;
                                int ok = 1;

                                for (u = next_set_vreg(interfere + (size_t)vr * words, nv, 1u); u < nv;
                                     u = next_set_vreg(interfere + (size_t)vr * words, nv, u + 1u)) {
                                    if (parent[u] == u && mf->vregs[u].tier == TIER_DP &&
                                        mf->vregs[u].loc == w0 &&
                                        bit_test(interfere + (size_t)vr * words, u)) {
                                        ok = 0;
                                        break;
                                    }
                                }

                                if (ok) {
                                    keep_far_ptr_in_dp = 1;
                                }
                            }
                        } else {
                            uint32_t k;

                            for (k = 0; k < 16u; ++k) {
                                uint8_t w = dp_pref[k];
                                uint32_t u;
                                int ok = 1;

                                if (w >= 15u) {
                                    continue;
                                }

                                if ((dp_forbidden[ptr_lo] & (1u << w)) ||
                                    (dp_forbidden[ptr_hi] & (1u << (w + 1u)))) {
                                    continue;
                                }

                                for (u = 1; u < nv; ++u) {
                                    if (parent[u] == u && mf->vregs[u].tier == TIER_DP) {
                                        if (mf->vregs[u].loc == w &&
                                            bit_test(interfere + (size_t)ptr_lo * words, u)) {
                                            ok = 0;
                                            break;
                                        }

                                        if (mf->vregs[u].loc == w + 1u &&
                                            bit_test(interfere + (size_t)ptr_hi * words, u)) {
                                            ok = 0;
                                            break;
                                        }
                                    }
                                }

                                if (ok) {
                                    keep_far_ptr_in_dp = 1;
                                    break;
                                }
                            }
                        }
                    }
                }

                // Tier 0: Physical registers X (caller-saved) and Y (callee-saved)
                if (!vreg_no_phys[vr] && !keep_far_ptr_in_dp) {
                    int prefer_y = mf->vregs[vr].prefer_loop_y ||
                                   (vreg_in_loop[vr] && pref_y[vr] > pref_x[vr]);

                    for (unsigned attempt = 0; attempt < 2u && !assigned; ++attempt) {
                        int use_y = attempt == (prefer_y ? 0u : 1u);
                        MirPhysReg reg = use_y ? REG_Y : REG_X;
                        uint32_t u;

                        if (phys_forbidden[vr] & (use_y ? MR_Y : MR_X)) {
                            continue;
                        }

                        if (use_y) {
                            if (reserve_y_for_frame || !(mf->saves_y || mf->is_interrupt || vreg_in_loop[vr] ||
                                dp_forbidden[vr] == 0xFFFFu || pref_y[vr] || weight[vr] >= 6u)) {
                                continue;
                            }
                        } else if (helper_argument || (!pref_x[vr] && weight[vr] < 2u)) {
                            continue;
                        } else if (!pref_x[vr] && x_cached_owner && x_cached_owner[vr]) {
                            uint32_t owner = uf_find(parent, x_cached_owner[vr]);

                            if (owner != vr && bit_test(interfere + (size_t)vr * words, owner)) {
                                continue;
                            }
                        }

                        for (u = next_set_vreg(interfere + (size_t)vr * words, nv, 1u); u < nv;
                             u = next_set_vreg(interfere + (size_t)vr * words, nv, u + 1u)) {
                            if (parent[u] == u && bit_test(interfere + (size_t)vr * words, u) &&
                                mf->vregs[u].tier == TIER_PHYS && mf->vregs[u].loc == reg) {
                                break;
                            }
                        }

                        if (u == nv) {
                            mf->vregs[vr].tier = TIER_PHYS;
                            mf->vregs[vr].loc = reg;
                            assigned = 1;

                            if (use_y && !mf->is_interrupt) {
                                mf->saves_y = 1;
                            }
                        }
                    }
                }

                // A far pointer needs both words in direct page, and a soft pointer needs one
                int read_argument_in_place = prefer_slot[vr] && !soft_first[vr] &&
                                             mf->vregs[vr].reg_class != RC_DP_PTR &&
                                             (vr <= 1u || mf->vregs[vr - 1u].reg_class != RC_DP_PTR);

                // Tier 1: Direct Page scratch $02..$21
                if (!assigned && allow_dp && !mf->is_interrupt && !read_argument_in_place) {
                    uint32_t k;
                    int want_adj = -1;

                    // Keep word 1 of PTR24 adjacent to word 0 in DP so [dp] works directly
                    if (vr > 1u && mf->vregs[vr - 1u].reg_class == RC_DP_PTR) {
                        uint32_t lo_rep = uf_find(parent, vr - 1u);

                        if (mf->vregs[lo_rep].tier == TIER_DP && mf->vregs[lo_rep].loc + 1u < 16u) {
                            want_adj = (int)(mf->vregs[lo_rep].loc + 1u);
                        }
                    }

                    // If we are placing PTR24 word 0 and word 1 is already in DP, prefer loc - 1
                    if (want_adj < 0 && mf->vregs[vr].reg_class == RC_DP_PTR && vr + 1u < nv) {
                        uint32_t hi_rep = uf_find(parent, vr + 1u);

                        if (mf->vregs[hi_rep].tier == TIER_DP && mf->vregs[hi_rep].loc > 0u) {
                            want_adj = (int)(mf->vregs[hi_rep].loc - 1u);
                        }
                    }

                    // Either word may be colored first. Keep the low word at w and the bank at w+1
                    if (want_adj < 0 && keep_far_ptr_in_dp && far_lo_rep > 0u &&
                        mf->vregs[far_lo_rep].tier == TIER_UNASSIGNED &&
                        mf->vregs[far_hi_rep].tier == TIER_UNASSIGNED) {
                        for (k = 0; k < 16u; ++k) {
                            uint8_t w = dp_pref[k];
                            uint32_t u;
                            int ok = 1;

                            if (w >= 15u || (dp_forbidden[far_lo_rep] & (1u << w)) ||
                                (dp_forbidden[far_hi_rep] & (1u << (w + 1u)))) {
                                continue;
                            }

                            for (u = 1; u < nv; ++u) {
                                if (parent[u] == u && mf->vregs[u].tier == TIER_DP) {
                                    if ((mf->vregs[u].loc == w &&
                                         bit_test(interfere + (size_t)far_lo_rep * words, u)) ||
                                        (mf->vregs[u].loc == w + 1u &&
                                         bit_test(interfere + (size_t)far_hi_rep * words, u))) {
                                        ok = 0;
                                        break;
                                    }
                                }
                            }

                            if (ok) {
                                want_adj = (int)(vr == far_hi_rep ? w + 1u : w);
                                break;
                            }
                        }
                    }

                    if (want_adj < 0 && pref_dp[vr]) {
                        want_adj = pref_dp[vr] - 1;
                    }

                    // The second pass may demote soft pointers when no word is free otherwise
                    for (int demote_pass = 0; demote_pass < 2 && !assigned; ++demote_pass) {
                        for (k = 0; k < 17u; ++k) {
                            uint8_t w;
                            uint32_t u;
                            int conflict = 0;

                            if (k == 0) {
                                if (want_adj < 0) {
                                    continue;
                                }

                                w = (uint8_t)want_adj;
                            } else {
                                w = dp_pref[k - 1u];

                                if ((int)w == want_adj) {
                                    continue;
                                }
                            }

                            if (dp_forbidden[vr] & (1u << w)) {
                                continue;
                            }

                            for (u = next_set_vreg(interfere + (size_t)vr * words, nv, 1u); u < nv;
                                 u = next_set_vreg(interfere + (size_t)vr * words, nv, u + 1u)) {
                                if (parent[u] == u && bit_test(interfere + (size_t)vr * words, u) &&
                                    mf->vregs[u].tier == TIER_DP && mf->vregs[u].loc == w) {
                                    conflict = 1;
                                    break;
                                }
                            }

                            // A soft pointer that would run out of DP words goes back to a plain X copy
                            // on the second pass, so a value that needs a word never spills for it
                            while (!conflict && !soft_first[vr]) {
                                uint32_t blocking = soft_pointer_blocking(mf, interfere, words, vr, w,
                                                                          soft_pointer, soft_taken,
                                                                          soft_pointer_count, dp_forbidden);
                                uint32_t pointer = blocking ? soft_pointer[blocking - 1u] : 0u;

                                if (!blocking) {
                                    break;
                                }

                                if (!demote_pass ||
                                    !demote_soft_pointer(mf, pointer, parent, soft_marks, soft_copy,
                                                         soft_access, soft_count, soft_live, words, nv,
                                                         phys_forbidden)) {
                                    conflict = 1;
                                    break;
                                }

                                soft_first[pointer] = 0;
                                soft_pointer[blocking - 1u] = soft_pointer[soft_pointer_count - 1u];
                                soft_taken[blocking - 1u] = soft_taken[soft_pointer_count - 1u];
                                --soft_pointer_count;
                            }

                            if (!conflict) {
                                mf->vregs[vr].tier = TIER_DP;
                                mf->vregs[vr].loc = w;
                                dp_written_total |= (1u << w);
                                assigned = 1;

                                for (uint32_t j = 0; j < soft_pointer_count; ++j) {
                                    if (bit_test(interfere + (size_t)soft_pointer[j] * words, vr)) {
                                        soft_taken[j] |= (uint16_t)(1u << w);
                                    }
                                }

                                break;
                            }
                        }
                    }
                }

                // Tier 2: an argument already in memory keeps its incoming slot
                if (!assigned && home_slot[vr] && !mf->vregs[vr].split_save) {
                    mf->vregs[vr].tier = TIER_STACK;
                    mf->vregs[vr].loc = (uint16_t)(home_slot[vr] - 1u);
                    home_used[vr] = 1;
                    assigned = 1;
                }

                // Tier 2: Packed stack spill slots
                if (!assigned) {
                    uint32_t s;

                    for (s = 0; s < spill_count; ++s) {
                        uint32_t slot_id = spill_slots[s];
                        uint32_t u;
                        int conflict = 0;

                        for (u = next_set_vreg(interfere + (size_t)vr * words, nv, 1u); u < nv;
                             u = next_set_vreg(interfere + (size_t)vr * words, nv, u + 1u)) {
                            if (parent[u] == u && bit_test(interfere + (size_t)vr * words, u) &&
                                mf->vregs[u].tier == TIER_STACK && mf->vregs[u].loc == slot_id) {
                                conflict = 1;
                                break;
                            }
                        }

                        if (!conflict) {
                            mf->vregs[vr].tier = TIER_STACK;
                            mf->vregs[vr].loc = (uint16_t)slot_id;
                            assigned = 1;
                            break;
                        }
                    }

                    if (!assigned) {
                        char sname[32];
                        uint32_t slot_id;

                        snprintf(sname, sizeof sname, "spill%u", spill_count);
                        slot_id = mir_func_add_slot(mf, sname, 2, 2);
                        mf->slots[slot_id].is_spill = 1;
                        spill_slots[spill_count++] = slot_id;
                        mf->vregs[vr].tier = TIER_STACK;
                        mf->vregs[vr].loc = (uint16_t)slot_id;
                    }
                }
            }

            // Copy representative assignments to coalesced members
            for (i = 1; i < nv; ++i) {
                uint32_t rep = uf_find(parent, i);

                mf->vregs[i].tier = mf->vregs[rep].tier;
                mf->vregs[i].loc = mf->vregs[rep].loc;
            }

            free(spill_slots);
            free(x_cached_owner);
            free(walk.stack);
            free(walk.seen);
        }
    }

    mir_drop_saves_kept_at_home(mf);
    resolve_soft_x_copies(mf);
    soft_x_marks = NULL;

    // A value kept in its incoming slot no longer needs the copy that filled a frame slot
    for (i = 1; i < nv; ++i) {
        if (home_used[i] && mf->vregs[i].tier == TIER_STACK) {
            mir_drop_param_home_copy(mf, home_store[i]);
        }
    }

    // Rewrite every MOP_VREG and MP_COPY to its final 65816 register, DP, or stack slot
    for (bi = 0; bi < nb; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst = b->first;

        while (inst) {
            MirInst *next = inst->next;

            if (inst->op == MP_COPY) {
                lower_copy_inst(mf, b, inst);
            } else if (inst->src.kind == MOP_VREG) {
                const MirVReg *vr = &mf->vregs[inst->src.vreg];

                if (vr->tier == TIER_PHYS) {
                    if (inst->op == M65_LDA) {
                        inst->op = (vr->loc == REG_X) ? M65_TXA : M65_TYA;
                        inst->mode = AM_IMP;
                        inst->src = mop_none();
                    } else if (inst->op == M65_STA) {
                        inst->op = (vr->loc == REG_X) ? M65_TAX : M65_TAY;
                        inst->mode = AM_IMP;
                        inst->src = mop_none();
                    }
                } else if (vr->tier == TIER_DP) {
                    inst->src = mop_dp((uint8_t)(2u + vr->loc * 2u));
                    inst->mode = AM_DP;
                } else {
                    inst->src = mop_stack(vr->loc, 0);
                    inst->mode = AM_STACK;
                }

                mir_inst_compute_effects(inst);
            }

            inst = next;
        }
    }

    mf->dp_used_mask |= dp_written_total;
    mf->regalloc_done = 1;

    free(live_in);
    free(live_out);
    free(block_use);
    free(block_def);
    free(phys_in);
    free(phys_out);
    free(phys_buse);
    free(phys_bdef);
    free(dp_in);
    free(dp_out);
    free(interfere);
    free(dp_forbidden);
    free(phys_forbidden);
    free(vreg_no_phys);
    free(vreg_in_loop);
    free(weight);
    free(pref_x);
    free(pref_y);
    free(pref_dp);
    free(prefer_slot);
    free(home_slot);
    free(home_store);
    free(home_used);
    free(parent);
    free(order);
    free(soft_marks);
    free(soft_live);
    free(soft_first);
}
