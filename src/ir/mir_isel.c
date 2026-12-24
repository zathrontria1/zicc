// ZIR -> 65816 MIR instruction selection for full C and SNES target parity

#include "ir_backend.h"
#include "../headers/word_shift.h"
#include "../headers/word_scale.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    IrFunc *ir;
    MirFunc *mf;
    const Parser *parser;
    const IrEmitCallbacks *cb;
    void *cb_ctx;

    uint32_t *val_words; // [IrValId * 4 + w] -> MIR vreg for 16-bit word w (0..3)
    uint32_t *slot_map; // IrSlotId -> MirStackSlot id (for unpromoted local/agg slots)
    uint32_t *param_slot; // param_index -> MirStackSlot id (for incoming stack params)
    int32_t *param_reg; // param_index -> 0 (X), 1 (A), or -1 (stack)
    uint32_t param_count;
    uint32_t sret_in_slot; // incoming stack slot for hidden aggregate return pointer
    uint32_t va_in_slot; // base of the unnamed arguments
    IrValId scaled_index_value;
    uint16_t scaled_index_scale;
    uint16_t scaled_index_bias;
    uint32_t scaled_index_vreg;
    MirBlock *scaled_index_block;
    MirBlock *interrupt_exit_bb; // single shared RTI block for interrupt handlers
    const char *byte_bit_counts;
    const char *word_bits;

    MirBlock **block_map; // IrBlockId -> MirBlock*
    MirBlock *cur;
    const IrInst *cur_ir_inst; // current ZIR instruction being lowered (for clobber checks)
    uint8_t *far_cursors; // Loop-carried far pointers with normalized bank words
    uint8_t *folded; // IrValId -> 1 if folded directly into its sole consumer
    uint8_t *byte_only; // One when a value can stay in the low byte of A
    uint8_t *pushed_arg; // A call result already on the outgoing argument stack
    uint8_t *packed_sample_lane; // 1 for low, 2 for high, or 0 for ordinary loads
    IrGuardIndex *guards; // branches listed by the value they test, for fast bound lookups
    uint8_t *in_cursor_loop; // 1 for blocks inside a loop walking 3+ near arrays at once
} IselCtx;

// A loop that walks several near arrays in step can keep their shared offset in X for the whole
// body, so short lookups inside it should leave X alone
static int loop_header_shares_cursor(const IselCtx *ic, uint32_t hdr_id)
{
    const IrFunc *ir = ic->ir;
    const IrBlock *hdr = ir->blocks[hdr_id];
    unsigned cursors = 0;

    for (uint32_t k = 0; k < hdr->param_count; ++k) {
        const IrValue *param = &ir->values[hdr->params[k]];

        cursors += param->type == IR_PTR16 && param->addr_space == AS_NEAR;
    }

    if (cursors >= 3u) {
        return 1;
    }

    // A reduced loop may carry one shared integer offset for 3+ near arrays instead of pointers
    for (uint32_t k = 0; k < hdr->param_count; ++k) {
        IrValId idx = hdr->params[k];
        const IrValue *param = &ir->values[idx];
        const Symbol *syms[3] = { NULL, NULL, NULL };
        unsigned sym_count = 0;

        if (!ir_type_is_int(param->type) || ir_type_bytes(param->type) > 2u) {
            continue;
        }

        for (uint32_t bi = 0; bi < ir->block_count; ++bi) {
            const IrBlock *b = ir->blocks[bi];

            if (!b->reachable || b->loop_depth < hdr->loop_depth) {
                continue;
            }

            if (bi != hdr_id && ir->dom_valid && !ir_block_dominates(ir, hdr_id, bi)) {
                continue;
            }

            for (const IrInst *inst = b->first; inst; inst = inst->next) {
                const IrValue *bv;
                const Symbol *sym;
                unsigned si;

                if (inst->op != IR_PTR_ADD || inst->op_count != 2u || inst->type != IR_PTR16 ||
                    inst->u.ptr_add.scale != 1u || inst->ops[1] != idx) {
                    continue;
                }

                bv = &ir->values[inst->ops[0]];

                if (bv->is_param || !bv->def_inst || bv->def_inst->op != IR_SYM_ADDR ||
                    (bv->addr_space != AS_NEAR && bv->addr_space != AS_LORAM) ||
                    !bv->def_inst->u.sym.sym) {
                    continue;
                }

                sym = bv->def_inst->u.sym.sym;

                for (si = 0; si < sym_count; ++si) {
                    if (syms[si] == sym) {
                        break;
                    }
                }

                if (si == sym_count) {
                    syms[sym_count++] = sym;

                    if (sym_count >= 3u) {
                        return 1;
                    }
                }
            }
        }
    }

    return 0;
}

static void find_shared_cursor_loop(IselCtx *ic)
{
    uint32_t nb = ic->ir->block_count;

    if (!nb) {
        return;
    }

    for (uint32_t bi = 0; bi < nb; ++bi) {
        const IrBlock *hdr = ic->ir->blocks[bi];

        if (!hdr->reachable || !hdr->loop_depth || !loop_header_shares_cursor(ic, bi)) {
            continue;
        }

        if (!ic->in_cursor_loop) {
            ic->in_cursor_loop = calloc(nb, 1);

            if (!ic->in_cursor_loop) {
                return;
            }
        }

        for (uint32_t di = 0; di < nb; ++di) {
            const IrBlock *b = ic->ir->blocks[di];

            if (!b->reachable || b->loop_depth < hdr->loop_depth) {
                continue;
            }

            if (di == bi || !ic->ir->dom_valid || ir_block_dominates(ic->ir, bi, di)) {
                ic->in_cursor_loop[di] = 1u;
            }
        }
    }
}

// An index made in this loop block for one lookup can use Y, which leaves X to the loop's cursor.
// A scaled index is rebuilt in the register at each lookup, so it counts wherever it was made
static int transient_loop_index(const IselCtx *ic, IrValId value, const IrInst *consumer, int rebuilt)
{
    const IrValue *v;

    if (!consumer || !ic->in_cursor_loop || value == IR_VAL_NONE || value >= ic->ir->value_count ||
        (ic->parser && ic->parser->no_loop_index_retention) ||
        !ic->in_cursor_loop[consumer->block_id]) {
        return 0;
    }

    v = &ic->ir->values[value];

    if (!rebuilt &&
        (v->is_param || !v->def_inst || v->def_block != consumer->block_id || v->use_count != 1u)) {
        return 0;
    }

    return 1;
}

// Largest unsigned value a ZIR value can hold in this block, using the branches that guard it
static uint64_t unsigned_max_at(const IselCtx *ic, IrValId value, IrBlockId block)
{
    return ir_unsigned_max_with_guards(ic->ir, ic->guards, value, block);
}

static uint32_t type_word_count(IrType t)
{
    uint32_t bytes = ir_type_bytes(t);

    if (bytes == 0) {
        return 0;
    }

    if (bytes <= 2u) {
        return 1u;
    }

    if (bytes <= 4u) {
        return 2u;
    }

    return 4u;
}

static int is_32bit(IrType t)
{
    return type_word_count(t) == 2u;
}

static int is_64bit(IrType t)
{
    return type_word_count(t) == 4u;
}

static int blocks_load_motion(const IrInst *inst);
static int no_mem_clobber_between(const IrInst *from, const IrInst *to);
static int emit_indexed_long_shift(IselCtx *ic, const IrInst *shift);
static int try_emit_folded_load_op(IselCtx *ic, MirOp mop, IrValId vid, uint32_t word);
static void format_ir_sym_name(const IrInst *sym_inst, char *buf, size_t cap);
static void emit_load_byte_a8(IselCtx *ic, IrValId vid);
static int near_pointer_nonnull(const IselCtx *ic, IrValId ptr, const IrInst *use);
static int try_emit_dual_folded_byte_alu(IselCtx *ic, MirOp mop, IrValId v0, IrValId v1,
                                         int need_clc);
static int try_emit_folded_byte_op(IselCtx *ic, MirOp mop, IrValId vid);
static int folded_byte_load_uses_x(IselCtx *ic, IrValId vid);
static int emit_loaded_wide_argument(IselCtx *ic, const IrInst *call, IrValId value);
static int emit_indexed_word_equality(IselCtx *ic, const IrInst *cmp, MirBlock *target);
static int emit_long_memory_equality(IselCtx *ic, const IrInst *cmp, MirBlock *target);
static int match_near_memcpy(const IselCtx *ic, const IrInst *inst,
                                    IrValId *out_dst, IrValId *out_src, uint32_t *out_count);

// Unwrap zero-cost same-width integer/pointer casts (e.g. u16 <-> i16, ptr16 <-> u16)
static IrValId unwrap_bitcast(const IselCtx *ic, IrValId vid)
{
    while (vid != IR_VAL_NONE && vid < ic->ir->value_count) {
        const IrValue *v = &ic->ir->values[vid];

        if (!v->is_param && v->def_inst &&
            (v->def_inst->op == IR_ZEXT || v->def_inst->op == IR_SEXT ||
             v->def_inst->op == IR_TRUNC || v->def_inst->op == IR_PTR_TO_INT ||
             v->def_inst->op == IR_INT_TO_PTR) &&
            v->def_inst->op_count == 1u) {
            uint32_t sb = ir_type_bytes(ic->ir->values[v->def_inst->ops[0]].type);
            uint32_t db = ir_type_bytes(v->type);

            if (sb == db && db >= 2u &&
                ((ic->ir->values[v->def_inst->ops[0]].type != IR_PTR24 && v->type != IR_PTR24) ||
                 (v->def_inst->op == IR_PTR_TO_INT &&
                  ic->ir->values[v->def_inst->ops[0]].type == IR_PTR24))) {
                vid = v->def_inst->ops[0];
                continue;
            }
        }

        break;
    }

    return vid;
}

static const IrInst *get_const_def(const IselCtx *ic, IrValId vid)
{
    const IrValue *v;

    vid = unwrap_bitcast(ic, vid);

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return NULL;
    }

    v = &ic->ir->values[vid];

    if (!v->is_param && v->def_inst && v->def_inst->op == IR_CONST) {
        return v->def_inst;
    }

    return NULL;
}

static uint16_t const_word(const IrInst *c, uint32_t word)
{
    uint64_t val = c->u.imm.u64;

    if (word == 0) {
        if (c->type == IR_I8) {
            return (uint16_t)(int16_t)(int8_t)(val & 0xFFu);
        }

        if (c->type == IR_U8 || c->type == IR_I1) {
            return (uint16_t)(val & 0xFFu);
        }
    }

    return (uint16_t)((val >> (word * 16u)) & 0xFFFFu);
}

static uint32_t vreg_w(IselCtx *ic, IrValId vid, uint32_t word)
{
    uint32_t idx;

    vid = unwrap_bitcast(ic, vid);
    idx = vid * 4u + word;

    if (ic->val_words[idx] == 0) {
        IrType t = ic->ir->values[vid].type;
        uint8_t bw = ic->packed_sample_lane[vid] ? 2u : (uint8_t)ir_type_bytes(t);
        uint8_t is_ptr = (uint8_t)(ir_type_is_ptr(t) && word == 0);

        if (t == IR_PTR24 && word < 2u) {
            // The allocator keeps consecutive offset and bank registers in adjacent scratch words
            ic->val_words[vid * 4u] = mir_func_add_vreg(ic->mf, RC_DP_PTR, 2u, 1u);
            ic->val_words[vid * 4u + 1u] = mir_func_add_vreg(ic->mf, RC_ANY, 2u, 0u);
        } else {
            ic->val_words[idx] = mir_func_add_vreg(ic->mf, RC_ANY, bw > 2u ? 2u : bw, is_ptr);
        }
    }

    return ic->val_words[idx];
}

static int get_const_word(const IselCtx *ic, IrValId vid, uint32_t word, uint16_t *out)
{
    const IrValue *v;

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return 0;
    }

    v = &ic->ir->values[vid];

    if (v->is_param || !v->def_inst) {
        return 0;
    }

    if (v->def_inst->op == IR_CONST) {
        *out = const_word(v->def_inst, word);
        return 1;
    }

    if ((v->def_inst->op == IR_INT_TO_PTR || v->def_inst->op == IR_PTR_TO_INT ||
         v->def_inst->op == IR_ZEXT || v->def_inst->op == IR_SEXT) &&
        v->def_inst->op_count == 1u) {
        IrValId inner = v->def_inst->ops[0];
        uint32_t src_w = type_word_count(ic->ir->values[inner].type);
        uint16_t lo_w = 0;

        if (word < src_w && get_const_word(ic, inner, word, &lo_w)) {
            if (word == 0 && ir_type_bytes(ic->ir->values[inner].type) == 1u &&
                v->def_inst->op != IR_SEXT) {
                lo_w &= 0x00FFu;
            }

            if (word == 1 && v->def_inst->type == IR_PTR24) {
                lo_w &= 0x00FFu;
            }

            *out = lo_w;
            return 1;
        }

        if (word >= src_w && v->def_inst->op != IR_SEXT && get_const_word(ic, inner, 0, &lo_w)) {
            *out = 0;
            return 1;
        }

        // Words above a zero-extended integer are always zero
        if (word >= src_w && v->def_inst->op == IR_ZEXT && ir_type_is_int(v->def_inst->type) &&
            ir_type_is_int(ic->ir->values[inner].type)) {
            *out = 0;
            return 1;
        }

        if (word >= src_w && v->def_inst->op == IR_SEXT &&
            get_const_word(ic, inner, src_w - 1u, &lo_w)) {
            uint16_t sbit = (ir_type_bytes(ic->ir->values[inner].type) == 1u) ? 0x0080u : 0x8000u;

            *out = (lo_w & sbit) ? 0xFFFFu : 0u;
            return 1;
        }
    }

    return 0;
}

static int get_direct_stack_param(const IselCtx *ic, IrValId vid, uint32_t *out_slot_id)
{
    const IrValue *v;

    vid = unwrap_bitcast(ic, vid);

    if (!ic->folded || vid == IR_VAL_NONE || vid >= ic->ir->value_count || !ic->folded[vid]) {
        return 0;
    }

    v = &ic->ir->values[vid];

    if (!v->is_param && v->def_inst && v->def_inst->op == IR_PARAM) {
        uint32_t pi = v->def_inst->u.param.index;

        if (pi < ic->param_count && ic->param_reg[pi] < 0) {
            *out_slot_id = ic->param_slot[pi];
            return 1;
        }
    }

    return 0;
}

static int get_sym_imm_opnd(const IselCtx *ic, IrValId vid, uint32_t word, MirOpnd *out)
{
    const IrValue *v;
    const IrInst *sym;
    char full[140];

    vid = unwrap_bitcast(ic, vid);

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return 0;
    }

    v = &ic->ir->values[vid];

    // A widened named near object is its low word with the WRAM bank above it
    if (!v->is_param && v->def_inst && v->def_inst->op == IR_NEAR_TO_FAR && word <= 1u) {
        const IrValue *near = &ic->ir->values[unwrap_bitcast(ic, v->def_inst->ops[0])];

        if (!near->is_param && near->def_inst && near->def_inst->op == IR_SYM_ADDR &&
            !near->def_inst->u.sym.is_func_adapter &&
            near_pointer_nonnull(ic, near->id, v->def_inst)) {
            if (word == 1u) {
                *out = mop_imm(0x007E);
                return 1;
            }

            return get_sym_imm_opnd(ic, near->id, 0u, out);
        }
    }

    // A widened stack address also lives in the WRAM bank
    if (!v->is_param && v->def_inst && v->def_inst->op == IR_NEAR_TO_FAR && word == 1u) {
        const IrValue *near = &ic->ir->values[unwrap_bitcast(ic, v->def_inst->ops[0])];

        if (!near->is_param && near->def_inst && near->def_inst->op == IR_SLOT_ADDR &&
            near_pointer_nonnull(ic, near->id, v->def_inst)) {
            *out = mop_imm(0x007E);
            return 1;
        }
    }

    if (v->is_param || !v->def_inst || v->def_inst->op != IR_SYM_ADDR) {
        return 0;
    }

    sym = v->def_inst;

    if (sym->u.sym.is_func_adapter) {
        snprintf(full, sizeof full, "%s%s",
                 sym->u.sym.is_wide_adapter ? "__fnptr64_" : "__fnptr_",
                 sym->u.sym.name);
    } else if (sym->u.sym.str) {
        snprintf(full, sizeof full, "%s", sym->u.sym.name);
    } else {
        snprintf(full, sizeof full, "%s", sym->u.sym.name);
    }

    if (word == 0) {
        *out = mop_imm_sym(ir_pool_strdup(&ic->mf->pool, full), sym->u.sym.offset,
                           SYM_MOD_LOWORD);
        return 1;
    }

    if (word == 1 && sym->type == IR_PTR24) {
        if (sym->addr_space == AS_NEAR || sym->addr_space == AS_LORAM) {
            *out = mop_imm(0x007E);
        } else {
            *out = mop_imm_sym(ir_pool_strdup(&ic->mf->pool, full), sym->u.sym.offset,
                               SYM_MOD_BANKBYTE);
        }

        return 1;
    }

    return 0;
}

static void emit_load_word_x(IselCtx *ic, IrValId vid);

static void emit_load_word_a(IselCtx *ic, IrValId vid, uint32_t word)
{
    uint16_t imm = 0;
    uint32_t psid = 0;
    MirOpnd sym_op;

    if (get_const_word(ic, vid, word, &imm)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm((int32_t)imm));
        return;
    }

    if (get_sym_imm_opnd(ic, vid, word, &sym_op)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, sym_op);
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16,
                 mop_stack(psid, (int32_t)(word * 2u)));
        return;
    }

    if (try_emit_folded_load_op(ic, M65_LDA, vid, word)) {
        return;
    }

    // Rematerialize folded near sym_addr + idx pointer on cold uses
    if (word == 0u && ic->folded && vid < ic->ir->value_count && ic->folded[vid]) {
        const IrValue *v = &ic->ir->values[vid];
        MirOpnd base_sym;

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_PTR_ADD &&
            v->def_inst->type == IR_PTR16 && v->def_inst->op_count == 2u &&
            v->def_inst->u.ptr_add.scale == 1u && v->def_inst->u.ptr_add.imm_offset == 0 &&
            get_sym_imm_opnd(ic, v->def_inst->ops[0], 0, &base_sym)) {
            emit_load_word_a(ic, v->def_inst->ops[1], 0);
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, base_sym);
            return;
        }
    }

    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(vreg_w(ic, vid, word)));
}

static void emit_alu_word(IselCtx *ic, MirOp mop, IrValId vid, uint32_t word)
{
    uint16_t imm = 0;
    uint32_t psid = 0;
    MirOpnd sym_op;

    if (get_const_word(ic, vid, word, &imm)) {
        mir_emit(ic->mf, ic->cur, mop, AM_IMM, MW_A16, mop_imm((int32_t)imm));
        return;
    }

    if (get_sym_imm_opnd(ic, vid, word, &sym_op)) {
        mir_emit(ic->mf, ic->cur, mop, AM_IMM, MW_A16, sym_op);
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, mop, AM_STACK, MW_A16,
                 mop_stack(psid, (int32_t)(word * 2u)));
        return;
    }

    if (try_emit_folded_load_op(ic, mop, vid, word)) {
        return;
    }

    mir_emit(ic->mf, ic->cur, mop, AM_DP, MW_A16, mop_vreg(vreg_w(ic, vid, word)));
}

static void emit_store_a_vreg(IselCtx *ic, uint32_t vr)
{
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_vreg(vr));
}

static void emit_store_a_word(IselCtx *ic, IrValId vid, uint32_t word)
{
    emit_store_a_vreg(ic, vreg_w(ic, vid, word));
}

static void emit_store_a_byte(IselCtx *ic, IrValId vid)
{
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A8, mop_vreg(vreg_w(ic, vid, 0)));
}

static void emit_alu_byte_a8(IselCtx *ic, MirOp mop, IrValId vid)
{
    uint16_t imm = 0;
    uint32_t psid = 0;

    vid = unwrap_bitcast(ic, vid);

    if (get_const_word(ic, vid, 0, &imm)) {
        mir_emit(ic->mf, ic->cur, mop, AM_IMM, MW_A8, mop_imm((int32_t)(imm & 0xFFu)));
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, mop, AM_STACK, MW_A8, mop_stack(psid, 0));
        return;
    }

    if (try_emit_folded_byte_op(ic, mop, vid)) {
        return;
    }

    mir_emit(ic->mf, ic->cur, mop, AM_DP, MW_A8, mop_vreg(vreg_w(ic, vid, 0)));
}

static int is_const_mul16_inlineable(const IselCtx *ic, uint16_t factor)
{
    WordScale plan;

    return choose_word_scale(factor, 1, !ic->parser || !ic->parser->no_byte_shuffles, &plan);
}

typedef struct {
    IselCtx *ic;
    IrValId base;
    MirWidthReq width;
} MirWordScale;

static void emit_word_scale_step(void *context, int step)
{
    MirWordScale *scale = context;
    IselCtx *ic = scale->ic;
    MirWidthReq width = scale->width;

    switch (step) {
    case SCALE_SHIFT:
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, width, mop_none());
        break;
    case SCALE_BYTE_SHIFT:
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xFF00));
        break;
    case SCALE_NEGATE:
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, width, mop_imm(width == MW_A8 ? 0xFF : 0xFFFF));
        mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, width, mop_none());
        break;
    case SCALE_ZERO:
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, width, mop_imm(0));
        break;
    default:
        mir_emit(ic->mf, ic->cur, step == SCALE_ADD ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());

        if (width == MW_A8) {
            emit_alu_byte_a8(ic, step == SCALE_ADD ? M65_ADC : M65_SBC, scale->base);
        } else if (scale->base != IR_VAL_NONE) {
            emit_alu_word(ic, step == SCALE_ADD ? M65_ADC : M65_SBC, scale->base, 0);
        } else {
            mir_emit(ic->mf, ic->cur, step == SCALE_ADD ? M65_ADC : M65_SBC, AM_DP, MW_A16, mop_dp(0x06));
        }
    }
}

static void emit_mul16_a_by_const(IselCtx *ic, uint16_t factor, IrValId base)
{
    int shuffle = !ic->parser || !ic->parser->no_byte_shuffles;
    WordScale plan;
    MirWordScale scale = {ic, base, MW_A16};

    if (shuffle && factor == 257u && base != IR_VAL_NONE && ic->ir->values[base].known.valid &&
        (ic->ir->values[base].known.zero_mask & 0xFF00u) == 0xFF00u) {
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
        emit_alu_word(ic, M65_ORA, base, 0);
        return;
    }

    choose_word_scale(factor, base == IR_VAL_NONE, shuffle, &plan);

    if (base == IR_VAL_NONE && word_scale_needs_base(&plan)) {
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    }

    walk_word_scale(&plan, shuffle, emit_word_scale_step, &scale);
}

static void emit_helper_call(IselCtx *ic, const char *name)
{
    uint32_t dp_mask = 0xFFFFu;
    uint32_t clobbers = MR_A | MR_X | MR_FLAGS | MR_MEM;

    if (ic->mf->is_interrupt) {
        static const struct {
            const char *name;
            uint32_t writes;
            const char *entry;
        } safe[] = {
            {"__ucmp16", 0, NULL},
            {"__scmp16", 0, NULL},
            {"__ucmp32", 0, NULL},
            {"__scmp32", 0, NULL},
            {"__shl32", 3, NULL},
            {"__ushr32", 3, NULL},
            {"__sshr32", 3, NULL},
            {"__ucmp64", 0, NULL},
            {"__scmp64", 0, NULL},
            {"__shl64", 0x000F, NULL},
            {"__ushr64", 0x000F, NULL},
            {"__sshr64", 0x000F, NULL},
            {"__mul64", 0x0FFF, "__mul64_soft"},
            {"__smul32wide", 0xFFFF, NULL},
            {"__uquot64", 0x1F0F, "__udiv64_soft"},
            {"__umod64", 0x1F0F, "__umod64_soft"},
            {"__sdiv64", 0x1FFF, "__sdiv64_soft"},
            {"__smod64", 0x1FFF, "__smod64_soft"},
            {"__dcmp", 0, NULL},
            {"__dcmp_signal", 0, NULL},
            {"__dneg", 0x0008, NULL},
            {"__dadd", 0x3FFF, NULL},
            {"__dsub", 0x3FFF, NULL},
            {"__dmul", 0x1FFF, "__dmul_soft"},
            {"__ddiv", 0x7FFF, "__ddiv_soft"},
            {"__fext32_64", 0x01FF, NULL},
            {"__ftrunc64_32", 0x0FF3, NULL},
            {"__sfloat64_32", 0x00FF, NULL},
            {"__ufloat64_32", 0x00FF, NULL},
            {"__sfloat64_64", 0x003F, NULL},
            {"__ufloat64_64", 0x003F, NULL},
            {"__sfloat32_64", 0x007F, NULL},
            {"__ufloat32_64", 0x007F, NULL},
            {"__fix64_32", 0x0073, NULL},
            {"__ufix64_32", 0x0073, NULL},
            {"__fix64_64", 0x001F, NULL},
            {"__ufix64_64", 0x001F, NULL}
        };
        size_t i;
        int found = 0;

        for (i = 0; i < sizeof safe / sizeof safe[0]; ++i) {
            if (!strcmp(name, safe[i].name)) {
                dp_mask = safe[i].writes;

                if (safe[i].entry) {
                    name = safe[i].entry;
                }

                found = 1;
                break;
            }
        }

        if (!found) {
            const Location *loc = (ic->ir->ast_func && ic->ir->ast_func->body)
                                      ? &ic->ir->ast_func->body->location
                                      : NULL;

            if (loc && loc->path) {
                fprintf(stderr, "%s:%d:%d: error: interrupt handler requires unsafe arithmetic helper '%s'\n",
                        loc->path, loc->line, loc->column, name);
            } else {
                fprintf(stderr, "<unknown>:1:1: error: interrupt handler requires unsafe arithmetic helper '%s'\n",
                        name);
            }

            exit(EXIT_FAILURE);
        }

        ic->mf->dp_used_mask |= dp_mask;

        if (ic->cb && ic->cb->need_arithmetic) {
            ic->cb->need_arithmetic(ic->cb_ctx);
        }

        if (ic->cb && ic->cb->need_helper) {
            ic->cb->need_helper(ic->cb_ctx, name);
        }

        clobbers |= (dp_mask << MR_DP_SHIFT);
        mir_emit_call(ic->mf, ic->cur, name, 0, clobbers);
        return;
    }

    if (ic->cb && ic->cb->need_arithmetic) {
        ic->cb->need_arithmetic(ic->cb_ctx);
    }

    if (ic->cb && ic->cb->need_helper) {
        ic->cb->need_helper(ic->cb_ctx, name);
    }

    if (mir_helper_dp_clobbers(name, &dp_mask)) {
        clobbers |= (dp_mask << MR_DP_SHIFT);
    } else {
        clobbers |= MR_ALL_DP;
    }

    mir_emit_call(ic->mf, ic->cur, name, 0, clobbers);
}

static const IrInst *product_word_cast(const IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];
    const IrInst *cast = v->def_inst;

    if (v->is_param || !cast || (cast->op != IR_SEXT && cast->op != IR_ZEXT) ||
        ir_type_bytes(cast->type) != 4u || ir_type_bytes(ic->ir->values[cast->ops[0]].type) != 2u) {
        return NULL;
    }

    return cast;
}

static void emit_load_dp_wide(IselCtx *ic, IrValId vid, uint8_t dp_base)
{
    uint32_t nw = type_word_count(ic->ir->values[vid].type);
    uint32_t w;

    for (w = 0; w < nw; ++w) {
        emit_load_word_a(ic, vid, w);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp((uint8_t)(dp_base + w * 2u)));
    }
}

static const IrInst *emit_word_product_input(IselCtx *ic, IrValId vid, uint8_t dp_base,
                                             const IrInst *previous)
{
    IrValId base = unwrap_bitcast(ic, vid);
    const IrInst *cast = product_word_cast(ic, base);

    if (!cast || !ic->folded[base]) {
        emit_load_dp_wide(ic, vid, dp_base);
        return NULL;
    }

    if (!previous || previous->ops[0] != cast->ops[0]) {
        emit_load_word_a(ic, cast->ops[0], 0);
    }

    // The narrowed helpers test only the sign of the extended input's high word
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(dp_base));
    mir_emit(ic->mf, ic->cur, cast->op == IR_SEXT ? M65_STA : M65_STZ,
             AM_DP, MW_A16, mop_dp((uint8_t)(dp_base + 2u)));
    return cast;
}

static void emit_store_dp_wide(IselCtx *ic, IrValId dst, uint8_t dp_base)
{
    uint32_t nw = type_word_count(ic->ir->values[dst].type);
    uint32_t w;

    for (w = 0; w < nw; ++w) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp((uint8_t)(dp_base + w * 2u)));
        emit_store_a_word(ic, dst, w);
    }
}

enum { FAR_CURSOR = 1, FAR_CURSOR_EDGE_STEP };

static void mark_far_cursor_edge(IselCtx *ic, const IrInst *term, IrBlockId target,
                                 const IrValList *args, int exits_on_other_edge)
{
    const IrBlock *block = ic->ir->blocks[target];
    uint32_t i;

    if (target == 0 || !block->loop_depth) {
        return;
    }

    for (i = 0; i < args->count; ++i) {
        IrValId param = block->params[i];
        IrValId next = args->items[i];
        const IrInst *add = ic->ir->values[next].def_inst;

        if (ic->ir->values[param].type == IR_PTR24 && add && add->op == IR_PTR_ADD &&
            add->op_count == 1u && add->ops[0] == param && add->u.ptr_add.imm_offset != 0 &&
            add->u.ptr_add.imm_offset >= -32768 && add->u.ptr_add.imm_offset <= 32767) {
            ic->far_cursors[param] = FAR_CURSOR;
            ic->far_cursors[next] = FAR_CURSOR;

            // Advance only when the loop goes around again
            if (exits_on_other_edge && add->block_id == term->block_id &&
                ic->ir->values[next].use_count == 1u) {
                ic->far_cursors[next] = FAR_CURSOR_EDGE_STEP;
            }
        }
    }
}

static void mark_far_cursors(IselCtx *ic)
{
    uint32_t bi;

    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrInst *term = ic->ir->blocks[bi]->last;

        if (term && term->op == IR_BR) {
            mark_far_cursor_edge(ic, term, term->u.br.target, &term->u.br.args, 0);
        } else if (term && term->op == IR_COND_BR) {
            const IrBlock *source = ic->ir->blocks[bi];
            const IrBlock *yes = ic->ir->blocks[term->u.cond_br.true_target];
            const IrBlock *no = ic->ir->blocks[term->u.cond_br.false_target];

            mark_far_cursor_edge(ic, term, yes->id, &term->u.cond_br.true_args,
                                 yes->loop_depth == source->loop_depth && no->loop_depth < source->loop_depth);
            mark_far_cursor_edge(ic, term, no->id, &term->u.cond_br.false_args,
                                 no->loop_depth == source->loop_depth && yes->loop_depth < source->loop_depth);
        }
    }
}

static int args_cross(const IrValList *mine, const IrValList *other)
{
    if (other == mine || other->count != mine->count) {
        return 0;
    }

    for (uint32_t i = 0; i < mine->count; ++i) {
        for (uint32_t j = 0; j < mine->count; ++j) {
            if (i != j && mine->items[j] == other->items[i]) {
                return 1;
            }
        }
    }

    return 0;
}

// Another edge into the same block passes one of our sources to a different parameter, as when
// one path swaps two values. Staging through temporaries lets that other edge keep its values
// in place while this edge does the swap
static int edge_crosses_other_edge(const IselCtx *ic, const IrBlock *dst, const IrValList *args)
{
    for (uint32_t p = 0; p < dst->pred_count; ++p) {
        const IrInst *term = ic->ir->blocks[dst->preds[p]]->last;

        if (!term) {
            continue;
        }

        if (term->op == IR_BR && term->u.br.target == dst->id && args_cross(args, &term->u.br.args)) {
            return 1;
        }

        if (term->op == IR_COND_BR &&
            ((term->u.cond_br.true_target == dst->id && args_cross(args, &term->u.cond_br.true_args)) ||
             (term->u.cond_br.false_target == dst->id && args_cross(args, &term->u.cond_br.false_args)))) {
            return 1;
        }
    }

    return 0;
}

static void emit_parallel_copies(IselCtx *ic, const IrValId *dst_params,
                                 const IrValList *src_args, int stage)
{
    typedef struct {
        uint32_t dst;
        MirOpnd src;
        uint8_t done;
    } Move;

    uint32_t max_moves = src_args->count * 4u;
    Move *moves;
    uint32_t mcount = 0;
    uint32_t i;

    if (src_args->count == 0) {
        return;
    }

    moves = calloc(max_moves ? max_moves : 1u, sizeof *moves);

    if (!moves) {
        fputs("zicc: out of memory in parallel copy\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (i = 0; i < src_args->count; ++i) {
        IrValId d = dst_params[i];
        IrValId s = src_args->items[i];
        uint32_t nw;
        uint32_t w;

        if (d == s) {
            continue;
        }

        nw = type_word_count(ic->ir->values[d].type);

        for (w = 0; w < nw; ++w) {
            uint16_t imm = 0;
            uint32_t slot;
            MirOpnd symbol;

            moves[mcount].dst = vreg_w(ic, d, w);

            if (get_const_word(ic, s, w, &imm)) {
                moves[mcount].src = mop_imm((int32_t)imm);
            } else if (get_sym_imm_opnd(ic, s, w, &symbol)) {
                moves[mcount].src = symbol;
            } else if (get_direct_stack_param(ic, s, &slot)) {
                moves[mcount].src = mop_stack(slot, (int32_t)(w * 2u));
            } else {
                moves[mcount].src = mop_vreg(vreg_w(ic, s, w));
            }

            moves[mcount].done = 0;
            ++mcount;
        }
    }

    // Read every source before writing any parameter
    if (stage) {
        for (i = 0; i < mcount; ++i) {
            if (moves[i].src.kind == MOP_VREG && moves[i].dst != moves[i].src.vreg) {
                uint32_t tmp = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);

                mir_emit_copy(ic->mf, ic->cur, mop_vreg(tmp), moves[i].src, MW_A16);
                moves[i].src = mop_vreg(tmp);
            }
        }
    }

    for (;;) {
        int made_progress = 0;
        uint32_t remaining = 0;

        for (i = 0; i < mcount; ++i) {
            uint32_t j;
            int blocked = 0;

            if (moves[i].done) {
                continue;
            }

            ++remaining;

            if (moves[i].src.kind == MOP_VREG && moves[i].dst == moves[i].src.vreg) {
                moves[i].done = 1;
                made_progress = 1;
                continue;
            }

            for (j = 0; j < mcount; ++j) {
                if (!moves[j].done && j != i && moves[j].src.kind == MOP_VREG &&
                    moves[j].src.vreg == moves[i].dst) {
                    blocked = 1;
                    break;
                }
            }

            if (!blocked) {
                mir_emit_copy(ic->mf, ic->cur, mop_vreg(moves[i].dst), moves[i].src, MW_A16);
                moves[i].done = 1;
                made_progress = 1;
            }
        }

        if (remaining == 0) {
            break;
        }

        if (!made_progress) {
            for (i = 0; i < mcount; ++i) {
                if (!moves[i].done && moves[i].src.kind == MOP_VREG) {
                    uint32_t tmp = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
                    uint32_t old_src = moves[i].src.vreg;
                    uint32_t j;

                    mir_emit_copy(ic->mf, ic->cur, mop_vreg(tmp), mop_vreg(old_src), MW_A16);

                    for (j = 0; j < mcount; ++j) {
                        if (!moves[j].done && moves[j].src.kind == MOP_VREG &&
                            moves[j].src.vreg == old_src) {
                            moves[j].src = mop_vreg(tmp);
                        }
                    }

                    break;
                }
            }
        }
    }

    // Normalize a newly arrived bank once. Cursor updates keep it normalized thereafter
    for (i = 0; i < src_args->count; ++i) {
        IrValId dst = dst_params[i];
        IrValId src = src_args->items[i];
        uint16_t constant_bank;

        if (ic->far_cursors[dst] && !ic->far_cursors[src] &&
            !get_const_word(ic, src, 1u, &constant_bank)) {
            emit_load_word_a(ic, dst, 1);
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(255));
            emit_store_a_word(ic, dst, 1);
        }
    }

    free(moves);
}

static void emit_sign_extend_8_to_16(IselCtx *ic)
{
    MirBlock *done_bb = mir_func_add_block(ic->mf, "sext8_ok");

    // Comparing with $80 leaves carry clear on the common positive path, so a following add
    // only needs its clear on the negative path
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x0080));
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(done_bb->id));
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0xFF00));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
    ic->cur = done_bb;
}

static void emit_sign_fill_from_a(IselCtx *ic, IrValId dst, uint32_t start_word, uint32_t end_word)
{
    MirBlock *neg_bb = mir_func_add_block(ic->mf, "sfill_neg");
    MirBlock *done_bb = mir_func_add_block(ic->mf, "sfill_done");
    uint32_t w;

    mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm(0x8000));
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(neg_bb->id));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x0000));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

    ic->cur = neg_bb;
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0xFFFF));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

    ic->cur = done_bb;

    for (w = start_word; w < end_word; ++w) {
        emit_store_a_word(ic, dst, w);
    }
}

static void emit_bool_normalize(IselCtx *ic, IrValId src, IrValId dst)
{
    MirBlock *done_bb = mir_func_add_block(ic->mf, "bool_done");
    IrType st = ic->ir->values[src].type;
    uint32_t nw = type_word_count(st);

    if (st == IR_F32) {
        // -0.0f has sign bit set and all other bits zero -> false
        emit_load_word_a(ic, src, 1);
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x7FFF));
        emit_alu_word(ic, M65_ORA, src, 0);
    } else if (st == IR_F64) {
        emit_load_word_a(ic, src, 3);
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x7FFF));
        emit_alu_word(ic, M65_ORA, src, 2);
        emit_alu_word(ic, M65_ORA, src, 1);
        emit_alu_word(ic, M65_ORA, src, 0);
    } else if (ir_type_bytes(st) == 1u) {
        MirBlock *zero_bb = mir_func_add_block(ic->mf, "bool_zero");

        emit_load_byte_a8(ic, src);
        mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(zero_bb->id));
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
        ic->cur = zero_bb;
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
        ic->cur = done_bb;
        emit_store_a_word(ic, dst, 0);
        return;
    } else {
        uint32_t w;

        emit_load_word_a(ic, src, 0);

        for (w = 1; w < nw; ++w) {
            emit_alu_word(ic, M65_ORA, src, w);
        }
    }

    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done_bb->id));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
    ic->cur = done_bb;
    emit_store_a_word(ic, dst, 0);
}

static int known_is_u8(const IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];
    const IrInst *def = v->def_inst;
    uint16_t mask;

    if (v->type == IR_U8 || v->type == IR_I1) {
        return 1;
    }

    if (v->known.valid && v->known.signed_valid && v->known.min >= 0 && v->known.max <= 255) {
        return 1;
    }

    if (v->known.valid && (v->known.zero_mask & 0xFFFFFF00u) == 0xFFFFFF00u) {
        return 1;
    }

    if (ir_type_bytes(v->type) == 2u && def && def->op == IR_AND &&
        get_const_word(ic, def->ops[1], 0, &mask) && mask <= UINT8_MAX) {
        return 1;
    }

    return ic->cur_ir_inst && !(ic->parser && ic->parser->no_known_values) &&
           unsigned_max_at(ic, vid, ic->cur_ir_inst->block_id) <= 255u;
}

static int two_bit_factor(const IselCtx *ic, const IrInst *mul)
{
    int i;

    if (ir_type_bytes(mul->type) != 2u ||
        (ic->parser && (ic->parser->no_known_values || ic->parser->no_strength_reduction))) {
        return -1;
    }

    for (i = 0; i < 2; ++i) {
        if (!get_const_def(ic, mul->ops[i]) &&
            unsigned_max_at(ic, mul->ops[i], mul->block_id) <= 3u) {
            return i;
        }
    }

    return -1;
}

static void emit_two_bit_product(IselCtx *ic, const IrInst *mul, int factor)
{
    MirBlock *small = mir_func_add_block(ic->mf, "mul_low");
    MirBlock *twice = mir_func_add_block(ic->mf, "mul_twice");
    MirBlock *done = mir_func_add_block(ic->mf, "mul_done");
    IrValId word = mul->ops[1 - factor];
    MirInst *comment = mir_emit(ic->mf, ic->cur, MP_COMMENT, AM_IMP, MW_ANY, mop_none());

    comment->text = "two-bit word multiply";
    emit_load_word_a(ic, mul->ops[factor], 0);
    mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());

    // Zero selects factors 0 and 1. Carry holds the original low bit
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(small->id));
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(twice->id));
    emit_load_word_a(ic, word, 0);
    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    emit_alu_word(ic, M65_ADC, word, 0);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = twice;
    emit_load_word_a(ic, word, 0);
    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = small;
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
    emit_load_word_a(ic, word, 0);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = done;
    emit_store_a_word(ic, mul->result, 0);
}

static int known_fits_16bit_in_32(const IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];

    // Unwrap same-width signedness conversion (e.g. sext(i16->i32) -> zext(i32->u32))
    while (!v->is_param && v->def_inst &&
           (v->def_inst->op == IR_ZEXT || v->def_inst->op == IR_SEXT) &&
           ir_type_bytes(ic->ir->values[v->def_inst->ops[0]].type) == ir_type_bytes(v->type)) {
        v = &ic->ir->values[v->def_inst->ops[0]];
    }

    if (!v->is_param && v->def_inst &&
        (v->def_inst->op == IR_SEXT || v->def_inst->op == IR_ZEXT) &&
        ir_type_bytes(ic->ir->values[v->def_inst->ops[0]].type) <= 2u) {
        return 1;
    }

    if (v->known.valid && v->known.signed_valid && v->known.min >= -32768 &&
        v->known.max <= 65535) {
        return 1;
    }

    return 0;
}

static void emit_signed_lt16_branch(IselCtx *ic, IrValId lhs, IrValId rhs,
                                    MirBlock *taken_bb, MirBlock *false_bb, int invert_to_ge)
{
    const IrValue *lv = &ic->ir->values[lhs];
    const IrValue *rv = &ic->ir->values[rhs];
    uint16_t cval = 0;

    // A signed word is positive exactly when both its N and Z flags are clear
    if ((get_const_word(ic, rhs, 0, &cval) && cval == 1u) ||
        (get_const_word(ic, lhs, 0, &cval) && cval == 0u)) {
        IrValId value = cval == 1u ? lhs : rhs;
        int positive = cval == 1u ? invert_to_ge : !invert_to_ge;
        const IrKnown *known = &ic->ir->values[value].known;

        if (known->valid && known->signed_valid && known->min >= 0) {
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, positive ? M65_BNE : M65_BEQ, AM_REL, MW_ANY,
                     mop_label(taken_bb->id));
            return;
        }

        if (!positive || false_bb) {
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY,
                     mop_label(positive ? false_bb->id : taken_bb->id));
            mir_emit(ic->mf, ic->cur, positive ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
                     mop_label(taken_bb->id));
            return;
        }
    }

    // Both operands proven non-negative: signed order equals unsigned order
    if (lv->known.valid && lv->known.signed_valid && lv->known.min >= 0 &&
        rv->known.valid && rv->known.signed_valid && rv->known.min >= 0) {
        emit_load_word_a(ic, lhs, 0);
        emit_alu_word(ic, M65_CMP, rhs, 0);
        mir_emit(ic->mf, ic->cur, invert_to_ge ? M65_BCS : M65_BCC, AM_REL, MW_ANY,
                 mop_label(taken_bb->id));
        return;
    }

    // Fast path: lhs < 0 or lhs >= 0 needs only N flag from load (no sbc #0)
    if (get_const_word(ic, rhs, 0, &cval) && cval == 0u) {
        emit_load_word_a(ic, lhs, 0);
        mir_emit(ic->mf, ic->cur, invert_to_ge ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
                 mop_label(taken_bb->id));
        return;
    }

    // Bounded signed range: lhs - rhs cannot overflow signed 16-bit -> omit bvc/eor #$8000
    if (lv->known.valid && lv->known.signed_valid &&
        rv->known.valid && rv->known.signed_valid) {
        int64_t diff_min = (int64_t)lv->known.min - (int64_t)rv->known.max;
        int64_t diff_max = (int64_t)lv->known.max - (int64_t)rv->known.min;

        if (diff_min >= -32768 && diff_max <= 32767) {
            emit_load_word_a(ic, lhs, 0);
            mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
            emit_alu_word(ic, M65_SBC, rhs, 0);
            mir_emit(ic->mf, ic->cur, invert_to_ge ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
                     mop_label(taken_bb->id));
            return;
        }
    }

    // Fast path: lhs < c or lhs >= c where c is a non-negative 16-bit constant
    if (get_const_word(ic, rhs, 0, &cval) && (cval & 0x8000u) == 0u) {
        emit_load_word_a(ic, lhs, 0);

        if (cval == 0u) {
            mir_emit(ic->mf, ic->cur, invert_to_ge ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
                     mop_label(taken_bb->id));
            return;
        }

        if (!invert_to_ge) {
            mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(taken_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)cval));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(taken_bb->id));
        } else {
            MirBlock *fail_bb = mir_func_add_block(ic->mf, "scmp_ge_f");

            mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(fail_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)cval));
            mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(taken_bb->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
            ic->cur = fail_bb;
        }

        return;
    }

    // Fast path: c < rhs (rhs > c) or c >= rhs (rhs <= c) where c is non-negative constant
    if (get_const_word(ic, lhs, 0, &cval) && cval < 0x7FFFu) {
        uint16_t bound = (uint16_t)(cval + 1u);

        emit_load_word_a(ic, rhs, 0);

        if (invert_to_ge) {
            // rhs <= c  <=>  rhs < 0 || (unsigned)rhs < c + 1
            mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(taken_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)bound));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(taken_bb->id));
        } else {
            // rhs > c  <=>  rhs >= 0 && (unsigned)rhs >= c + 1
            MirBlock *fail_bb = mir_func_add_block(ic->mf, "scmp_gt_f");

            mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(fail_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)bound));
            mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(taken_bb->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
            ic->cur = fail_bb;
        }

        return;
    }

    {
        MirBlock *no_ovf = mir_func_add_block(ic->mf, "scmp_novf");
        MirOp carry = M65_SEC;
        const IrInst *compare = ic->cur_ir_inst;

        if (compare && compare->op == IR_COND_BR) {
            compare = ic->ir->values[compare->ops[0]].def_inst;
        }

        // Keep a folded memory operand on the subtraction's right side
        if (compare && compare->op == IR_CMP && compare->prev == rv->def_inst &&
            rv->def_inst && !get_const_def(ic, rhs) &&
            !(ic->folded[rhs] && (rv->def_inst->op == IR_LOAD || rv->def_inst->op == IR_SLOT_LOAD))) {
            IrValId other = lhs;

            lhs = rhs;
            rhs = other;
            carry = M65_CLC;
            invert_to_ge = !invert_to_ge;
        }

        emit_load_word_a(ic, lhs, 0);
        mir_emit(ic->mf, ic->cur, carry, AM_IMP, MW_ANY, mop_none());
        emit_alu_word(ic, M65_SBC, rhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BVC, AM_REL, MW_ANY, mop_label(no_ovf->id));
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0x8000));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no_ovf->id));

        ic->cur = no_ovf;
        mir_emit(ic->mf, ic->cur, invert_to_ge ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
                 mop_label(taken_bb->id));
    }
}

static void emit_cmp_high_word(IselCtx *ic, IrValId lhs, IrValId rhs)
{
    const IrInst *call = ic->ir->values[lhs].def_inst;
    uint16_t value;

    // A long return already has its high word in X, and the low-word comparison preserves X
    if (call && call->op == IR_CALL && get_const_word(ic, rhs, 1, &value)) {
        mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_X), mop_vreg(vreg_w(ic, lhs, 1)), MW_A16);
        mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(value));
        return;
    }

    emit_load_word_a(ic, lhs, 1);
    emit_alu_word(ic, M65_CMP, rhs, 1);
}

static IrValId compare_word_source(const IselCtx *ic, const IrInst *cmp)
{
    IrValId source = cmp->ops[0];
    const IrInst *word = cmp->prev;

    if (ic->ir->values[source].type != IR_U8 || ic->ir->values[source].use_count != 2u ||
        !get_const_def(ic, cmp->ops[1]) || !word ||
        (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE &&
         cmp->u.cmp.pred != IR_CMP_ULT && cmp->u.cmp.pred != IR_CMP_ULE &&
         cmp->u.cmp.pred != IR_CMP_UGT && cmp->u.cmp.pred != IR_CMP_UGE)) {
        return source;
    }

    while (word && (word->op == IR_CONST || word->op == IR_NOP)) {
        word = word->prev;
    }

    // The other use has already made a word that stays live through this comparison
    if (word && word->op == IR_ZEXT && word->type == IR_U16 && word->ops[0] == source &&
        ic->ir->values[word->result].use_count && !ic->folded[word->result]) {
        return word->result;
    }

    return source;
}

static int masked_low_byte_source(const IselCtx *ic, IrValId value, IrValId *source)
{
    const IrValue *masked = &ic->ir->values[value];
    const IrInst *mask;
    uint16_t constant = 0;

    if (!ic->folded || !ic->folded[value] || masked->is_param || !masked->def_inst ||
        masked->def_inst->op != IR_AND || ir_type_bytes(masked->type) != 2u) {
        return 0;
    }

    mask = masked->def_inst;

    if (!get_const_word(ic, mask->ops[1], 0, &constant) || constant != 0x00FFu) {
        return 0;
    }

    *source = mask->ops[0];
    return 1;
}

// A bound aligned to the highest word makes the lower three words irrelevant
static int emit_aligned_wide_compare(IselCtx *ic, IrCmpPred pred, IrValId lhs, IrValId rhs,
                                     uint32_t words, MirBlock *target)
{
    const IrInst *bound = get_const_def(ic, rhs);
    IrValId value = lhs;
    int signed_order = pred >= IR_CMP_SLT;
    int at_least = pred == IR_CMP_UGE || pred == IR_CMP_UGT ||
                   pred == IR_CMP_SGE || pred == IR_CMP_SGT;
    int increment = pred == IR_CMP_UGT || pred == IR_CMP_ULE ||
                    pred == IR_CMP_SGT || pred == IR_CMP_SLE;
    uint32_t low_bits = (words - 1u) * 16u;
    uint64_t width_mask = words == 4u ? UINT64_MAX : UINT32_MAX;
    uint64_t threshold;
    uint16_t top;

    if (pred == IR_CMP_EQ || pred == IR_CMP_NE) {
        return 0;
    }

    if (!bound) {
        bound = get_const_def(ic, lhs);
        value = rhs;
        at_least = !at_least;
        increment = !increment;
    }

    if (!bound) {
        return 0;
    }

    threshold = bound->u.imm.u64 & width_mask;

    // Turn x > C and x <= C into tests against C + 1 without crossing the type limit
    if (increment) {
        if (threshold == (signed_order ? width_mask >> 1u : width_mask)) {
            return 0;
        }

        ++threshold;
    }

    if ((threshold & ((UINT64_C(1) << low_bits) - 1u)) != 0u) {
        return 0;
    }

    top = (uint16_t)(threshold >> low_bits);
    emit_load_word_a(ic, value, words - 1u);

    if (top == (signed_order ? 0u : 0x8000u)) {
        mir_emit(ic->mf, ic->cur, signed_order == at_least ? M65_BPL : M65_BMI,
                 AM_REL, MW_ANY, mop_label(target->id));
        return 1;
    }

    if (signed_order) {
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0x8000));
        top ^= 0x8000u;
    }

    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(top));
    mir_emit(ic->mf, ic->cur, at_least ? M65_BCS : M65_BCC, AM_REL, MW_ANY, mop_label(target->id));
    return 1;
}

// Emit branch to true_bb when comparison (lhs pred rhs) is true, else fall through
static int emit_binary32_literal_equality(IselCtx *ic, IrCmpPred pred, IrValId lhs,
                                          IrValId rhs, MirBlock *target)
{
    const IrInst *literal = get_const_def(ic, rhs);
    IrValId value = lhs;
    const IrInst *producer;
    uint32_t bits;
    MirBlock *different;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        (pred != IR_CMP_EQ && pred != IR_CMP_NE)) {
        return 0;
    }

    if (!literal) {
        literal = get_const_def(ic, lhs);
        value = rhs;
    }

    if (!literal) {
        return 0;
    }

    bits = (uint32_t)literal->u.imm.u64 & UINT32_C(0x7fffffff);

    if (bits > UINT32_C(0x7f800000)) {
        return 0;
    }

    if (!bits) {
        // The two encodings of zero differ only in the sign bit
        emit_load_word_a(ic, value, 1);
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        emit_alu_word(ic, M65_ORA, value, 0);
        mir_emit(ic->mf, ic->cur, pred == IR_CMP_EQ ? M65_BEQ : M65_BNE,
                 AM_REL, MW_ANY, mop_label(target->id));
        return 1;
    }

    producer = ic->ir->values[value].def_inst;

    if (producer && producer->op == IR_LOAD &&
        (producer->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    // Every nonzero value that can equal this literal has its exact bit pattern
    different = pred == IR_CMP_EQ ? mir_func_add_block(ic->mf, "fcmp32_different") : target;
    emit_load_word_a(ic, value, 1);
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(const_word(literal, 1)));
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(different->id));
    emit_load_word_a(ic, value, 0);
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(const_word(literal, 0)));
    mir_emit(ic->mf, ic->cur, pred == IR_CMP_EQ ? M65_BEQ : M65_BNE,
             AM_REL, MW_ANY, mop_label(target->id));

    if (pred == IR_CMP_EQ) {
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(different->id));
        ic->cur = different;
    }

    return 1;
}

static int emit_binary32_literal_order(IselCtx *ic, IrCmpPred pred, IrValId lhs,
                                      IrValId rhs, MirBlock *target)
{
    const IrInst *literal = get_const_def(ic, rhs);
    IrValId value = lhs;
    const IrInst *producer;
    uint32_t bits;
    uint32_t magnitude;
    int negative;
    int greater = pred == IR_CMP_SGT || pred == IR_CMP_SGE ||
                  pred == IR_CMP_UGT || pred == IR_CMP_UGE;
    int inclusive = pred == IR_CMP_SLE || pred == IR_CMP_SGE ||
                    pred == IR_CMP_ULE || pred == IR_CMP_UGE;
    int raw_at_least;
    MirBlock *check_nan;
    MirBlock *no;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        pred == IR_CMP_EQ || pred == IR_CMP_NE) {
        return 0;
    }

    if (!literal) {
        literal = get_const_def(ic, lhs);
        value = rhs;
        greater = !greater;
    }

    if (!literal) {
        return 0;
    }

    bits = (uint32_t)literal->u.imm.u64;
    magnitude = bits & UINT32_C(0x7fffffff);
    producer = ic->ir->values[value].def_inst;

    if (magnitude >= UINT32_C(0x7f800000) ||
        (producer && producer->op == IR_LOAD &&
         (producer->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
        return 0;
    }

    if (!magnitude) {
        no = mir_func_add_block(ic->mf, "fcmp32_zero_false");

        emit_load_word_a(ic, value, 1);

        if (!inclusive) {
            uint16_t inf_hi = greater ? 0x7F80u : 0xFF80u;
            uint16_t zero_hi = greater ? 0x0000u : 0x8000u;

            check_nan = mir_func_add_block(ic->mf, "fcmp32_zero_nan");
            mir_emit(ic->mf, ic->cur, greater ? M65_BMI : M65_BPL, AM_REL, MW_ANY,
                     mop_label(no->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)inf_hi));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(check_nan->id));
            mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(no->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)zero_hi));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));

            ic->cur = check_nan;
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));
        } else {
            uint16_t inf_hi = greater ? 0x7F80u : 0xFF80u;
            uint16_t opp_zero_hi = greater ? 0x8000u : 0x0000u;
            MirBlock *opp = mir_func_add_block(ic->mf, "fcmp32_zero_opp");

            mir_emit(ic->mf, ic->cur, greater ? M65_BMI : M65_BPL, AM_REL, MW_ANY,
                     mop_label(opp->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)inf_hi));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(target->id));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(no->id));
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));

            ic->cur = opp;
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)opp_zero_hi));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(no->id));
            emit_load_word_a(ic, value, 0);
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));
        }

        ic->cur = no;
        return 1;
    }

    negative = (bits >> 31) != 0u;
    raw_at_least = greater != negative;
    bits += inclusive != raw_at_least;
    check_nan = mir_func_add_block(ic->mf, "fcmp32_check_nan");
    no = mir_func_add_block(ic->mf, "fcmp32_false");

    emit_load_word_a(ic, value, 1);
    mir_emit(ic->mf, ic->cur, negative ? M65_BPL : M65_BMI, AM_REL, MW_ANY,
             mop_label((raw_at_least ? no : check_nan)->id));

    // Within one sign, a borrow from the low word completes the unsigned comparison
    if ((uint16_t)bits) {
        emit_load_word_a(ic, value, 0);
        mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((uint16_t)bits));
        emit_load_word_a(ic, value, 1);
        mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(bits >> 16));
    } else {
        mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(bits >> 16));
    }

    // NaN encodings are above every finite magnitude, so a smaller raw value is already ordered
    mir_emit(ic->mf, ic->cur, raw_at_least ? M65_BCS : M65_BCC, AM_REL, MW_ANY,
             mop_label((raw_at_least ? check_nan : target)->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));

    ic->cur = check_nan;
    emit_load_word_a(ic, value, 1);
    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0xff00));
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(target->id));
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(no->id));
    emit_load_word_a(ic, value, 0);
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(target->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no->id));

    ic->cur = no;
    return 1;
}

static int compare_loop_cursor_first(const IselCtx *ic, const IrInst *cmp)
{
    const IrFunc *f = ic->ir;
    const IrBlock *head = f->blocks[cmp->block_id];
    const IrInst *left = f->values[cmp->ops[0]].def_inst;
    const IrInst *right = f->values[cmp->ops[1]].def_inst;
    IrValId cursor;

    if ((ic->parser && ic->parser->no_register_loops) || !head->loop_depth ||
        (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !left || !right || left->op != IR_PTR_TO_INT || right->op != IR_PTR_TO_INT ||
        left->type != IR_U16 || right->type != IR_U16)
        return 0;

    cursor = right->ops[0];

    if (!f->values[cursor].is_param || f->values[cursor].def_block != head->id ||
        f->values[cursor].type != IR_PTR16 || f->values[cursor].addr_space != AS_NEAR)
        return 0;

    left = f->values[left->ops[0]].def_inst;

    if (!left || left->op != IR_PTR_ADD || left->type != IR_PTR16 || left->block_id != head->id)
        return 0;

    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *block = f->blocks[i];

        if (block->cold || block->loop_depth < head->loop_depth)
            continue;

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_STORE && inst->ops[0] == cursor && inst->u.mem.access_bytes == 2u)
                return 1;
        }
    }

    return 0;
}

static void emit_signed_wide_branch(IselCtx *ic, IrCmpPred pred, IrValId lhs, IrValId rhs,
                                    uint32_t words, MirBlock *target)
{
    MirBlock *no_overflow = mir_func_add_block(ic->mf, "scmp_no_overflow");
    int ge = pred == IR_CMP_SGE || pred == IR_CMP_SLE;

    if (pred == IR_CMP_SGT || pred == IR_CMP_SLE) {
        IrValId swap = lhs;

        lhs = rhs;
        rhs = swap;
    }

    // The high word's sign and overflow determine the ordering of the full subtraction
    mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());

    for (uint32_t word = 0; word < words; ++word) {
        emit_load_word_a(ic, lhs, word);
        emit_alu_word(ic, M65_SBC, rhs, word);
    }

    mir_emit(ic->mf, ic->cur, M65_BVC, AM_REL, MW_ANY, mop_label(no_overflow->id));
    mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0x8000));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(no_overflow->id));
    ic->cur = no_overflow;
    mir_emit(ic->mf, ic->cur, ge ? M65_BPL : M65_BMI, AM_REL, MW_ANY, mop_label(target->id));
}

// The left value was just computed here, or by the only predecessor that then branched on it,
// so A most likely still holds it and the compare can skip reloading it
static int lhs_fresh_in_a(const IselCtx *ic, IrValId lhs)
{
    const IrBlock *block;
    const IrInst *branch;
    const IrInst *test;

    if (!ic->cur_ir_inst) {
        return 0;
    }

    if (ic->ir->values[lhs].def_block == ic->cur_ir_inst->block_id) {
        return 1;
    }

    block = ic->ir->blocks[ic->cur_ir_inst->block_id];

    if (block->pred_count != 1u || block->preds[0] != ic->ir->values[lhs].def_block) {
        return 0;
    }

    branch = ic->ir->blocks[block->preds[0]]->last;
    test = branch && branch->op == IR_COND_BR ? ic->ir->values[branch->ops[0]].def_inst : NULL;
    return test && test->op == IR_CMP && test->ops[0] == lhs && test->next == branch;
}

static void emit_cmp_branch(IselCtx *ic, const IrInst *comparison, MirBlock *true_bb, MirBlock *false_bb)
{
    IrCmpPred pred = comparison->u.cmp.pred;
    IrValId lhs = compare_word_source(ic, comparison);
    IrValId rhs = comparison->ops[1];
    IrType op_type = ic->ir->values[lhs].type;
    uint32_t nw = type_word_count(op_type);
    int is_fp = ir_type_is_float(op_type);

    if (emit_indexed_word_equality(ic, comparison, true_bb) ||
        emit_long_memory_equality(ic, comparison, true_bb)) {
        return;
    }

    // A signed comparison against zero needs only the sign bit of the highest word
    if (!is_fp && nw >= 2u &&
        (pred == IR_CMP_SLT || pred == IR_CMP_SGE || pred == IR_CMP_SGT || pred == IR_CMP_SLE)) {
        int zero_on_left = pred == IR_CMP_SGT || pred == IR_CMP_SLE;
        const IrInst *zero = get_const_def(ic, zero_on_left ? lhs : rhs);

        if (zero && zero->u.imm.u64 == 0u) {
            emit_load_word_a(ic, zero_on_left ? rhs : lhs, nw - 1u);
            mir_emit(ic->mf, ic->cur, (pred == IR_CMP_SLT || pred == IR_CMP_SGT) ? M65_BMI : M65_BPL,
                     AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }

        // Positive or non-positive tests check the sign, then whether any lower word is set
        zero = get_const_def(ic, zero_on_left ? rhs : lhs);

        if (zero && zero->u.imm.u64 == 0u && nw == 2u) {
            IrValId value = zero_on_left ? lhs : rhs;
            int positive = pred == IR_CMP_SGT || pred == IR_CMP_SLT;
            MirBlock *fail_bb = mir_func_add_block(ic->mf, "scmp_zero_f");

            emit_load_word_a(ic, value, 1u);
            mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY,
                     mop_label(positive ? fail_bb->id : true_bb->id));
            emit_alu_word(ic, M65_ORA, value, 0u);
            mir_emit(ic->mf, ic->cur, positive ? M65_BNE : M65_BEQ, AM_REL, MW_ANY,
                     mop_label(true_bb->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
            ic->cur = fail_bb;
            return;
        }
    }

    if (!is_fp && nw >= 2u && ir_type_is_int(op_type) &&
        (nw == 4u || !ic->parser || !ic->parser->no_strength_reduction) &&
        emit_aligned_wide_compare(ic, pred, lhs, rhs, nw, true_bb)) {
        return;
    }

    if (op_type == IR_F32 && (emit_binary32_literal_equality(ic, pred, lhs, rhs, true_bb) ||
                              emit_binary32_literal_order(ic, pred, lhs, rhs, true_bb))) {
        return;
    }

    if (is_fp || nw >= 2u) {
        const char *helper;

        if (op_type == IR_F32) {
            emit_load_dp_wide(ic, lhs, 0x02);
            emit_load_dp_wide(ic, rhs, 0x06);
            helper = (pred == IR_CMP_EQ || pred == IR_CMP_NE) ? "__fcmp32_equal" : "__fcmp32";
        } else if (op_type == IR_F64) {
            emit_load_dp_wide(ic, lhs, 0x02);
            emit_load_dp_wide(ic, rhs, 0x0A);
            helper = (pred == IR_CMP_EQ || pred == IR_CMP_NE) ? "__dcmp" : "__dcmp_signal";
        } else if (nw == 4u) {
            int is_signed = (pred == IR_CMP_SLT || pred == IR_CMP_SLE ||
                             pred == IR_CMP_SGT || pred == IR_CMP_SGE);
            uint16_t rc0 = 0, rc1 = 0, rc2 = 0, rc3 = 0;
            int rhs_is_zero = get_const_word(ic, rhs, 0, &rc0) &&
                              get_const_word(ic, rhs, 1, &rc1) &&
                              get_const_word(ic, rhs, 2, &rc2) &&
                              get_const_word(ic, rhs, 3, &rc3) &&
                              rc0 == 0u && rc1 == 0u && rc2 == 0u && rc3 == 0u;

            // Inline 64-bit equality/inequality and signed comparisons against zero
            if (pred == IR_CMP_EQ || pred == IR_CMP_NE) {
                if (rhs_is_zero) {
                    emit_load_word_a(ic, lhs, 0);
                    emit_alu_word(ic, M65_ORA, lhs, 1);
                    emit_alu_word(ic, M65_ORA, lhs, 2);
                    emit_alu_word(ic, M65_ORA, lhs, 3);
                    mir_emit(ic->mf, ic->cur, (pred == IR_CMP_EQ) ? M65_BEQ : M65_BNE,
                             AM_REL, MW_ANY, mop_label(true_bb->id));
                    return;
                }

                {
                    MirBlock *fail_bb = mir_func_add_block(ic->mf, "cmp64_f");

                    if (pred == IR_CMP_EQ) {
                        for (int w = 3; w >= 0; --w) {
                            emit_load_word_a(ic, lhs, (uint32_t)w);
                            emit_alu_word(ic, M65_CMP, rhs, (uint32_t)w);
                            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(fail_bb->id));
                        }

                        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(true_bb->id));
                        ic->cur = fail_bb;
                        return;
                    }

                    for (int w = 3; w >= 0; --w) {
                        emit_load_word_a(ic, lhs, (uint32_t)w);
                        emit_alu_word(ic, M65_CMP, rhs, (uint32_t)w);
                        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
                    }

                    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    ic->cur = fail_bb;
                    return;
                }
            }

            if (rhs_is_zero && (pred == IR_CMP_SLT || pred == IR_CMP_SGE)) {
                emit_load_word_a(ic, lhs, 3);
                mir_emit(ic->mf, ic->cur, (pred == IR_CMP_SLT) ? M65_BMI : M65_BPL,
                         AM_REL, MW_ANY, mop_label(true_bb->id));
                return;
            }

            if (rhs_is_zero && (pred == IR_CMP_SLE || pred == IR_CMP_SGT)) {
                MirBlock *fail_bb = mir_func_add_block(ic->mf, "cmp64_z");

                emit_load_word_a(ic, lhs, 3);

                if (pred == IR_CMP_SLE) {
                    mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(true_bb->id));
                    emit_alu_word(ic, M65_ORA, lhs, 2);
                    emit_alu_word(ic, M65_ORA, lhs, 1);
                    emit_alu_word(ic, M65_ORA, lhs, 0);
                    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
                } else {
                    mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    emit_alu_word(ic, M65_ORA, lhs, 2);
                    emit_alu_word(ic, M65_ORA, lhs, 1);
                    emit_alu_word(ic, M65_ORA, lhs, 0);
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
                }

                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                ic->cur = fail_bb;
                return;
            }

            // Inline unsigned 64-bit ordering (high word down to low word)
            if (!is_signed) {
                IrValId a = lhs;
                IrValId b = rhs;
                int want_ge = 0;
                MirBlock *fail_bb = mir_func_add_block(ic->mf, "ucmp64_f");

                if (pred == IR_CMP_UGT) {
                    a = rhs;
                    b = lhs;
                } else if (pred == IR_CMP_ULE) {
                    a = rhs;
                    b = lhs;
                    want_ge = 1;
                } else if (pred == IR_CMP_UGE) {
                    want_ge = 1;
                }

                for (int w = 3; w >= 1; --w) {
                    emit_load_word_a(ic, a, (uint32_t)w);
                    emit_alu_word(ic, M65_CMP, b, (uint32_t)w);
                    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY,
                             mop_label(want_ge ? fail_bb->id : true_bb->id));
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY,
                             mop_label(want_ge ? true_bb->id : fail_bb->id));
                }

                emit_load_word_a(ic, a, 0);
                emit_alu_word(ic, M65_CMP, b, 0);
                mir_emit(ic->mf, ic->cur, want_ge ? M65_BCS : M65_BCC, AM_REL, MW_ANY,
                         mop_label(true_bb->id));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                ic->cur = fail_bb;
                return;
            }

            emit_signed_wide_branch(ic, pred, lhs, rhs, nw, true_bb);
            return;
        } else {
            int is_signed = (pred == IR_CMP_SLT || pred == IR_CMP_SLE ||
                             pred == IR_CMP_SGT || pred == IR_CMP_SGE);

            // Inline 32-bit equality and unsigned ordering without __ucmp32 helper calls
            if (!is_signed) {
                if (pred == IR_CMP_EQ || pred == IR_CMP_NE) {
                    uint16_t rc0 = 0;
                    uint16_t rc1 = 0;
                    uint16_t lc0 = 0;
                    uint16_t lc1 = 0;

                    if (get_const_word(ic, rhs, 0, &rc0) && get_const_word(ic, rhs, 1, &rc1) &&
                        rc0 == 0u && rc1 == 0u) {
                        emit_load_word_a(ic, lhs, 0);
                        emit_alu_word(ic, M65_ORA, lhs, 1);
                        mir_emit(ic->mf, ic->cur, (pred == IR_CMP_EQ) ? M65_BEQ : M65_BNE,
                                 AM_REL, MW_ANY, mop_label(true_bb->id));
                        return;
                    }

                    if (get_const_word(ic, lhs, 0, &lc0) && get_const_word(ic, lhs, 1, &lc1) &&
                        lc0 == 0u && lc1 == 0u) {
                        emit_load_word_a(ic, rhs, 0);
                        emit_alu_word(ic, M65_ORA, rhs, 1);
                        mir_emit(ic->mf, ic->cur, (pred == IR_CMP_EQ) ? M65_BEQ : M65_BNE,
                                 AM_REL, MW_ANY, mop_label(true_bb->id));
                        return;
                    }
                }

                {
                    MirBlock *fail_bb = mir_func_add_block(ic->mf, "cmp32_f");

                if (pred == IR_CMP_EQ) {
                    emit_load_word_a(ic, lhs, 0);
                    emit_alu_word(ic, M65_CMP, rhs, 0);
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    emit_cmp_high_word(ic, lhs, rhs);
                    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
                    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    ic->cur = fail_bb;
                    return;
                }

                if (pred == IR_CMP_NE) {
                    emit_load_word_a(ic, lhs, 0);
                    emit_alu_word(ic, M65_CMP, rhs, 0);
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
                    emit_cmp_high_word(ic, lhs, rhs);
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
                    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    ic->cur = fail_bb;
                    return;
                }

                {
                    IrValId a = lhs;
                    IrValId b = rhs;
                    int want_ge = 0;

                    if (pred == IR_CMP_UGT) {
                        a = rhs;
                        b = lhs;
                    } else if (pred == IR_CMP_ULE) {
                        a = rhs;
                        b = lhs;
                        want_ge = 1;
                    } else if (pred == IR_CMP_UGE) {
                        want_ge = 1;
                    }

                    // Compare high words first; break ties on low words
                    emit_load_word_a(ic, a, 1);
                    emit_alu_word(ic, M65_CMP, b, 1);

                    if (want_ge) {
                        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(fail_bb->id));
                        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
                        emit_load_word_a(ic, a, 0);
                        emit_alu_word(ic, M65_CMP, b, 0);
                        mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(true_bb->id));
                    } else {
                        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(true_bb->id));
                        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(fail_bb->id));
                        emit_load_word_a(ic, a, 0);
                        emit_alu_word(ic, M65_CMP, b, 0);
                        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(true_bb->id));
                    }

                    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(fail_bb->id));
                    ic->cur = fail_bb;
                    return;
                }
                }
            }

            emit_signed_wide_branch(ic, pred, lhs, rhs, nw, true_bb);
            return;
        }

        emit_helper_call(ic, helper);

        // Helpers return A = $FFFF (<), $0000 (==), $0001 (>), or $0002 (NaN)
        switch (pred) {
        case IR_CMP_EQ:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        case IR_CMP_NE:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        case IR_CMP_SLT:
        case IR_CMP_ULT:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0xFFFF));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        case IR_CMP_SGT:
        case IR_CMP_UGT:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(1));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        case IR_CMP_SLE:
        case IR_CMP_ULE:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0xFFFF));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        case IR_CMP_SGE:
        case IR_CMP_UGE:
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(1));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
            break;
        }

        return;
    }

    // Single-use bit test: (x & imm) == 0 / != 0 -> BIT #imm (preserves A across chains)
    if ((pred == IR_CMP_EQ || pred == IR_CMP_NE) && ir_type_bytes(op_type) <= 2u) {
        uint16_t zval = 0;

        if (get_const_word(ic, rhs, 0, &zval) && zval == 0u) {
            const IrValue *lv = &ic->ir->values[lhs];

            if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_AND &&
                ic->folded && ic->folded[lhs]) {
                uint16_t mask = 0;

                if (get_const_word(ic, lv->def_inst->ops[1], 0, &mask)) {
                    if (ir_type_bytes(op_type) == 1u) {
                        mask &= 0x00FFu;
                    }

                    emit_load_word_a(ic, lv->def_inst->ops[0], 0);
                    mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm((int32_t)mask));
                    mir_emit(ic->mf, ic->cur, (pred == IR_CMP_EQ) ? M65_BEQ : M65_BNE,
                             AM_REL, MW_ANY, mop_label(true_bb->id));
                    return;
                }
            }
        }
    }

    // Promoted unsigned bytes can compare their low bytes without materializing word masks
    if (ir_type_bytes(op_type) == 2u && (pred == IR_CMP_EQ || pred == IR_CMP_NE)) {
        IrValId lhs_byte = IR_VAL_NONE;
        IrValId rhs_byte = IR_VAL_NONE;

        if (masked_low_byte_source(ic, lhs, &lhs_byte) &&
            masked_low_byte_source(ic, rhs, &rhs_byte)) {
            emit_load_byte_a8(ic, lhs_byte);
            emit_alu_byte_a8(ic, M65_CMP, rhs_byte);
            mir_emit(ic->mf, ic->cur, pred == IR_CMP_EQ ? M65_BEQ : M65_BNE,
                     AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }
    }

    // 8-bit integer comparison in native M8 only when at least one operand is M8 (folded/byte_only)
    if (ir_type_bytes(op_type) == 1u &&
        (pred == IR_CMP_EQ || pred == IR_CMP_NE ||
         (op_type != IR_I8 &&
          (pred == IR_CMP_ULT || pred == IR_CMP_ULE ||
           pred == IR_CMP_UGT || pred == IR_CMP_UGE))) &&
        ((ic->byte_only && (ic->byte_only[lhs] || ic->byte_only[rhs])) ||
         (ic->folded && (ic->folded[lhs] || ic->folded[rhs])))) {
        IrValId a = lhs;
        IrValId b = rhs;
        MirOp br_op = M65_BEQ;
        uint16_t imm = 0;

        // Avoid reloading LHS for unsigned byte x > C / x <= C when C < 0xFF
        if ((pred == IR_CMP_UGT || pred == IR_CMP_ULE) &&
            get_const_word(ic, rhs, 0, &imm) && (imm & 0xFFu) < 0xFFu) {
            emit_load_byte_a8(ic, lhs);
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A8,
                     mop_imm((int32_t)((imm & 0xFFu) + 1u)));
            mir_emit(ic->mf, ic->cur, (pred == IR_CMP_UGT) ? M65_BCS : M65_BCC,
                     AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }

        if (pred == IR_CMP_NE) {
            br_op = M65_BNE;
        } else if (pred == IR_CMP_ULT) {
            br_op = M65_BCC;
        } else if (pred == IR_CMP_UGE) {
            br_op = M65_BCS;
        } else if (pred == IR_CMP_UGT) {
            a = rhs;
            b = lhs;
            br_op = M65_BCC;
        } else if (pred == IR_CMP_ULE) {
            a = rhs;
            b = lhs;
            br_op = M65_BCS;
        }

        if ((pred == IR_CMP_EQ || pred == IR_CMP_NE) &&
            try_emit_dual_folded_byte_alu(ic, M65_CMP, a, b, 0)) {
            mir_emit(ic->mf, ic->cur, br_op, AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }

        emit_load_byte_a8(ic, a);

        if ((pred == IR_CMP_EQ || pred == IR_CMP_NE) &&
            get_const_word(ic, b, 0, &imm) && (imm & 0xFFu) == 0u) {
            mir_emit(ic->mf, ic->cur, br_op, AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }

        emit_alu_byte_a8(ic, M65_CMP, b);
        mir_emit(ic->mf, ic->cur, br_op, AM_REL, MW_ANY, mop_label(true_bb->id));
        return;
    }

    // 16-bit integer comparison
    // Carry-guarded word sum: ~b < a / a > ~b <=> clc; lda a; adc b; bcs (and duals)
    if (ir_type_bytes(op_type) == 2u && ic->folded &&
        (pred == IR_CMP_ULT || pred == IR_CMP_UGE ||
         pred == IR_CMP_UGT || pred == IR_CMP_ULE)) {
        IrValId a_v = IR_VAL_NONE;
        IrValId b_v = IR_VAL_NONE;
        int want_carry = 0;
        IrValId cand_not = IR_VAL_NONE;
        IrValId other_v = IR_VAL_NONE;

        if (pred == IR_CMP_ULT || pred == IR_CMP_UGE) {
            cand_not = lhs;
            other_v = rhs;
            want_carry = (pred == IR_CMP_ULT);
        } else {
            cand_not = rhs;
            other_v = lhs;
            want_carry = (pred == IR_CMP_UGT);
        }

        if (ic->folded[cand_not] && !ic->ir->values[cand_not].is_param &&
            ic->ir->values[cand_not].def_inst) {
            const IrInst *nd = ic->ir->values[cand_not].def_inst;

            if (nd->op == IR_NOT) {
                a_v = other_v;
                b_v = nd->ops[0];
            } else if (nd->op == IR_XOR && nd->op_count == 2u) {
                uint16_t kc = 0;

                if (get_const_word(ic, nd->ops[1], 0, &kc) && kc == 0xFFFFu) {
                    a_v = other_v;
                    b_v = nd->ops[0];
                } else if (get_const_word(ic, nd->ops[0], 0, &kc) && kc == 0xFFFFu) {
                    a_v = other_v;
                    b_v = nd->ops[1];
                }
            }
        }

        if (a_v != IR_VAL_NONE) {
            IrValId reuse_sum = IR_VAL_NONE;

            // If the no-carry target block computes add(a_v, b_v), save A before branch (sta preserves C!)
            if (ic->cur_ir_inst && ic->cur_ir_inst->op == IR_COND_BR) {
                IrBlockId nc_bid = want_carry ? ic->cur_ir_inst->u.cond_br.false_target
                                              : ic->cur_ir_inst->u.cond_br.true_target;
                const IrBlock *nc_b = ic->ir->blocks[nc_bid];

                if (nc_b->pred_count == 1u) {
                    const IrInst *si;

                    for (si = nc_b->first; si; si = si->next) {
                        if (si->op == IR_ADD && si->op_count == 2u &&
                            ir_type_bytes(si->type) == 2u && ic->folded[si->result] &&
                            ((si->ops[0] == a_v && si->ops[1] == b_v) ||
                             (si->ops[0] == b_v && si->ops[1] == a_v))) {
                            reuse_sum = si->result;
                            break;
                        }
                    }
                }
            }

            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            emit_load_word_a(ic, a_v, 0);
            emit_alu_word(ic, M65_ADC, b_v, 0);

            if (reuse_sum != IR_VAL_NONE) {
                emit_store_a_word(ic, reuse_sum, 0);
            }

            mir_emit(ic->mf, ic->cur, want_carry ? M65_BCS : M65_BCC,
                     AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }
    }

    // Avoid spilling LHS for unsigned x > C and x <= C when C < 0xFFFF
    if (pred == IR_CMP_UGT || pred == IR_CMP_ULE) {
        uint16_t cval = 0;

        if (get_const_word(ic, rhs, 0, &cval) && cval < 0xFFFFu) {
            emit_load_word_a(ic, lhs, 0);
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)(cval + 1u)));
            mir_emit(ic->mf, ic->cur, (pred == IR_CMP_UGT) ? M65_BCS : M65_BCC,
                     AM_REL, MW_ANY, mop_label(true_bb->id));
            return;
        }
    }

    if (compare_loop_cursor_first(ic, comparison)) {
        // Keep the cursor eligible for X by comparing against the temporary address in memory
        IrValId tmp = lhs;
        lhs = rhs;
        rhs = tmp;
    }

    switch (pred) {
    case IR_CMP_EQ:
        emit_load_word_a(ic, lhs, 0);
        emit_alu_word(ic, M65_CMP, rhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(true_bb->id));
        break;
    case IR_CMP_NE:
        emit_load_word_a(ic, lhs, 0);
        emit_alu_word(ic, M65_CMP, rhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(true_bb->id));
        break;
    case IR_CMP_ULT:
        emit_load_word_a(ic, lhs, 0);
        emit_alu_word(ic, M65_CMP, rhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(true_bb->id));
        break;
    case IR_CMP_UGE:
        emit_load_word_a(ic, lhs, 0);
        emit_alu_word(ic, M65_CMP, rhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(true_bb->id));
        break;
    case IR_CMP_UGT:
        if (false_bb != NULL && !get_const_def(ic, lhs) && !get_const_def(ic, rhs) &&
            lhs_fresh_in_a(ic, lhs)) {
            emit_load_word_a(ic, lhs, 0);
            emit_alu_word(ic, M65_CMP, rhs, 0);
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(false_bb->id));
            mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(true_bb->id));
        } else {
            emit_load_word_a(ic, rhs, 0);
            emit_alu_word(ic, M65_CMP, lhs, 0);
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(true_bb->id));
        }

        break;
    case IR_CMP_ULE:
        emit_load_word_a(ic, rhs, 0);
        emit_alu_word(ic, M65_CMP, lhs, 0);
        mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(true_bb->id));
        break;
    case IR_CMP_SLT:
        emit_signed_lt16_branch(ic, lhs, rhs, true_bb, false_bb, 0);
        break;
    case IR_CMP_SGE:
        emit_signed_lt16_branch(ic, lhs, rhs, true_bb, false_bb, 1);
        break;
    case IR_CMP_SGT:
        emit_signed_lt16_branch(ic, rhs, lhs, true_bb, false_bb, 0);
        break;
    case IR_CMP_SLE:
        emit_signed_lt16_branch(ic, rhs, lhs, true_bb, false_bb, 1);
        break;
    }
}

static void emit_cmp_inst(IselCtx *ic, const IrInst *inst)
{
    MirBlock *true_bb;
    MirBlock *done_bb;
    MirBlock *start = ic->cur;
    MirInst *previous = start->last;
    MirInst *branch;
    MirInst *scan;
    uint16_t right;

    if (inst->u.cmp.pred == IR_CMP_SLT && ic->ir->values[inst->ops[0]].type == IR_I16 &&
        get_const_word(ic, inst->ops[1], 0, &right) && right == 0u) {
        // Move the sign bit through carry to form a zero or one result
        emit_load_word_a(ic, inst->ops[0], 0);
        mir_emit(ic->mf, start, M65_ASL, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, start, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        mir_emit(ic->mf, start, M65_ROL, AM_ACC, MW_A16, mop_none());
        emit_store_a_word(ic, inst->result, 0);
        return;
    }

    true_bb = mir_func_add_block(ic->mf, "cmp_t");
    emit_cmp_branch(ic, inst, true_bb, NULL);
    branch = ic->cur->last;

    // A single carry test already has the answer in the processor flags
    if (ic->cur == start && branch && (branch->op == M65_BCS || branch->op == M65_BCC)) {
        scan = previous ? previous->next : start->first;

        while (scan != branch && !mir_op_is_branch(scan->op)) {
            scan = scan->next;
        }

        if (scan == branch) {
            mir_block_remove(start, branch);

            if (branch->op == M65_BCS) {
                mir_emit(ic->mf, start, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
                mir_emit(ic->mf, start, M65_ROL, AM_ACC, MW_A16, mop_none());
            } else {
                mir_emit(ic->mf, start, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
                mir_emit(ic->mf, start, M65_BCC, AM_REL, MW_ANY, mop_label(true_bb->id));
                mir_emit(ic->mf, start, M65_DEC, AM_ACC, MW_A16, mop_none());
            }

            mir_emit(ic->mf, start, M65_BRA, AM_REL, MW_ANY, mop_label(true_bb->id));
            ic->cur = true_bb;
            emit_store_a_word(ic, inst->result, 0);
            return;
        }
    }

    done_bb = mir_func_add_block(ic->mf, "cmp_done");
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

    ic->cur = true_bb;
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(1));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

    ic->cur = done_bb;
    emit_store_a_word(ic, inst->result, 0);
}

static const char *add_rodata_table(IselCtx *ic, const char *prefix, const uint8_t *bytes, size_t size)
{
    char name[96];
    unsigned label = ic->cb && ic->cb->alloc_label
        ? ic->cb->alloc_label(ic->cb_ctx) : ic->mf->rodata_count + 1u;

    snprintf(name, sizeof name, "__%s_%s_%u", prefix, ic->parser ? ic->parser->unit : "unit", label);
    return mir_func_add_rodata(ic->mf, name, bytes, size);
}

static void emit_table_lookup(IselCtx *ic, const IrInst *inst)
{
    unsigned width = ir_type_bytes(inst->type);
    const char *table = NULL;

    for (uint32_t i = 0; i < ic->mf->rodata_count; ++i) {
        const MirRodataTable *data = &ic->mf->rodata_tables[i];

        if (data->len == inst->u.lookup.size && !memcmp(data->bytes, inst->u.lookup.bytes, data->len)) {
            table = data->name;
            break;
        }
    }

    if (!table) {
        table = add_rodata_table(ic, "lookup", inst->u.lookup.bytes, inst->u.lookup.size);
    }

    if (inst->u.lookup.mask) {
        emit_load_word_a(ic, inst->ops[0], 0);
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(inst->u.lookup.mask));

        if (width == 2u) {
            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
    } else {
        emit_load_word_x(ic, inst->ops[0]);
    }

    mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG_X, width == 2u ? MW_A16 : MW_A8,
             mop_sym(table, 0, 0, 1));

    if (width == 1u && ic->byte_only[inst->result]) {
        emit_store_a_byte(ic, inst->result);
    } else {
        if (inst->type == IR_I8) {
            emit_sign_extend_8_to_16(ic);
        } else if (width == 1u) {
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
        }

        emit_store_a_word(ic, inst->result, 0);
    }
}

static const char *add_shift_table(IselCtx *ic, const uint8_t *bytes, size_t len)
{
    return ic->cb && ic->cb->shift_table
        ? ic->cb->shift_table(ic->cb_ctx, bytes, len)
        : add_rodata_table(ic, "shift", bytes, len);
}

static int emit_bounded_shift(IselCtx *ic, const IrInst *inst)
{
    const IrInst *literal = get_const_def(ic, inst->ops[0]);
    IrValId index = unwrap_bitcast(ic, inst->ops[1]);
    const IrInst *def = ic->ir->values[index].def_inst;
    uint32_t offset = 0;
    uint32_t scale = 1;
    uint16_t k;
    uint16_t base;
    uint32_t count;
    uint16_t values[16];
    uint8_t bytes[32];
    uint32_t i;
    int same_high = 1;
    int descending = 0;
    uint16_t multiplier = 1;
    int invert_byte = 0;
    IrValId result = inst->result;
    const char *table;

    if (!literal || (ic->parser && ic->parser->lut_synthesis_mode < OPT_LUT_SMALL)) {
        return 0;
    }

    if (def && def->op == IR_ADD && get_const_word(ic, def->ops[1], 0, &k) && k < 16u) {
        offset = k;
        index = unwrap_bitcast(ic, def->ops[0]);
        def = ic->ir->values[index].def_inst;
    } else if (def && def->op == IR_SUB && get_const_word(ic, def->ops[0], 0, &k)) {
        offset = k;
        descending = 1;
        index = unwrap_bitcast(ic, def->ops[1]);
        def = ic->ir->values[index].def_inst;
    }

    if (def && (def->op == IR_SHL || def->op == IR_MUL) &&
        get_const_word(ic, def->ops[1], 0, &k) &&
        ((def->op == IR_SHL && k <= 3u) || (def->op == IR_MUL && k >= 1u && k <= 8u))) {
        scale = def->op == IR_SHL ? (1u << k) : k;
        index = unwrap_bitcast(ic, def->ops[0]);
    }

    if (ir_type_bytes(ic->ir->values[index].type) != 2u) {
        return 0;
    }

    {
        uint64_t upper = unsigned_max_at(ic, index, inst->block_id);

        if (upper > 15u) {
            return 0;
        }

        count = (uint32_t)upper + 1u;
    }

    // Fold a single-use word product into the table so the lookup returns the complete result
    if (ic->folded && ic->ir->values[result].use_count == 1u) {
        const IrInst *consumer = inst->next;

        while (consumer && consumer->op == IR_CONST) {
            consumer = consumer->next;
        }

        if (consumer && consumer->op == IR_MUL && !ic->folded[consumer->result] &&
            ir_type_bytes(consumer->type) == 2u &&
            ((consumer->ops[0] == result && get_const_word(ic, consumer->ops[1], 0, &multiplier)) ||
             (consumer->ops[1] == result && get_const_word(ic, consumer->ops[0], 0, &multiplier)))) {
            result = consumer->result;
            ic->folded[result] = 1;
        }
    }

    // A byte complement can be stored directly in each entry of the shift table
    if (ic->folded && ic->ir->values[result].use_count == 1u) {
        const IrInst *narrow = ic->ir->values[result].def_inst->next;
        const IrInst *invert = narrow ? narrow->next : NULL;

        if (narrow && narrow->op == IR_TRUNC && narrow->type == IR_U8 && narrow->ops[0] == result &&
            !ic->folded[narrow->result] && ic->ir->values[narrow->result].use_count == 1u &&
            invert && invert->op == IR_NOT && invert->type == IR_U8 && invert->ops[0] == narrow->result &&
            !ic->folded[invert->result]) {
            invert_byte = 1;
            result = invert->result;
            ic->folded[narrow->result] = 1;
            ic->folded[result] = 1;
        }
    }

    base = const_word(literal, 0);

    for (i = 0; i < count; ++i) {
        uint32_t shift = (offset + (descending ? 0u - i * scale : i * scale)) & 15u;
        uint16_t value;

        if (inst->op == IR_SHL) {
            value = (uint16_t)((uint32_t)base << shift);
        } else {
            value = base >> shift;

            if (inst->op == IR_ASHR && (base & 0x8000u)) {
                value |= (uint16_t)~(0xffffu >> shift);
            }
        }

        value = (uint16_t)((uint32_t)value * multiplier);
        if (invert_byte) {
            value = (uint8_t)~value;
        }

        values[i] = value;

        if ((value ^ values[0]) & 0xff00u) {
            same_high = 0;
        }
    }

    for (i = 0; i < count; ++i) {
        if (same_high) {
            bytes[i] = (uint8_t)values[i];
        } else {
            bytes[i * 2u] = (uint8_t)values[i];
            bytes[i * 2u + 1u] = (uint8_t)(values[i] >> 8);
        }
    }

    size_t len = same_high ? count : 2u * count;

    table = add_shift_table(ic, bytes, len);

    if (!same_high) {
        emit_load_word_a(ic, index, 0);
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG_X, MW_A16, mop_sym(table, 0, 0, 1));
    } else {
        int byte_out = ic->byte_only && ic->byte_only[result];
        const IrInst *next = ic->ir->values[result].def_inst->next;

        emit_load_word_x(ic, index);
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG_X, MW_A8, mop_sym(table, 0, 0, 1));

        if (ic->byte_only && ic->ir->values[result].use_count == 1u && next &&
            next->op == IR_TRUNC && next->ops[0] == result && next->type == IR_U8) {
            byte_out |= ic->byte_only[next->result];
        }

        if (byte_out) {
            emit_store_a_byte(ic, result);
            return 1;
        }

        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));

        if (values[0] & 0xff00u) {
            mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(values[0] & 0xff00u));
        }
    }

    emit_store_a_word(ic, result, 0);
    return 1;
}

static void emit_byte_popcount(IselCtx *ic, const IrInst *inst)
{
    if (!ic->byte_bit_counts) {
        // The last zero makes the 16-bit read at index 255 stay inside the table
        uint8_t counts[257] = {0};

        for (uint32_t i = 1u; i < 256u; ++i) {
            counts[i] = (uint8_t)(counts[i >> 1] + (i & 1u));
        }

        ic->byte_bit_counts = add_rodata_table(ic, "bit_count", counts, sizeof counts);
    }

    emit_load_word_x(ic, inst->ops[0]);
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG_X, MW_A16, mop_sym(ic->byte_bit_counts, 0, 0, 1));
    ic->cur->last->src.ignored_read_byte = MIR_IGNORE_HIGH;
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x0f));
    emit_store_a_word(ic, inst->result, 0);
}

static void emit_middle_word(IselCtx *ic, IrValId source);
static void emit_crc_index_input(IselCtx *ic, const IrInst *inst, uint32_t high_word);

static void emit_crc8(IselCtx *ic, const IrInst *inst)
{
    uint8_t bytes[1024];
    uint32_t width = ir_type_bytes(inst->type);
    uint32_t words = width / 2u;
    uint32_t high_bit = 1u << (width * 8u - 1u);
    uint32_t mask = high_bit | (high_bit - 1u);
    uint32_t polynomial = (uint32_t)get_const_def(ic, inst->ops[1])->u.imm.u64;
    int reflected = inst->u.crc.reflected != 0;
    const char *table;

    for (uint32_t i = 0; i < 256u; ++i) {
        uint32_t value = reflected ? i : (i << ((width - 1u) * 8u));

        for (uint32_t bit = 0; bit < 8u; ++bit) {
            if (reflected) {
                value = (value >> 1) ^ ((value & 1u) ? polynomial : 0u);
            } else {
                value = ((value << 1) ^ ((value & high_bit) ? polynomial : 0u)) & mask;
            }
        }

        for (uint32_t byte = 0; byte < width; ++byte) {
            bytes[i * width + byte] = (uint8_t)(value >> (byte * 8u));
        }
    }

    table = add_rodata_table(ic, reflected ? "crc_reflected" : "crc_feedback", bytes, 256u * width);
    emit_crc_index_input(ic, inst, reflected ? 0u : (words - 1u));
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());

    if (words == 2u) {
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    }

    mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());

    if (reflected) {
        if (words == 2u) {
            emit_load_word_a(ic, inst->ops[0], 1);
            mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_LONG_X, MW_A16, mop_sym(table, 2, 0, 1));
            emit_store_a_word(ic, inst->result, 1);

            emit_middle_word(ic, inst->ops[0]);
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_LONG_X, MW_A16, mop_sym(table, 0, 0, 1));
            emit_store_a_word(ic, inst->result, 0);
        } else {
            emit_load_word_a(ic, inst->ops[0], 0);
            mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_LONG_X, MW_A16, mop_sym(table, 0, 0, 1));
            emit_store_a_word(ic, inst->result, 0);
        }

        return;
    }

    if (words == 2u) {
        emit_middle_word(ic, inst->ops[0]);
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_LONG_X, MW_A16, mop_sym(table, 2, 0, 1));
        emit_store_a_word(ic, inst->result, 1);
    }

    emit_load_word_a(ic, inst->ops[0], 0);
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff00));
    mir_emit(ic->mf, ic->cur, M65_EOR, AM_LONG_X, MW_A16, mop_sym(table, 0, 0, 1));
    emit_store_a_word(ic, inst->result, 0);
}

// Shift a whole word in A, keeping only bits that reach the result
static void emit_shift16_const_a(IselCtx *ic, IrOp op, uint32_t count, uint32_t zero_mask)
{
    int shuffles = !ic->parser || !ic->parser->no_byte_shuffles;
    int swap;
    WordShift plan = {0};
    uint32_t i;

    if (count >= 16u) {
        if (op != IR_ASHR) {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            return;
        }

        count = 15;
    }

    if (shuffles && op == IR_ASHR && count == 7u) {
        MirBlock *done = mir_func_add_block(ic->mf, "ashr7_sign");

        // Shift one bit left and take the new high byte, retaining the sign in carry
        done->loop_depth = ic->cur->loop_depth;
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0xff00));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;
        return;
    }

    if (count == 15u) {
        if (op == IR_ASHR) {
            MirBlock *done = mir_func_add_block(ic->mf, "ashr_sign");

            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
            mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
            ic->cur = done;
        } else {
            MirOp extract = op == IR_SHL ? M65_LSR : M65_ASL;
            MirOp insert = op == IR_SHL ? M65_ROR : M65_ROL;

            mir_emit(ic->mf, ic->cur, extract, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, insert, AM_ACC, MW_A16, mop_none());
        }

        return;
    }

    swap = shuffles && op != IR_ASHR && plan_word_shift(op == IR_SHL, count, zero_mask, &plan);

    if (count >= 12u && !(count == 12u && swap && !plan.mask)) {
        uint32_t keep = 16u - count;
        uint16_t mask = op == IR_SHL ? (uint16_t)(0xffffu << count) : (uint16_t)(0xffffu >> count);
        MirOp extract = op == IR_SHL ? M65_LSR : M65_ASL;
        MirOp rotate = op == IR_SHL ? M65_ROR : M65_ROL;

        // Rotate the few surviving bits through carry and mask away the rest
        mir_emit(ic->mf, ic->cur, extract, AM_ACC, MW_A16, mop_none());

        for (i = 0; i < keep; ++i) {
            mir_emit(ic->mf, ic->cur, rotate, AM_ACC, MW_A16, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(mask));

        if (op != IR_ASHR) {
            return;
        }
    }

    if (op == IR_ASHR && count >= 3u) {
        uint16_t sign = (uint16_t)(0x8000u >> count);

        if (count < 12u) {
            if (shuffles && count >= 8u) {
                mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00ff));
                count -= 8u;
            }

            for (i = 0; i < count; ++i) {
                mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());
            }
        }

        // Flip the surviving sign bit, then subtract its value to extend the sign
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(sign));
        mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(sign));
        return;
    }

    if (swap) {
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());

        if (plan.mask) {
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm((int32_t)plan.mask));
        }

        op = plan.left ? IR_SHL : IR_LSHR;
        count = plan.steps;
    }

    for (i = 0; i < count; ++i) {
        if (op == IR_ASHR) {
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x8000));
            mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
        } else {
            mir_emit(ic->mf, ic->cur, op == IR_SHL ? M65_ASL : M65_LSR, AM_ACC, MW_A16, mop_none());
        }
    }
}

static MirOp high_byte_step(const IselCtx *ic, const IrInst *shift)
{
    const IrValue *value = &ic->ir->values[shift->ops[0]];
    const IrInst *sum = value->def_inst;
    const IrInst *count = get_const_def(ic, shift->ops[1]);
    uint16_t amount;

    if (shift->op != IR_LSHR || ir_type_bytes(shift->type) != 2u ||
        (ic->parser && ic->parser->no_byte_shuffles) ||
        value->use_count != 1u || !sum || (sum->op != IR_ADD && sum->op != IR_SUB) ||
        !count || const_word(count, 0) != 8u ||
        !get_const_word(ic, sum->ops[1], 0, &amount)) {
        return M65_NOP;
    }

    if (sum->op == IR_SUB) {
        amount = (uint16_t)(0u - amount);
    }

    if (amount == 0x100u) {
        return M65_INC;
    }

    return amount == 0xff00u ? M65_DEC : M65_NOP;
}

static IrValId low_byte_shift_source(const IselCtx *ic, const IrInst *shift)
{
    const IrValue *input = &ic->ir->values[shift->ops[0]];
    const IrInst *extension = input->def_inst;
    const IrInst *use = shift->next;
    IrValId truncated = shift->result;
    uint16_t count;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        shift->op != IR_SHL || ir_type_bytes(shift->type) != 2u ||
        !extension || extension->op != IR_SEXT || input->use_count != 1u ||
        ic->ir->values[extension->ops[0]].type != IR_I8 ||
        ic->byte_only[extension->ops[0]] || ic->folded[extension->ops[0]] ||
        ic->ir->values[shift->result].use_count != 1u ||
        !get_const_word(ic, shift->ops[1], 0, &count) || !count || count >= 8u) {
        return IR_VAL_NONE;
    }

    while (use && (use->op == IR_CONST || use->op == IR_NOP)) {
        use = use->next;
    }

    if (use && use->op == IR_BR && use->u.br.args.count == 1u &&
        use->u.br.args.items[0] == shift->result) {
        const IrBlock *join = ic->ir->blocks[use->u.br.target];

        if (join->param_count != 1u || ic->ir->values[join->params[0]].use_count != 1u) {
            return IR_VAL_NONE;
        }

        truncated = join->params[0];
        use = join->first;
    }

    if (use && use->op == IR_TRUNC && use->ops[0] == truncated &&
        ir_type_bytes(use->type) == 1u && use->type != IR_I1) {
        return extension->ops[0];
    }

    return IR_VAL_NONE;
}

// Find the value an edge passes to one parameter of its target block
static IrValId edge_argument(const IrInst *term, IrBlockId target, uint32_t index, int *ok)
{
    const IrValList *args = NULL;

    *ok = 0;

    if (term && term->op == IR_BR && term->u.br.target == target) {
        args = &term->u.br.args;
    } else if (term && term->op == IR_COND_BR) {
        // Both edges into the same block must agree, so require a single matching edge
        int true_hit = term->u.cond_br.true_target == target;
        int false_hit = term->u.cond_br.false_target == target;

        if (true_hit && false_hit) {
            return IR_VAL_NONE;
        }

        args = true_hit ? &term->u.cond_br.true_args : (false_hit ? &term->u.cond_br.false_args : NULL);
    }

    if (!args || index >= args->count) {
        return IR_VAL_NONE;
    }

    *ok = 1;
    return args->items[index];
}

// A u8 word value whose high byte is already zero, including block parameters fed only by such values
// A parameter met again on its own loop is assumed masked, since every value entering the cycle is checked
static int u8_word_is_masked_in(const IselCtx *ic, IrValId vid, IrValId *open, uint32_t depth)
{
    const IrValue *value = &ic->ir->values[vid];
    const IrInst *def = value->def_inst;

    if (value->type != IR_U8 || (ic->byte_only && ic->byte_only[vid])) {
        return 0;
    }

    if (value->is_param) {
        const IrBlock *block = ic->ir->blocks[value->def_block];

        for (uint32_t i = 0; i < depth; ++i) {
            if (open[i] == vid) {
                return 1;
            }
        }

        if (depth >= 6u || block->pred_count == 0u) {
            return 0;
        }

        open[depth] = vid;

        for (uint32_t i = 0; i < block->pred_count; ++i) {
            const IrBlock *pred = ic->ir->blocks[block->preds[i]];
            int ok;
            IrValId arg = edge_argument(pred->last, block->id, value->def_param_index, &ok);

            if (!ok || (ic->folded && ic->folded[arg]) ||
                !u8_word_is_masked_in(ic, arg, open, depth + 1u)) {
                return 0;
            }
        }

        return 1;
    }

    if (!def) {
        return 0;
    }

    if (def->op == IR_CONST) {
        uint16_t word;

        return get_const_word(ic, vid, 0, &word) && word <= 0xFFu;
    }

    return def->op == IR_LOAD || def->op == IR_SLOT_LOAD || def->op == IR_TRUNC ||
           def->op == IR_ADD || def->op == IR_SUB || def->op == IR_AND ||
           def->op == IR_OR || def->op == IR_XOR;
}

static int u8_word_is_masked(const IselCtx *ic, IrValId vid, uint32_t depth)
{
    IrValId open[6];

    (void)depth;
    return u8_word_is_masked_in(ic, vid, open, 0u);
}

static void emit_shift16(IselCtx *ic, const IrInst *inst)
{
    const IrInst *rc = get_const_def(ic, inst->ops[1]);

    if (rc) {
        const IrKnown *known = &ic->ir->values[inst->ops[0]].known;
        IrOp op = inst->op;

        if (op == IR_ASHR && known->valid && known->signed_valid && known->min >= 0) {
            op = IR_LSHR;
        }

        MirOp step = high_byte_step(ic, inst);

        if (step != M65_NOP && ic->folded[inst->ops[0]]) {
            const IrInst *sum = ic->ir->values[inst->ops[0]].def_inst;

            // Stepping the high byte wraps at 255 without changing the low byte
            emit_load_word_a(ic, sum->ops[0], 0);
            mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, step, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00ff));
            emit_store_a_word(ic, inst->result, 0);
            return;
        }

        IrValId low_source = ic->folded[inst->ops[0]] ? low_byte_shift_source(ic, inst) : IR_VAL_NONE;

        if (low_source != IR_VAL_NONE) {
            // The consumer discards every bit that sign extension would supply
            emit_load_word_a(ic, low_source, 0);
            emit_shift16_const_a(ic, op, const_word(rc, 0), 0);
            emit_store_a_word(ic, inst->result, 0);
            return;
        }

        emit_load_word_a(ic, inst->ops[0], 0);
        emit_shift16_const_a(ic, op, const_word(rc, 0), known->valid ? known->zero_mask : 0);
        emit_store_a_word(ic, inst->result, 0);
        return;
    }

    if ((!ic->parser || !ic->parser->no_strength_reduction) && emit_bounded_shift(ic, inst)) {
        return;
    }

    // Specialize shifts whose count can only take two known values < 16
    if (!ic->parser || !ic->parser->no_strength_reduction) {
        const IrKnown *ck = &ic->ir->values[inst->ops[1]].known;

        if (ck->valid) {
            uint16_t unknown = (uint16_t)~(ck->one_mask | ck->zero_mask);

            if (unknown != 0u && (unknown & (unknown - 1u)) == 0u && (ck->one_mask | unknown) < 16u) {
                uint16_t c0 = (uint16_t)(ck->one_mask & 15u);
                uint16_t c1 = (uint16_t)((ck->one_mask | unknown) & 15u);
                const IrKnown *vk = &ic->ir->values[inst->ops[0]].known;
                uint32_t zero_mask = vk->valid ? vk->zero_mask : 0u;
                IrOp op = inst->op;
                MirBlock *arm0 = mir_func_add_block(ic->mf, "sh16_c0");
                MirBlock *done = mir_func_add_block(ic->mf, "sh16_c_done");

                if (op == IR_ASHR && vk->valid && vk->signed_valid && vk->min >= 0) {
                    op = IR_LSHR;
                }

                emit_load_word_x(ic, inst->ops[1]);
                emit_load_word_a(ic, inst->ops[0], 0);
                mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm((int32_t)c0));
                mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(arm0->id));
                emit_shift16_const_a(ic, op, c1, zero_mask);
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

                ic->cur = arm0;
                emit_shift16_const_a(ic, op, c0, zero_mask);
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

                ic->cur = done;
                emit_store_a_word(ic, inst->result, 0);
                return;
            }
        }
    }

    // Use a jump ladder for broader bounded counts after trying the two-value case
    if ((!ic->parser || !ic->parser->no_strength_reduction) &&
        (inst->op == IR_SHL || inst->op == IR_LSHR) && ic->cur->loop_depth > 0u) {
        const IrKnown *ck = &ic->ir->values[inst->ops[1]].known;

        if (ck->valid && ck->umax >= 2u && ck->umax <= 8u && ck->umin <= ck->umax &&
            ir_type_bytes(ic->ir->values[inst->ops[1]].type) <= 2u) {
            uint32_t umin = (uint32_t)ck->umin;
            uint32_t umax = (uint32_t)ck->umax;
            uint32_t span = umax - umin + 1u;
            uint32_t max_step = umin <= 7u ? (umax > 7u ? 7u : umax) : 0u;
            MirBlock *targets[9];
            MirBlock *step_bbs[8];
            MirBlock *step8_bb = NULL;
            MirBlock *done_bb;
            uint32_t tid;

            if (umax == 8u) {
                step8_bb = mir_func_add_block(ic->mf, "sh16_ld_8");
                step8_bb->loop_depth = ic->cur->loop_depth;
            }

            for (uint32_t s = max_step; s >= 1u; --s) {
                step_bbs[s] = mir_func_add_block(ic->mf, "sh16_ld_s");
                step_bbs[s]->loop_depth = ic->cur->loop_depth;
            }

            // Place done_bb last so the 1-shift step falls straight through into it
            done_bb = mir_func_add_block(ic->mf, "sh16_ld_done");
            done_bb->loop_depth = ic->cur->loop_depth;

            for (uint32_t c = umin; c <= umax; ++c) {
                if (c == 0u) {
                    targets[c - umin] = done_bb;
                } else if (c == 8u) {
                    targets[c - umin] = step8_bb;
                } else {
                    targets[c - umin] = step_bbs[c];
                }
            }

            tid = mir_func_add_jump_table(ic->mf, targets, span);

            {
                uint32_t saved_val_vr = 0;

                // Evaluate a folded shift operand before setting X for the jump table
                if (ic->folded[inst->ops[0]]) {
                    saved_val_vr = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
                    emit_load_word_a(ic, inst->ops[0], 0);
                    emit_store_a_vreg(ic, saved_val_vr);
                }

                emit_load_word_a(ic, inst->ops[1], 0);

                if (ir_type_bytes(ic->ir->values[inst->ops[1]].type) == 1u) {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                }

                if (umin != 0u) {
                    mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
                    mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm((int32_t)umin));
                }

                mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());

                if (saved_val_vr) {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(saved_val_vr));
                } else {
                    emit_load_word_a(ic, inst->ops[0], 0);
                }

                mir_emit(ic->mf, ic->cur, M65_JMP, AM_IND_ABS_X, MW_ANY, mop_imm((int32_t)tid));
            }

            if (step8_bb) {
                ic->cur = step8_bb;
                mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16,
                         mop_imm(inst->op == IR_SHL ? 0xFF00 : 0x00FF));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
            }

            for (uint32_t s = max_step; s >= 1u; --s) {
                ic->cur = step_bbs[s];
                mir_emit(ic->mf, ic->cur, inst->op == IR_SHL ? M65_ASL : M65_LSR,
                         AM_ACC, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY,
                         mop_label(s > 1u ? step_bbs[s - 1u]->id : done_bb->id));
            }

            ic->cur = done_bb;
            emit_store_a_word(ic, inst->result, 0);
            return;
        }
    }

    {
        MirBlock *loop_bb = mir_func_add_block(ic->mf, "sh16_lp");
        MirBlock *done_bb = mir_func_add_block(ic->mf, "sh16_done");

        int count_nonzero = 0;

        if (unwrap_bitcast(ic, inst->ops[0]) == unwrap_bitcast(ic, inst->ops[1])) {
            // Keep A as the value and only mask X on the uncommon out-of-range path
            emit_load_word_a(ic, inst->ops[0], 0);
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done_bb->id));
            mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(16));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(loop_bb->id));
            mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(15));
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
        } else {
            IrValId count = inst->ops[1];
            const IrInst *add = ic->ir->values[count].def_inst;
            uint16_t fixed = 0;

            if ((!ic->parser || !ic->parser->no_strength_reduction) && add && add->op == IR_ADD &&
                get_const_word(ic, add->ops[1], 0, &fixed) && fixed < 16u &&
                ic->ir->values[add->ops[0]].known.valid && ic->ir->values[add->ops[0]].known.umax < 16u - fixed) {
                count = add->ops[0];
            } else {
                fixed = 0;
            }

            if (ir_type_bytes(ic->ir->values[count].type) == 2u &&
                ic->ir->values[count].known.valid && ic->ir->values[count].known.umax < 16u) {
                emit_load_word_x(ic, count);
            } else {
                emit_load_word_a(ic, count, 0);
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(15));
                mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            }

            emit_load_word_a(ic, inst->ops[0], 0);

            if (fixed != 0u) {
                const IrKnown *known = &ic->ir->values[inst->ops[0]].known;

                emit_shift16_const_a(ic, inst->op, fixed, known->valid ? known->zero_mask : 0);
            }
            if (ic->ir->values[count].known.valid && ic->ir->values[count].known.umin > 0u) {
                count_nonzero = 1;
            }
        }

        if (!count_nonzero) {
            mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done_bb->id));
        }

        if ((inst->op == IR_SHL || inst->op == IR_LSHR) &&
            (!ic->parser || !ic->parser->no_strength_reduction) &&
            (!ic->ir->values[inst->ops[1]].known.valid ||
             ic->ir->values[inst->ops[1]].known.umax >= 8u)) {
            mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(8));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(loop_bb->id));
            mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16,
                     mop_imm(inst->op == IR_SHL ? 0xFF00 : 0x00FF));
            mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(8));
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done_bb->id));
        }

        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(loop_bb->id));

        ic->cur = loop_bb;

        if (inst->op == IR_SHL) {
            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        } else if (inst->op == IR_LSHR) {
            mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());
        } else {
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x8000));
            mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(loop_bb->id));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

        ic->cur = done_bb;
        emit_store_a_word(ic, inst->result, 0);
    }
}

static int emit_fixed_middle_word(IselCtx *ic, IrValId source);

static void emit_middle_word(IselCtx *ic, IrValId source)
{
    uint32_t slot;

    if (get_direct_stack_param(ic, source, &slot)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_stack(slot, 1));
        return;
    }

    if (emit_fixed_middle_word(ic, source)) {
        return;
    }

    // Lay both words out in scratch and read the middle two bytes as one word
    emit_load_word_a(ic, source, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));
    emit_load_word_a(ic, source, 1);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x05));
}

static int emit_right_byte_shift(IselCtx *ic, const IrInst *inst, uint16_t count)
{
    IrValId source = inst->ops[0];
    uint32_t low;
    uint32_t high;
    uint16_t step;

    if (inst->op == IR_SHL || count < 7u || count > 15u ||
        (ic->parser && ic->parser->no_byte_shuffles)) {
        return 0;
    }

    low = vreg_w(ic, inst->result, 0);
    high = vreg_w(ic, inst->result, 1);

    // For fifteen bits, shift the two words left once across the word boundary
    if (count == 15u) {
        emit_load_word_a(ic, source, 0);
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        emit_load_word_a(ic, source, 1);
        mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());
        emit_store_a_vreg(ic, low);
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());

        if (inst->op == IR_ASHR) {
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(1));
            mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
        }

        emit_store_a_vreg(ic, high);
        return 1;
    }

    // Seven bits is one bit left of a whole byte: shift left once into scratch,
    // then both result words sit one byte up in the shifted copy
    if (count == 7u) {
        emit_load_word_a(ic, source, 0);
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
        emit_load_word_a(ic, source, 1);
        mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));

        // Turn ROL's source top bit into the result's high byte, then load its low byte in M8
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());

        if (inst->op == IR_ASHR) {
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(1));
            mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A8, mop_dp(0x05));

        emit_store_a_vreg(ic, high);
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x03));
        emit_store_a_vreg(ic, low);
        return 1;
    }

    if (count != 8u) {
        emit_middle_word(ic, source);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    }

    emit_load_word_a(ic, source, 1);
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));

    for (step = 8u; step < count; ++step) {
        mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_ROR, AM_DP, MW_A16, mop_dp(0x02));
    }

    if (inst->op == IR_ASHR) {
        uint16_t sign = (uint16_t)(0x8000u >> count);

        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(sign));
        mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(sign));
    }

    emit_store_a_vreg(ic, high);

    if (count == 8u) {
        emit_middle_word(ic, source);
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));
    }

    emit_store_a_vreg(ic, low);
    return 1;
}

static void emit_left_byte_shift(IselCtx *ic, const IrInst *inst, uint16_t count)
{
    IrValId source = inst->ops[0];
    const IrInst *extend = ic->ir->values[source].def_inst;
    int from_word = extend && (extend->op == IR_ZEXT || extend->op == IR_SEXT) &&
                    ir_type_bytes(ic->ir->values[extend->ops[0]].type) == 2u;
    IrValId low_word = from_word ? extend->ops[0] : source;
    IrOp right = from_word && extend->op == IR_SEXT ? IR_ASHR : IR_LSHR;
    uint16_t bit;

    if (count <= 12u) {
        // A whole-byte shift leaves the middle two source bytes in the high word
        if (from_word) {
            emit_load_word_a(ic, low_word, 0);
            emit_shift16_const_a(ic, right, 8u, 0);
        } else {
            emit_middle_word(ic, source);
        }

        if (count == 8u) {
            emit_store_a_word(ic, inst->result, 1);
        } else {
            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
        }

        emit_load_word_a(ic, low_word, 0);
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());

        for (bit = 8u; bit < count; ++bit) {
            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ROL, AM_DP, MW_A16, mop_dp(0x02));
        }

        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm((int32_t)((0xFFFFu << count) & 0xFFFFu)));
        emit_store_a_word(ic, inst->result, 0);

        if (count != 8u) {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));
            emit_store_a_word(ic, inst->result, 1);
        }

        return;
    }

    if (from_word) {
        emit_load_word_a(ic, low_word, 0);
        emit_shift16_const_a(ic, right, 16u - count, 0);
        emit_store_a_word(ic, inst->result, 1);
        emit_load_word_a(ic, low_word, 0);
        emit_shift16_const_a(ic, IR_SHL, count, 0);
    } else {
        // Shift back from the next word boundary, feeding the remaining high bits through carry
        emit_load_word_a(ic, source, 1);
        mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());

        if (count != 15u) {
            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
            mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x04));
        }

        emit_load_word_a(ic, source, 0);
        mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());

        if (count == 15u) {
            emit_store_a_word(ic, inst->result, 1);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
        } else {
            mir_emit(ic->mf, ic->cur, M65_ROR, AM_DP, MW_A16, mop_dp(0x04));

            for (bit = count + 1u; bit < 16u; ++bit) {
                mir_emit(ic->mf, ic->cur, M65_LSR, AM_DP, MW_A16, mop_dp(0x02));
                mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_ROR, AM_DP, MW_A16, mop_dp(0x04));
            }

            emit_store_a_word(ic, inst->result, 1);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x04));
        }
    }

    emit_store_a_word(ic, inst->result, 0);
}

static void emit_shift32_const(IselCtx *ic, const IrInst *inst, uint16_t k)
{
    uint32_t d_lo = vreg_w(ic, inst->result, 0);
    uint32_t d_hi = vreg_w(ic, inst->result, 1);

    k &= 31u;

    // A logical right shift of a zero-extended word never needs a second input word
    if (inst->op == IR_LSHR && k && k < 16u) {
        const IrKnown *known = &ic->ir->values[inst->ops[0]].known;

        if (known->valid && (known->zero_mask & 0xffff0000u) == 0xffff0000u) {
            emit_load_word_a(ic, inst->ops[0], 0);
            emit_shift16_const_a(ic, IR_LSHR, k, 0);
            emit_store_a_vreg(ic, d_lo);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            emit_store_a_vreg(ic, d_hi);
            return;
        }
    }

    if (emit_right_byte_shift(ic, inst, k)) {
        return;
    }

    if (k == 0u) {
        emit_load_word_a(ic, inst->ops[0], 0);
        emit_store_a_vreg(ic, d_lo);
        emit_load_word_a(ic, inst->ops[0], 1);
        emit_store_a_vreg(ic, d_hi);
        return;
    }

    if (k == 1u && inst->op == IR_SHL && ic->folded[inst->ops[0]] &&
        emit_indexed_long_shift(ic, inst)) {
        return;
    }

    // Up to seven single-bit steps stay unrolled because a counted loop costs far more per bit
    if (k <= 7u) {
        int left = inst->op == IR_SHL;
        uint32_t memory_word = left ? 1u : 0u;
        uint32_t accumulator_word = 1u - memory_word;
        // Longer arithmetic shifts are cheaper as logical shifts with one sign fix at the end
        int sign_fix = inst->op == IR_ASHR && k >= 3u;
        MirOp shift = left ? M65_ASL : (inst->op == IR_ASHR && !sign_fix ? M65_ROR : M65_LSR);
        uint16_t step;

        // Carry passes directly from A into the other word in scratch
        if (k > 1u) {
            emit_load_word_a(ic, inst->ops[0], memory_word);
            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
        }

        emit_load_word_a(ic, inst->ops[0], accumulator_word);

        for (step = 0; step < k; ++step) {
            if (inst->op == IR_ASHR && !sign_fix) {
                mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x8000));
            }

            mir_emit(ic->mf, ic->cur, shift, AM_ACC, MW_A16, mop_none());

            if (k > 1u) {
                mir_emit(ic->mf, ic->cur, left ? M65_ROL : M65_ROR, AM_DP, MW_A16, mop_dp(0x02));
            }
        }

        // Copy the shifted-down sign bit into the vacated top bits
        if (sign_fix) {
            MirBlock *done = mir_func_add_block(ic->mf, "ashr32_sign");

            mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm((int32_t)(0x8000u >> k)));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
            mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16,
                     mop_imm((int32_t)((0xFFFFu << (16u - k)) & 0xFFFFu)));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
            ic->cur = done;
        }

        emit_store_a_word(ic, inst->result, accumulator_word);

        if (k == 1u) {
            emit_load_word_a(ic, inst->ops[0], memory_word);
            mir_emit(ic->mf, ic->cur, left ? M65_ROL : M65_ROR, AM_ACC, MW_A16, mop_none());
        } else {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));
        }

        emit_store_a_word(ic, inst->result, memory_word);
        return;
    }

    if (inst->op == IR_SHL) {
        if (k >= 16u) {
            uint16_t rem = (uint16_t)(k - 16u);

            emit_load_word_a(ic, inst->ops[0], 0);

            emit_shift16_const_a(ic, IR_SHL, rem, 0);
            emit_store_a_vreg(ic, d_hi);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            emit_store_a_vreg(ic, d_lo);
            return;
        }

        if (k >= 8u && (!ic->parser || !ic->parser->no_byte_shuffles)) {
            emit_left_byte_shift(ic, inst, k);
            return;
        }

        {
            MirBlock *lp = mir_func_add_block(ic->mf, "shl32_lp");

            emit_load_word_a(ic, inst->ops[0], 0);
            emit_store_a_vreg(ic, d_lo);
            emit_load_word_a(ic, inst->ops[0], 1);
            emit_store_a_vreg(ic, d_hi);
            mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm((int32_t)k));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(lp->id));
            ic->cur = lp;
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_lo));
            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
            emit_store_a_vreg(ic, d_lo);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_hi));
            mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());
            emit_store_a_vreg(ic, d_hi);
            mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(lp->id));
            return;
        }
    }

    if (inst->op == IR_LSHR) {
        if (k >= 16u) {
            uint16_t rem = (uint16_t)(k - 16u);

            emit_load_word_a(ic, inst->ops[0], 1);

            emit_shift16_const_a(ic, IR_LSHR, rem, 0);
            emit_store_a_vreg(ic, d_lo);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            emit_store_a_vreg(ic, d_hi);
            return;
        }

        {
            MirBlock *lp = mir_func_add_block(ic->mf, "lshr32_lp");

            emit_load_word_a(ic, inst->ops[0], 0);
            emit_store_a_vreg(ic, d_lo);
            emit_load_word_a(ic, inst->ops[0], 1);
            emit_store_a_vreg(ic, d_hi);
            mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm((int32_t)k));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(lp->id));
            ic->cur = lp;
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_hi));
            mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());
            emit_store_a_vreg(ic, d_hi);
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_lo));
            mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
            emit_store_a_vreg(ic, d_lo);
            mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(lp->id));
            return;
        }
    }

    // IR_ASHR 32-bit by constant k (1..31)
    if (k >= 16u) {
        uint16_t rem = (uint16_t)(k - 16u);

        emit_load_word_a(ic, inst->ops[0], 1);
        emit_shift16_const_a(ic, IR_ASHR, rem, 0);
        emit_store_a_vreg(ic, d_lo);

        if (rem == 15u) {
            emit_store_a_vreg(ic, d_hi);
        } else {
            emit_sign_fill_from_a(ic, inst->result, 1u, 2u);
        }

        return;
    }

    {
        MirBlock *lp = mir_func_add_block(ic->mf, "ashr32_lp");

        emit_load_word_a(ic, inst->ops[0], 0);
        emit_store_a_vreg(ic, d_lo);
        emit_load_word_a(ic, inst->ops[0], 1);
        emit_store_a_vreg(ic, d_hi);
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm((int32_t)k));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(lp->id));
        ic->cur = lp;
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_hi));
        mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x8000));
        mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
        emit_store_a_vreg(ic, d_hi);
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_lo));
        mir_emit(ic->mf, ic->cur, M65_ROR, AM_ACC, MW_A16, mop_none());
        emit_store_a_vreg(ic, d_lo);
        mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(lp->id));
    }
}

static void emit_binary_helper16(IselCtx *ic, const IrInst *inst, const char *helper)
{
    const MirInst *last = ic->cur->last;
    uint32_t first = 0;
    uint32_t second = 1;

    // Pass a freshly computed right operand from A before loading the left operand
    if (last && last->op == M65_STA && last->width_req == MW_A16 &&
        last->src.kind == MOP_VREG && last->src.vreg == vreg_w(ic, inst->ops[1], 0)) {
        first = 1;
        second = 0;
    }

    emit_load_word_a(ic, inst->ops[first], 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(first ? 0x06 : 0x02));
    emit_load_word_a(ic, inst->ops[second], 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(second ? 0x06 : 0x02));
    emit_helper_call(ic, helper);
    emit_store_a_word(ic, inst->result, 0);
}

static void emit_binary_helper32(IselCtx *ic, const IrInst *inst, const char *helper)
{
    int shift = inst->op == IR_SHL || inst->op == IR_LSHR || inst->op == IR_ASHR;

    if (shift) {
        emit_load_word_a(ic, inst->ops[1], 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
        emit_load_dp_wide(ic, inst->ops[0], 0x02);
    } else if (inst->op == IR_MUL && !ic->mf->is_interrupt &&
               is_32bit(ic->ir->values[inst->ops[1]].type)) {
        const IrInst *first = emit_word_product_input(ic, inst->ops[0], 0x02, NULL);

        emit_word_product_input(ic, inst->ops[1], 0x06, first);
    } else {
        emit_load_dp_wide(ic, inst->ops[0], 0x02);

        if (is_32bit(ic->ir->values[inst->ops[1]].type)) {
            emit_load_dp_wide(ic, inst->ops[1], 0x06);
        } else {
            emit_load_word_a(ic, inst->ops[1], 0);
            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
            mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x08));
        }
    }

    emit_helper_call(ic, helper);
    ic->cur->last->uses |= (shift ? 7u : 15u) << MR_DP_SHIFT;
    emit_store_a_word(ic, inst->result, 0);
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    emit_store_a_word(ic, inst->result, 1);
}

static void emit_inline_word_divmod(IselCtx *ic, const IrInst *div, const IrInst *rem);

static int emit_divmod_pair(IselCtx *ic, const IrInst *div, const IrInst *rem)
{
    int wide = is_32bit(div->type);
    int signed_div = div->op == IR_SDIV;
    int hot = ic->ir->blocks[div->block_id]->loop_depth &&
              (!ic->parser || !ic->parser->no_body_optimizations);
    int dividend_in_a = 0;
    const char *helper;
    MirInst *comment;

    if (!rem || rem->op != IR_DIVMOD_REM || rem->ops[0] != div->result || is_64bit(div->type)) {
        return 0;
    }

    if (wide) {
        helper = signed_div ? "__sdivmod32" : "__udiv32";
    } else if (signed_div) {
        helper = "__sdivmod16";
    } else if (!ic->mf->is_interrupt && known_is_u8(ic, div->ops[1])) {
        if (hot) {
            emit_inline_word_divmod(ic, div, rem);
            return 1;
        }

        helper = "__udiv8";
    } else {
        dividend_in_a = hot && !ic->mf->is_interrupt;
        helper = dividend_in_a ? "__udiv16_a" : "__udiv16";
    }

    comment = mir_emit(ic->mf, ic->cur, MP_COMMENT, AM_IMP, MW_ANY, mop_none());
    comment->text = "divmod reuse";
    if (!dividend_in_a) {
        emit_load_dp_wide(ic, div->ops[0], 0x02);
    }

    emit_load_dp_wide(ic, div->ops[1], 0x06);

    if (dividend_in_a) {
        emit_load_word_a(ic, div->ops[0], 0);
    }

    emit_helper_call(ic, helper);

    // Keep the helper's live X and remainder slots visible to register allocation through their last reads
    emit_store_a_word(ic, div->result, 0);

    if (wide) {
        mir_emit_copy(ic->mf, ic->cur, mop_vreg(vreg_w(ic, div->result, 1)), mop_phys(REG_X), MW_A16);
    }

    emit_store_dp_wide(ic, rem->result, 0x0A);
    return 1;
}

static void emit_binary_helper64(IselCtx *ic, const IrInst *inst, const char *helper)
{
    emit_load_dp_wide(ic, inst->ops[0], 0x02);

    if (is_64bit(ic->ir->values[inst->ops[1]].type)) {
        emit_load_dp_wide(ic, inst->ops[1], 0x0A);
    } else {
        emit_load_word_a(ic, inst->ops[1], 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x0A));
        mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x0C));
        mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x0E));
        mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x10));
    }

    emit_helper_call(ic, helper);
    emit_store_dp_wide(ic, inst->result, 0x02);
}

static int value_fits_u16_in_64(const IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];

    if (v->known.valid && v->known.umax <= 0xFFFFu &&
        (v->known.zero_mask == 0u || (v->known.zero_mask & 0xFFFF0000u) == 0xFFFF0000u)) {
        // Known range only covers 32 bits; confirm upper 32 bits are zero via def
    }

    if (!v->is_param && v->def_inst) {
        if (v->def_inst->op == IR_CONST) {
            return (v->def_inst->u.imm.u64 & ~0xFFFFULL) == 0ULL;
        }

        if (v->def_inst->op == IR_ZEXT && v->def_inst->op_count == 1u) {
            IrType st = ic->ir->values[v->def_inst->ops[0]].type;

            return ir_type_bytes(st) <= 2u;
        }
    }

    return 0;
}

static int value_fits_u32_in_64(const IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];

    if (!v->is_param && v->def_inst) {
        if (v->def_inst->op == IR_CONST) {
            return (v->def_inst->u.imm.u64 & ~0xFFFFFFFFULL) == 0ULL;
        }

        if (v->def_inst->op == IR_ZEXT && v->def_inst->op_count == 1u) {
            IrType st = ic->ir->values[v->def_inst->ops[0]].type;

            return ir_type_bytes(st) <= 4u;
        }
    }

    return 0;
}

static IrValId signed_word_factor(const IselCtx *ic, IrValId value)
{
    const IrInst *def = ic->ir->values[unwrap_bitcast(ic, value)].def_inst;

    if (def && def->op == IR_SEXT && ir_type_bytes(ic->ir->values[def->ops[0]].type) == 2u) {
        return def->ops[0];
    }

    return IR_VAL_NONE;
}

static void emit_mul64_u16_u16(IselCtx *ic, const IrInst *inst)
{
    emit_load_word_a(ic, inst->ops[0], 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    emit_load_word_a(ic, inst->ops[1], 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x04));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x08));
    emit_helper_call(ic, "__mul16wide");
    emit_store_a_word(ic, inst->result, 0);
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    emit_store_a_word(ic, inst->result, 1);
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    emit_store_a_word(ic, inst->result, 2);
    emit_store_a_word(ic, inst->result, 3);
}

// Compute u16 * u32 -> u64 using two __mul16wide calls instead of __mul64
static void emit_mul64_u16_u32(IselCtx *ic, const IrInst *inst, IrValId w16, IrValId w32)
{
    uint32_t carry_vr = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);

    emit_load_word_a(ic, w16, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    emit_load_word_a(ic, w32, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x04));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x08));
    emit_helper_call(ic, "__mul16wide");
    emit_store_a_word(ic, inst->result, 0);
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit_copy(ic->mf, ic->cur, mop_vreg(carry_vr), mop_phys(REG_A), MW_A16);

    emit_load_word_a(ic, w16, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    emit_load_word_a(ic, w32, 1);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    emit_helper_call(ic, "__mul16wide");
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_DP, MW_A16, mop_vreg(carry_vr));
    emit_store_a_word(ic, inst->result, 1);
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(0));
    emit_store_a_word(ic, inst->result, 2);
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    emit_store_a_word(ic, inst->result, 3);
}

// Check whether a 64-bit value comes from sign-extending a <=32-bit signed integer (or fits in i32)
static int value_fits_i32_in_64(const IselCtx *ic, IrValId v, IrValId *out_src32)
{
    const IrValue *val = &ic->ir->values[v];

    if (out_src32) {
        *out_src32 = IR_VAL_NONE;
    }

    if (val->is_param || !val->def_inst) {
        return 0;
    }

    if (val->def_inst->op == IR_CONST) {
        int64_t s = (int64_t)val->def_inst->u.imm.u64;

        return s >= INT32_MIN && s <= INT32_MAX;
    }

    if (val->def_inst->op == IR_SEXT && val->def_inst->op_count == 1u) {
        IrValId inner = val->def_inst->ops[0];
        IrType it = ic->ir->values[inner].type;

        if (it == IR_I32) {
            if (out_src32) {
                *out_src32 = inner;
            }

            return 1;
        }
    }

    return 0;
}

static void emit_load_dp_i32_from_64(IselCtx *ic, IrValId v64, IrValId src32, uint8_t dp_off)
{
    if (src32 != IR_VAL_NONE) {
        emit_load_word_a(ic, src32, 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(dp_off));
        emit_load_word_a(ic, src32, 1);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp((uint8_t)(dp_off + 2u)));
    } else {
        emit_load_word_a(ic, v64, 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(dp_off));
        emit_load_word_a(ic, v64, 1);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp((uint8_t)(dp_off + 2u)));
    }
}

// Inline word-aligned 64-bit constant shifts (0, 16, 32, 48, >=64)
static int emit_shift64_word_aligned(IselCtx *ic, const IrInst *inst, int is_left, int is_arith,
                                     uint16_t k)
{
    uint32_t shift_words;
    uint32_t w;

    if (k >= 64u) {
        if (!is_left && is_arith) {
            emit_load_word_a(ic, inst->ops[0], 3);
            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xFFFF));
        } else {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
        }

        for (w = 0; w < 4u; ++w) {
            emit_store_a_word(ic, inst->result, w);
        }

        return 1;
    }

    if ((k & 15u) != 0u) {
        return 0;
    }

    shift_words = k >> 4;

    if (is_left) {
        for (w = 0; w < 4u; ++w) {
            uint32_t dst_w = 3u - w;

            if (dst_w >= shift_words) {
                emit_load_word_a(ic, inst->ops[0], dst_w - shift_words);
            } else {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            }

            emit_store_a_word(ic, inst->result, dst_w);
        }
    } else {
        for (w = 0; w + shift_words < 4u; ++w) {
            emit_load_word_a(ic, inst->ops[0], w + shift_words);
            emit_store_a_word(ic, inst->result, w);
        }

        if (shift_words > 0u) {
            if (is_arith) {
                emit_load_word_a(ic, inst->ops[0], 3);
                mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
                mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm(0));
                mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xFFFF));
            } else {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            }

            for (; w < 4u; ++w) {
                emit_store_a_word(ic, inst->result, w);
            }
        }
    }

    return 1;
}

static int emit_fixed_aggregate_push(IselCtx *ic, const IrInst *call_inst, IrValId ptr, uint32_t size);

// Push an aggregate argument of size bytes onto the stack from ptr_val (near or far)
static void emit_push_aggregate_arg(IselCtx *ic, const IrInst *call_inst, IrValId ptr_val, uint32_t size)
{
    uint32_t aligned = (size + 1u) & ~1u;
    int is_far = (ic->ir->values[ptr_val].type == IR_PTR24);

    if (emit_fixed_aggregate_push(ic, call_inst, ptr_val, size)) {
        return;
    }

    if (ic->cb && ic->cb->need_arithmetic) {
        ic->cb->need_arithmetic(ic->cb_ctx);
    }

    emit_load_word_a(ic, ptr_val, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));

    if (is_far) {
        emit_load_word_a(ic, ptr_val, 1);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));
    }

    // Push aligned bytes from high word down to low word using Y
    {
        MirBlock *loop_bb = mir_func_add_block(ic->mf, "agg_push");

        // Keep Y in scratch so only argument bytes reach the stack
        mir_emit(ic->mf, ic->cur, M65_STY, AM_DP, MW_ANY, mop_dp(0x06));
        mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm((int32_t)(aligned - 2u)));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(loop_bb->id));

        ic->cur = loop_bb;
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(0x02));
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        // Compensate static stack_delta tracker: loop pushes `aligned` bytes total
        ic->cur->last->stack_delta = 0;
        mir_emit(ic->mf, ic->cur, M65_DEY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_DEY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CPY, AM_IMM, MW_ANY, mop_imm(0xFFFE));
        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(loop_bb->id));
        {
            MirBlock *after_bb = mir_func_add_block(ic->mf, "agg_pushed");

            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(after_bb->id));
            ic->cur = after_bb;
            mir_emit(ic->mf, ic->cur, M65_LDY, AM_DP, MW_ANY, mop_dp(0x06));
            // Record exact net stack push for mir_frame stack depth tracking
            ic->cur->last->stack_delta = (int16_t)(-(int32_t)aligned);
        }
    }
}

static void emit_mvn_copy(IselCtx *ic, IrValId dst, IrValId src, uint32_t size, IrValId count,
                               const char *src_bank, const char *dst_bank)
{
    uint32_t dst_vr = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
    MirInst *mvn;
    int need_phb = (ic->mf->is_interrupt || strcmp(dst_bank, "#$7E") != 0);

    // Materialize dst first into a vreg, then src into X, then dst into Y right before MVN
    emit_load_word_a(ic, dst, 0);
    emit_store_a_vreg(ic, dst_vr);
    emit_load_word_x(ic, src);
    mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_Y), mop_vreg(dst_vr), MW_A16);
    if (count != IR_VAL_NONE) {
        emit_load_word_a(ic, count, 0);
        mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm((int32_t)(size - 1u)));
    }


    if (need_phb) {
        mir_emit(ic->mf, ic->cur, M65_PHB, AM_IMP, MW_ANY, mop_none());
    }

    mvn = mir_emit(ic->mf, ic->cur, MP_MVN, AM_IMP, MW_A16, mop_none());
    mvn->text = ir_pool_strdup(&ic->mf->pool, src_bank);
    mvn->text2 = ir_pool_strdup(&ic->mf->pool, dst_bank);

    if (need_phb) {
        mir_emit(ic->mf, ic->cur, M65_PLB, AM_IMP, MW_ANY, mop_none());
    }
}

static int match_near_memcpy(const IselCtx *ic, const IrInst *inst,
                                    IrValId *out_dst, IrValId *out_src, uint32_t *out_count)
{
    uint16_t cnt = 0;
    IrValId dst;
    IrValId src;
    const IrValue *sv;

    if (!inst || inst->op != IR_CALL || inst->u.call.callee_val != IR_VAL_NONE ||
        !inst->u.call.callee_name || strcmp(inst->u.call.callee_name, "memcpy") != 0 ||
        inst->u.call.args.count != 3u) {
        return 0;
    }

    if (ic->parser && ic->parser->no_copy_selection) {
        return 0;
    }

    if (get_const_word(ic, inst->u.call.args.items[2], 0, &cnt) && cnt == 0u) {
        return 0;
    }

    dst = unwrap_bitcast(ic, inst->u.call.args.items[0]);
    src = unwrap_bitcast(ic, inst->u.call.args.items[1]);

    if (ic->ir->values[dst].type != IR_PTR16) {
        return 0;
    }

    sv = &ic->ir->values[src];

    if (sv->type == IR_PTR16) {
        *out_dst = dst;
        *out_src = src;
        *out_count = cnt;
        return 1;
    }

    if (sv->type == IR_PTR24 && !sv->is_param && sv->def_inst) {
        if (sv->def_inst->op == IR_NEAR_TO_FAR &&
            ic->ir->values[sv->def_inst->ops[0]].type == IR_PTR16) {
            *out_dst = dst;
            *out_src = sv->def_inst->ops[0];
            *out_count = cnt;
            return 1;
        }

        if (sv->def_inst->op == IR_SYM_ADDR &&
            (sv->def_inst->addr_space == AS_NEAR || sv->def_inst->addr_space == AS_LORAM)) {
            *out_dst = dst;
            *out_src = src;
            *out_count = cnt;
            return 1;
        }
    }

    return 0;
}

static void emit_counted_rom_copy(IselCtx *ic, const IrInst *inst)
{
    const Symbol *array = inst->u.copy.src_bank_symbol;
    IrValId dst = inst->ops[0];
    IrValId src = inst->ops[1];
    IrValId count = inst->ops[2];
    unsigned span = ast_type_width(ic->parser, array->type);
    MirBlock *scalar = mir_func_add_block(ic->mf, "rom_copy_scalar");
    MirBlock *loop = mir_func_add_block(ic->mf, "rom_copy_byte");
    MirBlock *done = mir_func_add_block(ic->mf, "rom_copy_done");
    char name[140];
    char bank[164];

    snprintf(name, sizeof name, "%s", array->asm_name);
    snprintf(bank, sizeof bank, "#.bankbyte(%s)", name);
    emit_load_word_a(ic, count, 0);
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));

    // MVN wraps X within its source bank. Use a long read when the linked array spans banks
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm_sym(name, 0, SYM_MOD_LOWORD));
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)(65537u - span)));
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(scalar->id));
    emit_mvn_copy(ic, dst, src, 0, count, bank, "#$7E");
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = scalar;
    emit_load_dp_wide(ic, src, 0x02);
    emit_load_word_x(ic, dst);
    mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(loop->id));
    ic->cur = loop;
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IND_LONG_Y, MW_A8, mop_dp(0x02));
    mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
    mir_emit(ic->mf, ic->cur, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_CPY, AM_DP, MW_ANY, mop_vreg(vreg_w(ic, count, 0)));
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(loop->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static void emit_counted_near_copy(IselCtx *ic, const IrInst *inst)
{
    IrValId count = inst->ops[2];
    MirBlock *copy = mir_func_add_block(ic->mf, "near_copy_move");
    MirBlock *done = mir_func_add_block(ic->mf, "near_copy_done");

    emit_load_word_a(ic, count, 0);
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(copy->id));
    ic->cur = copy;

    // Each byte is read before its write, so forward overlap behaves like the original loop
    emit_mvn_copy(ic, inst->ops[0], inst->ops[1], 0, count, "#$7E", "#$7E");
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static int emit_inline_small_memcpy(IselCtx *ic, IrValId dst, IrValId src, uint32_t size);

static void emit_memcpy_inst(IselCtx *ic, const IrInst *inst)
{
    IrValId dst = inst->ops[0];
    IrValId src = inst->ops[1];
    uint32_t size = inst->u.copy.size_bytes;
    int dst_far = (ic->ir->values[dst].type == IR_PTR24);
    int src_far = (ic->ir->values[src].type == IR_PTR24);
    MirBlock *loop_bb;
    MirBlock *done_bb;

    if (inst->op_count == 3u) {
        if (inst->u.copy.src_as == AS_ROM) {
            emit_counted_rom_copy(ic, inst);
        } else {
            emit_counted_near_copy(ic, inst);
        }

        return;
    }

    if (size == 0) {
        return;
    }

    // Direct inline word/byte copies for small non-volatile near-to-near slot/symbol aggregates (<= 12 bytes)
    if (!inst->u.copy.is_volatile && !dst_far && !src_far && size <= 12u &&
        (!ic->parser || !ic->parser->no_copy_selection) &&
        emit_inline_small_memcpy(ic, dst, src, size)) {
        return;
    }

    // Inline MVN for non-volatile near-to-near aggregate copies (>= 6 bytes)
    if (!inst->u.copy.is_volatile && !dst_far && !src_far &&
        size >= 6u && size <= 65536u &&
        (!ic->parser || !ic->parser->no_copy_selection)) {
        emit_mvn_copy(ic, dst, src, size, IR_VAL_NONE, "#$7E", "#$7E");
        return;
    }

    if (ic->cb && ic->cb->need_arithmetic) {
        ic->cb->need_arithmetic(ic->cb_ctx);
    }

    // Stage 24-bit dst at z:$02..$04 and 24-bit src at z:$06..$08
    emit_load_word_a(ic, dst, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));

    if (dst_far) {
        emit_load_word_a(ic, dst, 1);
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
    }

    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));

    emit_load_word_a(ic, src, 0);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));

    if (src_far) {
        emit_load_word_a(ic, src, 1);
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
    }

    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x08));

    // Preserve Y in z:$0A while copying
    mir_emit(ic->mf, ic->cur, M65_STY, AM_DP, MW_ANY, mop_dp(0x0A));
    mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm(0));

    loop_bb = mir_func_add_block(ic->mf, "cp_lp");
    done_bb = mir_func_add_block(ic->mf, "cp_done");
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(loop_bb->id));

    ic->cur = loop_bb;

    if (inst->u.copy.is_volatile || (size & 1u)) {
        // Exact bytewise copy (preserves volatile byte order and odd sizes)
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IND_LONG_Y, MW_A8, mop_dp(0x06));
        mir_emit(ic->mf, ic->cur, M65_STA, AM_IND_LONG_Y, MW_A8, mop_dp(0x02));
        mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CPY, AM_IMM, MW_ANY, mop_imm((int32_t)size));
        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(loop_bb->id));
    } else {
        // Word-at-a-time copy for even non-volatile aggregates
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IND_LONG_Y, MW_A16, mop_dp(0x06));
        mir_emit(ic->mf, ic->cur, M65_STA, AM_IND_LONG_Y, MW_A16, mop_dp(0x02));
        mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CPY, AM_IMM, MW_ANY, mop_imm((int32_t)size));
        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(loop_bb->id));
    }

    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
    ic->cur = done_bb;
    mir_emit(ic->mf, ic->cur, M65_LDY, AM_DP, MW_ANY, mop_dp(0x0A));
}

static int near_ptr_proven_in_bank7e(const IselCtx *ic, IrValId ptr)
{
    const IrValue *v;

    if (ptr == IR_VAL_NONE || ptr >= ic->ir->value_count) {
        return 0;
    }

    v = &ic->ir->values[ptr];

    if (v->is_param || !v->def_inst) {
        return 0;
    }

    if (v->def_inst->op == IR_SLOT_ADDR) {
        return 1;
    }

    if (v->def_inst->op == IR_SYM_ADDR &&
        (v->def_inst->addr_space == AS_NEAR || v->def_inst->addr_space == AS_LORAM ||
         v->def_inst->addr_space == AS_DP)) {
        return 1;
    }

    return 0;
}

static int exits_without_frame_access(const IrFunc *f, IrBlockId id)
{
    const IrBlock *block = f->blocks[id];
    const IrInst *call = block->last ? block->last->prev : NULL;
    const char *name;
    int status;

    if (!block->last || block->last->op != IR_UNREACHABLE || !call || call->op != IR_CALL ||
        call->u.call.callee_val != IR_VAL_NONE || call->u.call.is_variadic ||
        (call->u.call.callee && call->u.call.callee->defined)) {
        return 0;
    }

    for (const IrInst *inst = block->first; inst != call; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_NOP && inst->op != IR_INLINE_MARK) {
            return 0;
        }
    }

    name = call->u.call.callee_name;
    status = name && (!strcmp(name, "exit") || !strcmp(name, "_Exit"));

    if (status && call->u.call.args.count == 1u) {
        const IrInst *arg = f->values[call->u.call.args.items[0]].def_inst;

        return arg && arg->op == IR_CONST && ir_type_bytes(arg->type) == 2u;
    }

    return name && (!strcmp(name, "abort") || !strcmp(name, "__builtin_abort")) &&
           call->u.call.args.count == 0u;
}

// A call's arguments can stay on the stack when its result only selects how to exit
static int call_only_selects_exit(const IrFunc *f, const IrInst *call)
{
    const IrInst *compare = call->next;
    const IrInst *branch;

    while (compare && compare->op == IR_CONST) {
        compare = compare->next;
    }

    if (!compare || !call->result ||
        (compare->op != IR_BOOL && compare->op != IR_CMP) || compare->ops[0] != call->result ||
        (compare->op == IR_CMP && (!f->values[compare->ops[1]].def_inst ||
         f->values[compare->ops[1]].def_inst->op != IR_CONST))) {
        return 0;
    }

    branch = compare->next;
    return branch && branch->op == IR_COND_BR && branch->ops[0] == compare->result &&
           !branch->u.cond_br.true_args.count && !branch->u.cond_br.false_args.count &&
           exits_without_frame_access(f, branch->u.cond_br.true_target) &&
           exits_without_frame_access(f, branch->u.cond_br.false_target);
}

// The return can occupy A, A/X, or the private 64-bit return words
static void drop_direct_call_arguments(IselCtx *ic, uint32_t bytes, IrType type, int keep_result)
{
    int keep_a = keep_result && !is_64bit(type);
    int keep_x = keep_result && is_32bit(type);
    MirInst *adjust;

    if (!bytes) {
        return;
    }

    // Two pulls cost about the same as adjusting S. A third pull is slower
    if (!keep_x && bytes <= 4u) {
        MirOp pop = keep_a ? M65_PLX : M65_PLA;

        for (uint32_t n = 0; n < bytes; n += 2u) {
            mir_emit(ic->mf, ic->cur, pop, AM_IMP, keep_a ? MW_ANY : MW_A16, mop_none());
        }

        return;
    }

    if (keep_x) {
        if (ic->cb && ic->cb->need_arithmetic) {
            ic->cb->need_arithmetic(ic->cb_ctx);
        }

        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    } else if (keep_a) {
        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
    }

    mir_emit(ic->mf, ic->cur, M65_TSC, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)bytes));
    adjust = mir_emit(ic->mf, ic->cur, M65_TCS, AM_IMP, MW_A16, mop_none());
    adjust->stack_delta = (int16_t)bytes;

    if (keep_x) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));
    } else if (keep_a) {
        mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    }
}

static int returns_stack_bitwise_word_pair(const IselCtx *ic, const IrInst *math)
{
    if (!math || (math->op != IR_AND && math->op != IR_OR && math->op != IR_XOR) ||
        (math->type != IR_I32 && math->type != IR_U32) ||
        ic->ir->values[math->result].use_count != 1u || !math->next ||
        math->next->op != IR_RET || !math->next->op_count ||
        math->next->ops[0] != math->result) {
        return 0;
    }

    for (uint32_t side = 0; side < 2u; ++side) {
        IrValId operand = math->ops[side];
        uint32_t slot;
        uint16_t word;

        // Loading either half must leave X alone once it holds the high word
        if (!get_direct_stack_param(ic, operand, &slot) &&
            !(get_const_word(ic, operand, 0, &word) && get_const_word(ic, operand, 1, &word))) {
            return 0;
        }
    }

    return 1;
}

static int returns_incremented_call(const IselCtx *ic, const IrInst *sum)
{
    const IrValue *input;
    const IrInst *call;
    const IrInst *next;
    uint16_t low, high;

    if (!sum || sum->op != IR_ADD || (sum->type != IR_I32 && sum->type != IR_U32) ||
        ic->ir->values[sum->result].use_count != 1u || !sum->next ||
        sum->next->op != IR_RET || !sum->next->op_count || sum->next->ops[0] != sum->result ||
        !get_const_word(ic, sum->ops[1], 0, &low) || low != 1u ||
        !get_const_word(ic, sum->ops[1], 1, &high) || high != 0u) {
        return 0;
    }

    input = &ic->ir->values[sum->ops[0]];
    call = input->def_inst;

    if (input->use_count != 1u || !call || call->op != IR_CALL ||
        (call->type != IR_I32 && call->type != IR_U32)) {
        return 0;
    }

    next = call->next;

    while (next && next->op == IR_CONST) {
        next = next->next;
    }

    return next == sum;
}

// The private bank entries are only available to two-argument calls
static const IrInst *signed_stack_argument(const IselCtx *ic, const IrInst *call, IrValId arg)
{
    const IrValue *value = &ic->ir->values[arg];
    const IrInst *sum = value->def_inst;
    const IrInst *sign;
    uint32_t slot;

    if (call->u.call.args.count < 3u || value->use_count != 1u || !sum ||
        sum->op != IR_ADD || ir_type_bytes(sum->type) != 4u) {
        return NULL;
    }

    sign = ic->ir->values[sum->ops[1]].def_inst;

    if (!sign || sign->op != IR_SEXT || sign->next != sum ||
        ir_type_bytes(ic->ir->values[sign->ops[0]].type) != 2u ||
        ic->ir->values[sign->result].use_count != 1u ||
        !get_direct_stack_param(ic, sum->ops[0], &slot) ||
        !get_direct_stack_param(ic, sign->ops[0], &slot) ||
        !no_mem_clobber_between(sum, call)) {
        return NULL;
    }

    return sum;
}

static void emit_signed_stack_argument(IselCtx *ic, const IrInst *sum)
{
    const IrInst *sign = ic->ir->values[sum->ops[1]].def_inst;
    IrValId narrow = sign->ops[0];
    MirBlock *negative = mir_func_add_block(ic->mf, "negative_argument");
    MirBlock *add = mir_func_add_block(ic->mf, "add_stack_argument");
    const MirInst *last = ic->cur->last;
    const MirInst *load = last && last->op == M65_PHA ? last->prev : NULL;
    uint32_t slot;

    // Reserve the outgoing high word first and use it to hold the sign during addition
    if (!load || load->op != M65_LDA || load->width_req != MW_A16 ||
        load->src.kind != MOP_STACK_SLOT || load->src.offset ||
        !get_direct_stack_param(ic, narrow, &slot) || load->src.slot_id != slot) {
        emit_load_word_a(ic, narrow, 0);
    }

    mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(negative->id));
    mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(add->id));
    ic->cur = negative;
    mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, mop_imm(0xFFFF));
    ic->cur = add;
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    emit_alu_word(ic, M65_ADC, sum->ops[0], 0);
    mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
    emit_load_word_a(ic, sum->ops[0], 1);
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_STACK, MW_A16, mop_imm(3));
    mir_emit(ic->mf, ic->cur, M65_STA, AM_STACK, MW_A16, mop_imm(3));
}

static int direct_word_arguments(const IrFunc *f, const IrInst *call)
{
    if (call->op != IR_CALL || call->u.call.callee_val != IR_VAL_NONE ||
        call->u.call.is_helper || call->u.call.is_variadic || call->u.call.has_sret) {
        return 0;
    }

    for (uint32_t i = 0; i < call->u.call.args.count; ++i) {
        IrType type = f->values[call->u.call.args.items[i]].type;

        if ((type != IR_I16 && type != IR_U16) ||
            (call->u.call.arg_sizes && call->u.call.arg_sizes[i])) {
            return 0;
        }
    }

    return 1;
}

// A tail callee can use incoming stack words that are already in its ABI positions
static int forwards_tail_stack_words(const IselCtx *ic, const IrInst *call, uint32_t bytes,
                                     int private_entry)
{
    const IrInst *ret = call->next;
    uint32_t offset = 0;

    if (ic->ir->has_sret || ic->ir->is_variadic ||
        call->u.call.is_helper || call->u.call.is_variadic || call->u.call.has_sret ||
        (bytes != 4u && bytes != 6u && bytes != 8u) || !ret || ret->op != IR_RET ||
        (ret->op_count ? (ret->op_count != 1u || ret->ops[0] != call->result ||
                         call->type != ic->ir->ret_type) : ic->ir->ret_type != IR_VOID)) {
        return 0;
    }

    for (uint32_t i = 0; i < call->u.call.args.count; ++i) {
        IrValId value = call->u.call.args.items[i];
        uint32_t size = 2u * type_word_count(ic->ir->values[value].type);
        uint32_t slot;

        if (call->u.call.arg_sizes && call->u.call.arg_sizes[i]) {
            return 0;
        }

        if (i < 2u && (size == 2u || private_entry)) {
            continue;
        }

        if (bytes == 6u && offset == 4u && size == 2u && i + 1u == call->u.call.args.count) {
            uint16_t literal;

            if (!get_const_word(ic, value, 0, &literal)) {
                return 0;
            }

            // The wrapper will read this copied argument before the tail call replaces it
            for (uint32_t s = 0; s < ic->mf->slot_count; ++s) {
                const MirStackSlot *incoming = &ic->mf->slots[s];

                if (incoming->is_param && !incoming->addr_taken &&
                    incoming->param_offset == 4 && incoming->size == 2u) {
                    return 1;
                }
            }

            return 0;
        }

        if (!get_direct_stack_param(ic, value, &slot) ||
            slot >= ic->mf->slot_count || !ic->mf->slots[slot].is_param ||
            ic->mf->slots[slot].size != size ||
            ic->mf->slots[slot].param_offset != (int32_t)offset) {
            return 0;
        }

        offset += size;
    }

    return bytes != 6u && offset == bytes;
}

static void mark_pushed_call_arguments(IselCtx *ic)
{
    const IrFunc *f = ic->ir;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *call = f->blocks[bi]->first; call; call = call->next) {
            const IrInst *producer;
            uint32_t i;

            if (call->op != IR_CALL || call->u.call.args.count < 3u ||
                !direct_word_arguments(f, call)) {
                continue;
            }

            // Calls already occur right-to-left. Only skip constants, and require each
            // producer to balance its own stack and have no other use for its result
            producer = call->prev;

            for (i = 0; i < call->u.call.args.count; ++i) {
                IrValId arg = call->u.call.args.items[i];

                while (producer && producer->op == IR_CONST) {
                    producer = producer->prev;
                }

                if (!producer || f->values[arg].def_inst != producer ||
                    f->values[arg].use_count != 1u || !direct_word_arguments(f, producer) ||
                    producer->u.call.args.count > 2u) {
                    break;
                }

                producer = producer->prev;
            }

            if (i != call->u.call.args.count) {
                continue;
            }

            // Argument zero goes straight from A to X. Argument one waits on top
            // of the stack for a pull into A, with the remaining arguments below
            for (i = 1; i < call->u.call.args.count; ++i) {
                ic->pushed_arg[call->u.call.args.items[i]] = 1;
            }
        }
    }
}

static void emit_runtime_call(IselCtx *ic, const IrInst *inst)
{
    IrValId mc_dst = IR_VAL_NONE;
    IrValId mc_src = IR_VAL_NONE;
    uint32_t mc_count = 0;
    uint32_t argc = inst->u.call.args.count;
    uint32_t stack_bytes = 0;
    uint32_t i;
    int keep_result = inst->result != IR_VAL_NONE && ic->ir->values[inst->result].use_count != 0u;
    int has_reg0 = 0;
    int has_reg1 = 0;
    IrValId reg0_val = IR_VAL_NONE;
    IrValId reg1_val = IR_VAL_NONE;
    int is_indirect = (inst->u.call.callee_val != IR_VAL_NONE);
    MirBlock *cont_bb = NULL;
    const char *bank_entry = NULL;

    if (inst->u.call.is_helper && !strcmp(inst->u.call.callee_name, "__fp_raise")) {
        emit_load_word_a(ic, inst->u.call.args.items[0], 0);
        mir_emit(ic->mf, ic->cur, M65_TSB, AM_ABS, MW_A16, mop_sym("__fp_exceptions", 0, 0, 0));
        return;
    }

    // Use a near helper for variable counts and inline constant counts with MVN
    // Guard constant copies whose widened near source might cross a bank
    if (match_near_memcpy(ic, inst, &mc_dst, &mc_src, &mc_count)) {
        int src_was_far = (ic->ir->values[inst->u.call.args.items[1]].type == IR_PTR24);
        int need_guard = (src_was_far && mc_count >= 2u && mc_count <= 65535u &&
                          !near_ptr_proven_in_bank7e(ic, mc_src));

        if (mc_count == 0u) {
            MirInst *ci;

            if (ic->cb && ic->cb->need_helper) {
                ic->cb->need_helper(ic->cb_ctx, "__zicc_memcpy_near");
            }

            // The near helper accepts the original source without far widening
            emit_load_word_a(ic, inst->u.call.args.items[2], 0);
            mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
            emit_load_word_a(ic, mc_src, 0);
            emit_load_word_x(ic, mc_dst);
            ci = mir_emit_call(ic->mf, ic->cur, "__zicc_memcpy_near", inst->u.call.is_long_call,
                               MR_A | MR_X | MR_FLAGS | MR_MEM | MR_ALL_DP);
            ci->aux = 0x100u | MR_A | MR_X;
            mir_emit(ic->mf, ic->cur, M65_PLX, AM_IMP, MW_ANY, mop_none());

            if (keep_result) {
                emit_store_a_word(ic, inst->result, 0);
            }

            return;
        }

        if (!need_guard) {
            emit_mvn_copy(ic, mc_dst, mc_src, mc_count, IR_VAL_NONE, "#$7E", "#$7E");

            if (keep_result) {
                emit_load_word_a(ic, mc_dst, 0);
                emit_store_a_word(ic, inst->result, 0);
            }

            return;
        }

        {
            MirBlock *slow_bb = mir_func_add_block(ic->mf, "mvn_slow");
            MirBlock *done_bb = mir_func_add_block(ic->mf, "mvn_done");
            uint32_t limit = 65537u - mc_count;
            MirInst *ci;

            emit_load_word_a(ic, mc_src, 0);
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16,
                     mop_imm((int32_t)(limit & 0xFFFFu)));
            mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(slow_bb->id));
            emit_mvn_copy(ic, mc_dst, mc_src, mc_count, IR_VAL_NONE, "#$7E", "#$7E");

            if (keep_result) {
                emit_load_word_a(ic, mc_dst, 0);
                emit_store_a_word(ic, inst->result, 0);
            }

            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

            ic->cur = slow_bb;
            mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY,
                     mop_imm((int32_t)(mc_count & 0xFFFFu)));
            mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, mop_imm(0x007E));
            emit_load_word_a(ic, mc_src, 0);
            mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
            emit_load_word_x(ic, mc_dst);
            ci = mir_emit_call(ic->mf, ic->cur, "memcpy", inst->u.call.is_long_call,
                               MR_A | MR_X | MR_FLAGS | MR_MEM | MR_ALL_DP);
            ci->aux = 0x100u | MR_X;
            mir_emit(ic->mf, ic->cur, M65_PLX, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_PLX, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_PLX, AM_IMP, MW_ANY, mop_none());

            if (keep_result) {
                emit_store_a_word(ic, inst->result, 0);
            }

            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
            ic->cur = done_bb;
            return;
        }
    }

    if (inst->u.call.req_float_fmt && ic->cb && ic->cb->need_float_format) {
        ic->cb->need_float_format(ic->cb_ctx);
    }

    if (inst->u.call.req_int64_fmt && ic->cb && ic->cb->need_int64_format) {
        ic->cb->need_int64_format(ic->cb_ctx);
    }

    if (is_indirect) {
        MirInst *pea;

        cont_bb = mir_func_add_block(ic->mf, "icall_ret");
        mir_emit(ic->mf, ic->cur, M65_PHY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PHK, AM_IMP, MW_ANY, mop_none());
        pea = mir_emit(ic->mf, ic->cur, M65_PEA, AM_ABS, MW_ANY, mop_label(cont_bb->id));
        pea->aux = 1; // flag for mir_emit to emit .loword(label-1)
    }

    // Known-bank private entries take both low words in X and A
    if (!is_indirect && ic->cb && ic->cb->bank_call_entry && inst->u.call.source_call) {
        bank_entry = ic->cb->bank_call_entry(inst->u.call.source_call);
    }

    // Push stack arguments right-to-left
    for (i = argc; i > 0; --i) {
        uint32_t idx = i - 1u;
        IrValId aval = inst->u.call.args.items[idx];
        uint32_t agg_sz = inst->u.call.arg_sizes ? inst->u.call.arg_sizes[idx] : 0u;
        IrType atype = ic->ir->values[aval].type;
        uint32_t nw = type_word_count(atype);
        int is_reg = (agg_sz == 0) &&
                     (!inst->u.call.is_variadic || idx < inst->u.call.fixed_param_count) &&
                     idx < 2u && (nw == 1u || bank_entry);

        if (is_reg) {
            if (idx == 0) {
                has_reg0 = 1;
                reg0_val = aval;
            } else {
                has_reg1 = 1;
                reg1_val = aval;
            }

            continue;
        }

        if (ic->pushed_arg[aval]) {
            stack_bytes += 2u;
            continue;
        }

        if (agg_sz > 0) {
            uint32_t aligned = (agg_sz + 1u) & ~1u;

            emit_push_aggregate_arg(ic, inst, aval, agg_sz);
            stack_bytes += aligned;
        } else {
            uint32_t w;
            const IrInst *sum = nw == 2u && ic->folded[aval] ?
                                signed_stack_argument(ic, inst, aval) : NULL;

            if (sum) {
                emit_signed_stack_argument(ic, sum);
                stack_bytes += 4u;
                continue;
            }

            if (nw == 4u && ic->folded[aval] && emit_loaded_wide_argument(ic, inst, aval)) {
                stack_bytes += 8u;
                continue;
            }

            for (w = nw; w > 0; --w) {
                uint16_t imm = 0;
                MirOpnd sym_op;

                if (get_const_word(ic, aval, w - 1u, &imm)) {
                    mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, mop_imm((int32_t)imm));
                } else if (get_sym_imm_opnd(ic, aval, w - 1u, &sym_op)) {
                    mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, sym_op);
                } else {
                    emit_load_word_a(ic, aval, w - 1u);
                    mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
                }
            }

            stack_bytes += nw * 2u;
        }
    }

    // Hidden aggregate return pointer sits at incoming stack offset 0
    if (inst->u.call.has_sret && inst->u.call.sret_ptr != IR_VAL_NONE) {
        emit_load_word_a(ic, inst->u.call.sret_ptr, 0);
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        stack_bytes += 2u;
    }

    if (is_indirect) {
        MirInst *jml;

        if (ic->cb && ic->cb->need_arithmetic) {
            ic->cb->need_arithmetic(ic->cb_ctx);
        }

        // Push 4-byte function pointer while loading register arguments
        emit_load_word_a(ic, inst->u.call.callee_val, 1);
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        emit_load_word_a(ic, inst->u.call.callee_val, 0);
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());

        if (has_reg0) {
            emit_load_word_x(ic, reg0_val);
        }

        if (has_reg1) {
            emit_load_word_a(ic, reg1_val, 0);
        }

        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PHX, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_imm(5));
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_imm(7));
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x08));
        mir_emit(ic->mf, ic->cur, M65_PLX, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PLY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PLY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_TSC, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)(stack_bytes + 2u)));
        mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());

        // Use MP_CALL marker for clobber tracking, then emit jml [__arith_rhs]
        jml = mir_emit(ic->mf, ic->cur, M65_JML, AM_IND_LONG, MW_A16, mop_dp(0x06));
        jml->clobbers = MR_A | MR_X | MR_FLAGS | MR_MEM | MR_ALL_DP;
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(cont_bb->id));

        ic->cur = cont_bb;
        // Adapter cleaned up stack_bytes + 3-byte return address; restore saved Y
        mir_emit(ic->mf, ic->cur, M65_PLY, AM_IMP, MW_ANY, mop_none());
        ic->cur->last->stack_delta = (int16_t)(stack_bytes + 5u);
        ic->mf->has_unknown_call = 1;
    } else {
        char public_name[140];
        const char *target_name = bank_entry;
        uint32_t clobber_mask = MR_A | MR_X | MR_FLAGS | MR_MEM | MR_ALL_DP;

        if (has_reg0) {
            emit_load_word_x(ic, reg0_val);
        }

        if (has_reg1) {
            if (ic->pushed_arg[reg1_val]) {
                mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
            } else {
                emit_load_word_a(ic, reg1_val, 0);
            }
        }

        if (!target_name) {
            if (inst->u.call.is_helper) {
                target_name = inst->u.call.callee_name;

                if (ic->cb && ic->cb->need_helper) {
                    ic->cb->need_helper(ic->cb_ctx, target_name);
                }
            } else {
                snprintf(public_name, sizeof public_name, "%s", inst->u.call.callee_name);
                target_name = public_name;
            }
        }

        if (ic->cb && ic->cb->lookup_dp_summary && !ic->parser->no_dp_summaries) {
            uint32_t dp_writes = 0;

            if (ic->cb->lookup_dp_summary(ic->cb_ctx, target_name, &dp_writes)) {
                clobber_mask = MR_A | MR_X | MR_FLAGS | MR_MEM |
                               ((dp_writes & 0xFFFFu) << MR_DP_SHIFT);
            }
        }

        {
            MirInst *ci = mir_emit_call(ic->mf, ic->cur, target_name,
                                        inst->u.call.is_long_call, clobber_mask);

            ci->aux = 0x100u | (has_reg0 ? MR_X : 0u) | (has_reg1 ? MR_A : 0u);

            if (forwards_tail_stack_words(ic, inst, stack_bytes, bank_entry != NULL)) {
                ci->aux |= MIR_CALL_FORWARD_WORDS;
            }
        }

        if (!stack_bytes || !call_only_selects_exit(ic->ir, inst)) {
            drop_direct_call_arguments(ic, stack_bytes, inst->type, keep_result);
        }
    }

    if (keep_result) {
        const IrInst *next = inst->next;

        if (ic->pushed_arg[inst->result]) {
            mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
            return;
        }

        while (next && next->op == IR_CONST) {
            next = next->next;
        }

        if (next && next->result != IR_VAL_NONE && ic->folded[next->result] &&
            returns_incremented_call(ic, next)) {
            return;
        }

        if (is_64bit(inst->type)) {
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else {
            emit_store_a_word(ic, inst->result, 0);

            if (is_32bit(inst->type)) {
                mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
                emit_store_a_word(ic, inst->result, 1);
            }
        }
    }
}

static int strcpy_char_pointer(Type type, int far_pointer)
{
    return type.base == TY_CHAR && type.pointers == 1 && !type.array &&
           ast_far_pointer(type) == far_pointer && !ast_object_volatile(ast_pointed_type(type));
}

// Let a private string entry consume the original words before their bank is attached
static void select_near_string_calls(IrFunc *f, const Parser *p)
{
    int changed = 0;

    if (f->is_interrupt || !p || p->no_body_optimizations || p->no_strength_reduction) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *call = f->blocks[bi]->first; call; call = call->next) {
            const Symbol *fn;
            const char *target;
            IrValId near_args[2];
            unsigned pointers, count;
            unsigned literal_character = 0;

            if (call->op != IR_CALL || call->u.call.callee_val != IR_VAL_NONE) {
                continue;
            }

            fn = call->u.call.callee;

            if (!fn || fn->defined || fn->internal || fn->old_style || fn->variadic ||
                !call->u.call.arg_types || fn->type.base != TY_INT || fn->type.pointers) {
                continue;
            }

            if (!strcmp(fn->asm_name, "strcmp") && call->type == IR_I16) {
                target = "__zicc_strcmp_near";
                pointers = 2;
                count = 2;
            } else if (!strcmp(fn->asm_name, "strncmp") && call->type == IR_I16) {
                target = "__zicc_strncmp_near";
                pointers = 2;
                count = 3;
            } else if (!strcmp(fn->asm_name, "strlen") && call->type == IR_U16) {
                target = "__zicc_strlen_near";
                pointers = 1;
                count = 1;
            } else {
                continue;
            }

            if (fn->param_count != (int)count || call->u.call.args.count != count ||
                (count == 3u && call->u.call.arg_types[2] != IR_U16)) {
                continue;
            }

            unsigned i;

            for (i = 0; i < pointers; ++i) {
                IrValId argument = call->u.call.args.items[i];
                const IrInst *conversion = f->values[argument].def_inst;

                if (!strcpy_char_pointer(fn->params[i], 1) || !conversion) {
                    break;
                }

                if (conversion->op == IR_NEAR_TO_FAR &&
                    f->values[conversion->ops[0]].type == IR_PTR16) {
                    near_args[i] = conversion->ops[0];
                } else if (i == 1u && count == 2u && conversion->op == IR_SYM_ADDR &&
                           conversion->addr_space == AS_ROM && !conversion->u.sym.offset &&
                           conversion->u.sym.str && conversion->u.sym.str->size == 2u &&
                           conversion->u.sym.str->bytes[0] && !conversion->u.sym.str->bytes[1]) {
                    literal_character = conversion->u.sym.str->bytes[0];
                } else {
                    break;
                }
            }

            if (i != pointers) {
                continue;
            }

            for (i = 0; i < pointers - (literal_character != 0); ++i) {
                call->u.call.args.items[i] = near_args[i];
                call->u.call.arg_types[i] = IR_PTR16;
            }

            if (literal_character) {
                IrInst *literal = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);

                literal->u.imm.u64 = literal_character;
                ir_block_insert_before(f->blocks[bi], call, literal);
                f->values[literal->result].def_block = bi;
                call->u.call.args.items[1] = literal->result;
                call->u.call.arg_types[1] = IR_U16;
                target = "__zicc_strcmp_near_char";
            }

            call->u.call.callee = NULL;
            call->u.call.callee_name = target;
            call->u.call.source_call = NULL;
            call->u.call.is_helper = 1;
            changed = 1;
        }
    }

    if (changed) {
        ir_dce(f);
    }
}

static const IrInst *literal_string_call(const IselCtx *ic, const IrInst *inst, uint32_t *size)
{
    const Symbol *function = inst->u.call.callee;
    const IrInst *source;
    const String *literal;
    const unsigned char *end;

    if ((ic->parser && ic->parser->no_copy_selection) || inst->u.call.callee_val != IR_VAL_NONE ||
        !function || function->defined || function->internal || function->variadic ||
        strcmp(function->name, "strcpy") || function->param_count != 2 || inst->u.call.args.count != 2u ||
        !strcpy_char_pointer(function->type, 0) || !strcpy_char_pointer(function->params[0], 0) ||
        !strcpy_char_pointer(function->params[1], 1)) {
        return NULL;
    }

    source = ic->ir->values[inst->u.call.args.items[1]].def_inst;

    if (!source || source->op != IR_SYM_ADDR || source->type != IR_PTR24 ||
        source->u.sym.offset || !source->u.sym.str) {
        return NULL;
    }

    literal = source->u.sym.str;
    end = memchr(literal->bytes, 0, literal->size);

    if (!end || end - literal->bytes >= UINT16_MAX) {
        return NULL;
    }

    *size = (uint32_t)(end - literal->bytes) + 1u;
    return source;
}

static int emit_short_memset(IselCtx *ic, const IrInst *call)
{
    const Symbol *fn = call->u.call.callee;
    IrValId dst;
    IrValId fill;
    const IrKnown *address;
    uint16_t count;
    uint16_t byte = 0;
    uint32_t off = 0;
    int literal;
    int in_bank;

    if (!fn || fn->defined || fn->internal || fn->old_style || fn->variadic ||
        call->u.call.callee_val != IR_VAL_NONE || ic->ir->is_interrupt ||
        (ic->parser && ic->parser->no_copy_selection) || strcmp(fn->name, "memset") ||
        fn->param_count != 3 || call->u.call.args.count != 3u ||
        fn->type.base != TY_VOID || fn->type.pointers != 1 || ast_far_pointer(fn->type) ||
        fn->params[0].base != TY_VOID || fn->params[0].pointers != 1 || ast_far_pointer(fn->params[0]) ||
        call->u.call.arg_types[0] != IR_PTR16 || call->u.call.arg_types[1] != IR_I16 ||
        call->u.call.arg_types[2] != IR_U16 ||
        !get_const_word(ic, call->u.call.args.items[2], 0, &count) || count > 16u) {
        return 0;
    }

    dst = call->u.call.args.items[0];
    fill = call->u.call.args.items[1];
    literal = get_const_word(ic, fill, 0, &byte);
    address = &ic->ir->values[dst].known;
    in_bank = address->valid && (uint64_t)address->umax + count <= 65536u;

    if (count > 8u && !(literal && in_bank)) {
        return 0;
    }

    if (count) {
        emit_load_word_x(ic, dst);

        if (literal && in_bank && count >= 2u) {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm((byte & 255u) * 257u));

            for (; off + 1u < count; off += 2u) {
                mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A16, mop_sym("$0000", (int32_t)off, 0, 0));
            }
        } else {
            emit_load_byte_a8(ic, fill);
        }

        if (count >= 5u && off == 0u) {
            MirInst *move;

            // Seed one byte and copy it forward. MVN wraps both indices inside bank $7e
            mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
            mir_emit(ic->mf, ic->cur, M65_TXY, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(count - 2u));
            move = mir_emit(ic->mf, ic->cur, MP_MVN, AM_IMP, MW_A16, mop_none());
            move->text = "#$7E";
            move->text2 = "#$7E";
        } else {
            for (; off < count; ++off) {
                mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8,
                         mop_sym("$0000", in_bank ? (int32_t)off : 0, 0, 0));

                if (!in_bank && off + 1u < count) {
                    mir_emit(ic->mf, ic->cur, M65_INX, AM_IMP, MW_ANY, mop_none());
                }
            }
        }
    }

    if (call->result && ic->ir->values[call->result].use_count) {
        emit_load_word_a(ic, dst, 0);
        emit_store_a_word(ic, call->result, 0);
    }

    return 1;
}

static void emit_call_inst(IselCtx *ic, const IrInst *inst)
{
    uint32_t size;
    const IrInst *source = literal_string_call(ic, inst, &size);
    IrValId dst, src;
    MirBlock *slow = NULL;
    MirBlock *done = NULL;
    char label[140];

    if (emit_short_memset(ic, inst)) {
        return;
    }

    if (!source) {
        emit_runtime_call(ic, inst);
        return;
    }

    dst = inst->u.call.args.items[0];
    src = inst->u.call.args.items[1];
    format_ir_sym_name(source, label, sizeof label);

    if (size <= 3u) {
        emit_load_word_x(ic, dst);

        for (uint32_t off = 0; off < size; ++off) {
            // A full far address can carry into the next ROM bank; the near cursor wraps within WRAM
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG, MW_A8, mop_sym(label, (int32_t)off, 0, 1));
            mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));

            if (off + 1u < size) {
                mir_emit(ic->mf, ic->cur, M65_INX, AM_IMP, MW_ANY, mop_none());
            }
        }
    } else {
        char bank[164];

        slow = mir_func_add_block(ic->mf, "strcpy_crosses_bank");
        done = mir_func_add_block(ic->mf, "strcpy_done");
        snprintf(bank, sizeof bank, "#.bankbyte(%s)", label);
        emit_load_word_x(ic, src);
        mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm((int32_t)(65537u - size)));
        mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(slow->id));
        emit_mvn_copy(ic, dst, src, size, IR_VAL_NONE, bank, "#$7E");
    }

    if (inst->result != IR_VAL_NONE && ic->ir->values[inst->result].use_count) {
        emit_load_word_a(ic, dst, 0);
        emit_store_a_word(ic, inst->result, 0);
    }

    if (slow) {
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = slow;
        emit_runtime_call(ic, inst);
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;
    }
}

static int get_const_far_addr(const IselCtx *ic, IrValId ptr, uint32_t *out_addr)
{
    uint32_t add = 0;
    IrValId cur = ptr;

    while (cur != IR_VAL_NONE && cur < ic->ir->value_count) {
        const IrValue *v = &ic->ir->values[cur];

        if (v->is_param || !v->def_inst) {
            return 0;
        }

        if (v->def_inst->op == IR_PTR_ADD && v->def_inst->op_count == 1u) {
            add += (uint32_t)v->def_inst->u.ptr_add.imm_offset;
            cur = v->def_inst->ops[0];
            continue;
        }

        if (v->def_inst->op == IR_INT_TO_PTR && v->def_inst->op_count == 1u) {
            cur = v->def_inst->ops[0];
            continue;
        }

        if (v->def_inst->op == IR_CONST) {
            *out_addr = ((uint32_t)v->def_inst->u.imm.u64 + add) & 0xFFFFFFu;
            return 1;
        }

        return 0;
    }

    return 0;
}

typedef enum {
    ADDR_TILE_NONE = 0,
    ADDR_TILE_CONST_FAR,
    ADDR_TILE_SYM,
    ADDR_TILE_SLOT,
    ADDR_TILE_SYM_IDX,
    ADDR_TILE_NEAR_PTR,
    ADDR_TILE_DP_IND,
    ADDR_TILE_DP_IND_Y
} AddrTileKind;

typedef struct {
    AddrTileKind kind;
    int is_far;
    uint8_t is_zp;
    uint32_t const_far_addr;
    char sym_name[140];
    int32_t offset;
    uint32_t mslot;
    IrValId base_val; // near ptr vreg for ADDR_TILE_NEAR_PTR
    uint8_t prefer_y;
    IrValId shared_index_ptr;
    uint8_t share_scaled_value;
    uint8_t reuse_header_index;
    IrValId idx_val; // index vreg for ADDR_TILE_SYM_IDX
    uint32_t scale;
    uint16_t index_bias;
} AddrTile;

static int idx_fits_u16_scaled(const IselCtx *ic, IrValId idx, uint32_t scale,
                               IrValId *out_narrow_idx)
{
    const IrValue *v;

    *out_narrow_idx = idx;

    if (idx == IR_VAL_NONE || idx >= ic->ir->value_count || scale == 0 || scale > 65535u) {
        return 0;
    }

    v = &ic->ir->values[idx];

    if (!v->is_param && v->def_inst && v->def_inst->op == IR_ZEXT &&
        v->def_inst->op_count == 1u) {
        IrValId inner = v->def_inst->ops[0];
        const IrValue *iv = &ic->ir->values[inner];

        if ((iv->type == IR_U8 || iv->type == IR_I1) && 255u * scale <= 65535u) {
            // A byte-only value has no defined high byte. Keep its explicit word conversion
            if (!ic->byte_only || !ic->byte_only[inner]) {
                *out_narrow_idx = inner;
            }

            return 1;
        }

        if (iv->type == IR_U16) {
            if (scale == 1u || (iv->known.valid && (uint64_t)iv->known.umax * scale <= 65535ULL)) {
                *out_narrow_idx = inner;
                return 1;
            }
        }
    }

    if (!v->is_param && v->def_inst && v->def_inst->op == IR_SEXT &&
        v->def_inst->op_count == 1u) {
        IrValId inner = v->def_inst->ops[0];
        const IrValue *iv = &ic->ir->values[inner];

        if (iv->known.valid && iv->known.signed_valid && iv->known.min >= 0 &&
            (uint64_t)iv->known.max * scale <= 65535ULL) {
            *out_narrow_idx = inner;
            return 1;
        }
    }

    if ((v->type == IR_U8 || v->type == IR_I1) && 255u * scale <= 65535u) {
        return 1;
    }

    if (v->type == IR_U16 && scale == 1u) {
        return 1;
    }

    if (v->known.valid && v->known.signed_valid && v->known.min >= 0 &&
        (uint64_t)v->known.max * scale <= 65535ULL) {
        return 1;
    }

    if (v->known.valid && !ir_type_is_signed(v->type) &&
        (uint64_t)v->known.umax * scale <= 65535ULL) {
        return 1;
    }

    return 0;
}

static int sym_is_u16_bounded_array(const IselCtx *ic, const IrInst *sym_inst, IrValId idx,
                                    IrValId *out_narrow_idx)
{
    const Symbol *s;
    const IrValue *iv;

    if (!ic->parser || !sym_inst || sym_inst->op != IR_SYM_ADDR || !sym_inst->u.sym.sym) {
        return 0;
    }

    s = sym_inst->u.sym.sym->storage ? sym_inst->u.sym.sym->storage : sym_inst->u.sym.sym;

    if (!s->type.array || ast_type_width(ic->parser, s->type) > 65535u) {
        return 0;
    }

    iv = &ic->ir->values[idx];

    if (!iv->is_param && iv->def_inst &&
        (iv->def_inst->op == IR_ZEXT || iv->def_inst->op == IR_SEXT) &&
        iv->def_inst->op_count == 1u &&
        ir_type_bytes(ic->ir->values[iv->def_inst->ops[0]].type) <= 2u) {
        IrValId inner = iv->def_inst->ops[0];

        *out_narrow_idx = (ic->byte_only && ic->byte_only[inner]) ? idx : inner;
        return 1;
    }

    if (ir_type_bytes(iv->type) <= 2u) {
        *out_narrow_idx = idx;
        return 1;
    }

    return 0;
}

// In C a load or store through an address made from a declared object must land inside that
// object, and a near object never runs past the end of its bank, so absolute indexed addressing
// off the symbol cannot carry into the wrong bank. Pointers of unknown origin keep wrapping
#define NEAR_RAM_LOWEST 0x0100u // Every linker configuration starts near RAM at $7E0100 or later

static int sym_access_stays_in_object(const IselCtx *ic, const IrInst *sym, IrValId idx,
                                      int64_t total, int exact_offsets, uint32_t access_bytes,
                                      const IrInst *access, IrValId *out_narrow_idx)
{
    const Symbol *s;
    const IrValue *iv;
    IrValId inner = idx;
    int sign_extended = 0;
    uint32_t size;

    // Low RAM objects end below $2000, so they cannot run past the bank either. A volatile low RAM
    // access keeps its index wrapping inside the bank, as hardware-style tables rely on
    // Interrupt handlers qualify too: their prologue sets DBR=$7E, and interrupt_addressing.py only
    // moves DBR to $80 when every indexed symbol is a low RAM object, which the $80 mirror also holds
    if (!ic->parser || !access ||
        (sym->addr_space != AS_NEAR &&
         (sym->addr_space != AS_LORAM || (access->u.mem.flags & IR_MEM_VOLATILE))) ||
        !sym->u.sym.sym || sym->u.sym.str || sym->u.sym.is_func_adapter ||
        (access->u.mem.flags & IR_MEM_MMIO)) {
        return 0;
    }

    s = sym->u.sym.sym->storage ? sym->u.sym.sym->storage : sym->u.sym.sym;

    if (ast_function_type(s->type)) {
        return 0;
    }

    size = ast_type_width(ic->parser, s->type);

    if (size == 0u || size > 0xFFFFu) {
        return 0;
    }

    if (total < 0) {
        // a[i - k] may step back from the symbol: near objects start at or after NEAR_RAM_LOWEST, so
        // the operand itself cannot wrap. An index sum that wraps below zero would land at least
        // 64K - k into the object, past the end of any object small enough, so that wrap is undefined
        // The scaled index then reaches at most size - total, which must fit in X
        if (total < -(int64_t)NEAR_RAM_LOWEST || ic->ir->is_interrupt || (int64_t)size - total > 0xFFFF ||
            (!exact_offsets && (int64_t)size >= 65536 + total + (int64_t)access_bytes)) {
            return 0;
        }
    } else if (!exact_offsets || total + (int64_t)access_bytes > (int64_t)size) {
        // The fixed part of the address must already be inside the object, and only C pointer
        // arithmetic may move into the operand, not a constant taken out of an index sum such as
        // (uint16_t)(k + 1000) that wraps at 64K
        return 0;
    }

    iv = &ic->ir->values[idx];

    if (!iv->is_param && iv->def_inst &&
        (iv->def_inst->op == IR_ZEXT || iv->def_inst->op == IR_SEXT) &&
        iv->def_inst->op_count == 1u &&
        ir_type_bytes(ic->ir->values[iv->def_inst->ops[0]].type) <= 2u) {
        inner = iv->def_inst->ops[0];
        sign_extended = iv->def_inst->op == IR_SEXT;
    } else if (ir_type_bytes(iv->type) > 2u) {
        return 0;
    }

    // A negative index could step back below a positive displacement, which X cannot express
    if (total > 0 && (sign_extended || ir_type_is_signed(ic->ir->values[inner].type))) {
        const IrKnown *range = &ic->ir->values[inner].known;

        if (!range->valid || !range->signed_valid || range->min < 0) {
            return 0;
        }
    }

    // A byte-only value has no defined high byte. Keep its explicit word conversion
    *out_narrow_idx = (inner != idx && ic->byte_only && ic->byte_only[inner]) ? idx : inner;
    return 1;
}

static void format_ir_sym_name(const IrInst *sym, char *out, size_t cap)
{
    if (sym->u.sym.str) {
        snprintf(out, cap, "%s", sym->u.sym.name);
    } else {
        snprintf(out, cap, "%s", sym->u.sym.name);
    }
}

static int match_dp_ptr_load(const IselCtx *ic, IrValId val, const IrInst *consumer,
                             char *out_name, size_t cap, int *out_is_far)
{
    const IrValue *bv;
    const IrValue *pv;
    const IrInst *ld;

    if ((ic->parser && ic->parser->no_direct_dpage) || !consumer) {
        return 0;
    }

    if (val == IR_VAL_NONE || val >= ic->ir->value_count) {
        return 0;
    }

    bv = &ic->ir->values[val];

    if (bv->is_param || !bv->def_inst || bv->def_inst->op != IR_LOAD) {
        return 0;
    }

    ld = bv->def_inst;

    if ((ld->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0) {
        return 0;
    }

    if (ld->type != IR_PTR16 && ld->type != IR_PTR24) {
        return 0;
    }

    if (!no_mem_clobber_between(ld, consumer)) {
        return 0;
    }

    pv = &ic->ir->values[ld->ops[0]];

    if (pv->is_param || !pv->def_inst || pv->def_inst->op != IR_SYM_ADDR ||
        pv->def_inst->addr_space != AS_DP || pv->def_inst->u.sym.offset != 0 ||
        pv->def_inst->u.sym.is_func_adapter) {
        return 0;
    }

    format_ir_sym_name(pv->def_inst, out_name, cap);
    *out_is_far = (ld->type == IR_PTR24);
    return 1;
}

// Whether a value is only the address of loads and stores (not a stored value) later in one block
static int addresses_only_rest_of_block(const IrInst *from, IrValId ptr, uint32_t use_count)
{
    uint32_t found = 0;

    for (const IrInst *inst = from->next; inst; inst = inst->next) {
        if (!ir_inst_uses_value(inst, ptr)) {
            continue;
        }

        if (!((inst->op == IR_LOAD && inst->ops[0] == ptr) ||
              (inst->op == IR_STORE && inst->ops[0] == ptr && inst->ops[1] != ptr))) {
            return 0;
        }

        ++found;
    }

    return found == use_count;
}

// Fields of one table entry, such as t[i].a and t[i].b, written or read in the same block share
// one scaled index. Each access names the table plus its field (a:.loword(t+field),x) instead of
// first adding the table's address to the index
static int shared_entry_fields(const IrFunc *f, const IrValue *value)
{
    const IrInst *def = value->def_inst;
    IrValId ptr = def->result;
    uint32_t found = 0;

    for (const IrInst *inst = def->next; inst; inst = inst->next) {
        if (!ir_inst_uses_value(inst, ptr)) {
            continue;
        }

        if ((inst->op == IR_LOAD && inst->ops[0] == ptr) ||
            (inst->op == IR_STORE && inst->ops[0] == ptr && inst->ops[1] != ptr)) {
            ++found;
            continue;
        }

        // A field offset whose own uses are all accesses later in this block
        if (inst->op == IR_PTR_ADD && inst->op_count == 1u && inst->ops[0] == ptr &&
            addresses_only_rest_of_block(inst, inst->result, f->values[inst->result].use_count)) {
            ++found;
            continue;
        }

        return 0;
    }

    return found >= 2u && found == value->use_count;
}

// Keep a shared index for nearby loads and stores that use it as their address
static int shared_local_address_pair(const IrValue *value)
{
    const IrInst *inst = value->def_inst;
    IrValId ptr = inst->result;
    unsigned accesses = 0;

    if (value->use_count != 2u) {
        return 0;
    }

    // Avoid keeping an index register live over a long stretch of unrelated work
    for (unsigned distance = 0; distance < 8u && inst->next; ++distance) {
        inst = inst->next;

        if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == ptr) {
            ++accesses;

            if (accesses == 2u) {
                return 1;
            }
        }
    }

    return 0;
}

static int near_ptr_only_mem_uses(const IrFunc *f, const IrInst *consumer, IrValId ptr)
{
    const IrValue *v;
    const IrBlock *block;
    uint32_t mem_uses = 0u;

    if (!f || !consumer || ptr == IR_VAL_NONE || ptr >= f->value_count ||
        consumer->block_id >= f->block_count) {
        return 0;
    }

    v = &f->values[ptr];

    if (v->use_count == 1u) {
        return 1;
    }

    block = f->blocks[consumer->block_id];

    for (const IrInst *inst = block->first; inst; inst = inst->next) {
        if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == ptr &&
            !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
            ++mem_uses;
        }
    }

    return mem_uses == v->use_count;
}

static int near_ptr_dereferenced_in_block(const IrBlock *block, const IrInst *stop, IrValId base,
                                          int require_declared_array)
{
    if (!block) {
        return 0;
    }

    for (const IrInst *inst = block->first; inst && inst != stop; inst = inst->next) {
        if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == base &&
            !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
            (!require_declared_array || inst->u.mem.declared_array_element)) {
            return 1;
        }
    }

    return 0;
}

// A non-volatile dereference that control always reaches after stop also proves the pointer stays
// in bank $7E. The walk follows the later blocks every path passes through, and stops before base
// is defined again, so the dereference uses the same pointer value
static int near_ptr_dereferenced_after(const IrFunc *f, const IrInst *stop, IrValId base,
                                       int require_declared_array)
{
    const IrValue *v = &f->values[base];
    IrBlockId def_block = v->is_param ? v->def_block :
                          (v->def_inst ? v->def_inst->block_id : IR_BLOCK_NONE);
    const IrBlock *block = f->blocks[stop->block_id];
    const IrInst *inst = stop->next;

    if (def_block == IR_BLOCK_NONE) {
        return 0;
    }

    for (unsigned steps = 0u; steps < 8u; ++steps) {
        IrBlockId next;

        for (; inst; inst = inst->next) {
            if (ir_inst_may_stop_control(inst)) {
                return 0;
            }

            if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == base &&
                (!require_declared_array || inst->u.mem.declared_array_element)) {
                return 1;
            }
        }

        next = ir_next_certain_block(f, block);

        if (next == IR_BLOCK_NONE || next >= f->block_count || next == def_block || !f->blocks[next]) {
            return 0;
        }

        block = f->blocks[next];
        inst = block->first;
    }

    return 0;
}

static int near_ptr_dereferenced_before(const IrFunc *f, const IrInst *consumer, IrValId base,
                                        int require_declared_array)
{
    const IrBlock *block;

    if (!f || !consumer || base == IR_VAL_NONE || consumer->block_id >= f->block_count) {
        return 0;
    }

    block = f->blocks[consumer->block_id];

    if (near_ptr_dereferenced_in_block(block, consumer, base, require_declared_array) ||
        near_ptr_dereferenced_after(f, consumer, base, require_declared_array)) {
        return 1;
    }

    // Check dominating blocks (entry block 0 dominates every reachable block)
    if (f->dom_valid) {
        IrBlockId dom_id = block->idom;

        for (unsigned steps = 0u; steps < 8u && dom_id != IR_BLOCK_NONE &&
             dom_id < f->block_count && dom_id != block->id; ++steps) {
            const IrBlock *dom = f->blocks[dom_id];

            if (near_ptr_dereferenced_in_block(dom, NULL, base, require_declared_array)) {
                return 1;
            }

            if (!dom || dom->idom == dom_id) {
                break;
            }

            dom_id = dom->idom;
        }
    } else if (consumer->block_id != 0u) {
        if (near_ptr_dereferenced_in_block(f->blocks[0], NULL, base, require_declared_array)) {
            return 1;
        }
    }

    return 0;
}

static uint32_t near_ptr_declared_array_size(const IselCtx *ic, IrValId base)
{
    const IrFunc *f = ic->ir;
    IrValId cur = base;

    if (!ic->parser || !f) {
        return 0u;
    }

    for (unsigned steps = 0u; steps < 6u && cur != IR_VAL_NONE && cur < f->value_count; ++steps) {
        const IrValue *v = &f->values[cur];

        if (v->is_param) {
            const IrBlock *block = v->def_block < f->block_count ? f->blocks[v->def_block] : NULL;
            uint32_t param_index = v->def_param_index;
            IrValId init_val = IR_VAL_NONE;
            int found_init = 0;

            if (!block || param_index >= block->param_count) {
                return 0u;
            }

            // Follow a loop pointer cursor back to its single entry address
            for (uint32_t p = 0u; p < block->pred_count; ++p) {
                const IrBlock *pred = f->blocks[block->preds[p]];
                const IrInst *term = pred ? pred->last : NULL;
                IrValId arg = IR_VAL_NONE;

                if (!term) {
                    return 0u;
                }

                if (term->op == IR_BR && term->u.br.target == block->id &&
                    param_index < term->u.br.args.count) {
                    arg = term->u.br.args.items[param_index];
                } else if (term->op == IR_COND_BR) {
                    if (term->u.cond_br.true_target == block->id &&
                        param_index < term->u.cond_br.true_args.count) {
                        arg = term->u.cond_br.true_args.items[param_index];
                    } else if (term->u.cond_br.false_target == block->id &&
                               param_index < term->u.cond_br.false_args.count) {
                        arg = term->u.cond_br.false_args.items[param_index];
                    }
                }

                if (arg == IR_VAL_NONE) {
                    return 0u;
                }

                // Skip the loop back-edge step that advances this cursor
                if (arg < f->value_count && !f->values[arg].is_param &&
                    f->values[arg].def_inst && f->values[arg].def_inst->op == IR_PTR_ADD &&
                    f->values[arg].def_inst->ops[0] == cur) {
                    continue;
                }

                if (found_init && init_val != arg) {
                    return 0u;
                }

                init_val = arg;
                found_init = 1;
            }

            if (!found_init) {
                return 0u;
            }

            cur = init_val;
            continue;
        }

        if (!v->def_inst) {
            return 0u;
        }

        if (v->def_inst->op == IR_PTR_ADD) {
            cur = v->def_inst->ops[0];
            continue;
        }

        if (v->def_inst->op == IR_SYM_ADDR && !v->def_inst->u.sym.is_func_adapter &&
            v->def_inst->u.sym.sym && v->def_inst->u.sym.sym->type.array &&
            v->def_inst->addr_space != AS_FAR) {
            return ast_type_width(ic->parser, v->def_inst->u.sym.sym->type);
        }

        return 0u;
    }

    return 0u;
}

static int match_address_tile_with_access(const IselCtx *ic, IrValId ptr, uint32_t access_bytes,
                                          const IrInst *consumer, const IrInst *access, AddrTile *out)
{
    const IrValue *pval = &ic->ir->values[ptr];
    int is_far = (pval->type == IR_PTR24);
    int32_t extra_off = 0;
    int offsets_in_object = 1;
    int peeled_index_wrap = 0;
    IrValId cur = ptr;
    char dp_name[140];
    int dp_far = 0;

    memset(out, 0, sizeof *out);
    out->is_far = is_far;
    out->idx_val = IR_VAL_NONE;

    if (is_far && get_const_far_addr(ic, ptr, &out->const_far_addr)) {
        out->kind = ADDR_TILE_CONST_FAR;
        return 1;
    }

    // Peel constant-offset IR_PTR_ADD chain (near or far within 16-bit non-negative range)
    // Preserve shared negative-offset biased pointers (e.g. q = c - 32) so all uses share one base
    while (cur != IR_VAL_NONE && cur < ic->ir->value_count) {
        const IrValue *v = &ic->ir->values[cur];

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_PTR_ADD &&
            v->def_inst->op_count == 1u &&
            !(v->def_inst->u.ptr_add.imm_offset < 0 && v->use_count >= 2u)) {
            int64_t next_off = (int64_t)extra_off + (int64_t)v->def_inst->u.ptr_add.imm_offset;

            // Keep an already computed wrapping address as the base for a proven field displacement
            if (!is_far && extra_off > 0 && offsets_in_object &&
                !(v->def_inst->u.ptr_add.flags & IR_MEM_NOWRAP) &&
                v->use_count > 1u && consumer && v->def_block != consumer->block_id) {
                break;
            }

            if (next_off >= 0 && next_off <= 0xFFF0) {
                if (!(v->def_inst->u.ptr_add.flags & IR_MEM_NOWRAP)) {
                    offsets_in_object = 0;
                }

                if (v->def_inst->u.ptr_add.flags & IR_MEM_INDEX_WRAP) {
                    peeled_index_wrap = 1;
                }

                extra_off = (int32_t)next_off;
                cur = v->def_inst->ops[0];
                continue;
            }
        }

        break;
    }

    pval = &ic->ir->values[cur];

    // Direct __dpage pointer dereference or constant field offset: (_dp)/[_dp] or (_dp),y/[_dp],y
    // A wide store could overwrite its own DP pointer before the second word is written
    if ((access_bytes <= 2u || (consumer && consumer->op == IR_LOAD)) &&
        (is_far || (extra_off == 0 && access_bytes <= 2u)) &&
        match_dp_ptr_load(ic, cur, consumer, dp_name, sizeof dp_name, &dp_far) &&
        dp_far == is_far && extra_off >= 0 && extra_off + (int32_t)access_bytes <= 0xFFF0) {
        out->is_far = dp_far;
        out->is_zp = 1;
        snprintf(out->sym_name, sizeof out->sym_name, "%s", dp_name);
        out->offset = extra_off;
        out->idx_val = IR_VAL_NONE;
        out->kind = (extra_off == 0 && access_bytes <= 2u) ? ADDR_TILE_DP_IND : ADDR_TILE_DP_IND_Y;
        return 1;
    }

    // Variable-indexed __dpage pointer: (_dp),y or [_dp],y
    if (is_far && (access_bytes <= 2u || (consumer && consumer->op == IR_LOAD)) &&
        !pval->is_param && pval->def_inst &&
        pval->def_inst->op == IR_PTR_ADD && pval->def_inst->op_count == 2u &&
        pval->def_inst->u.ptr_add.imm_offset == 0) {
        const IrInst *pa = pval->def_inst;
        IrValId narrow_idx = pa->ops[1];
        uint32_t scale = pa->u.ptr_add.scale;
        int scale_ok = (scale == 1u || ((scale & (scale - 1u)) == 0u && scale <= 256u) ||
                        is_const_mul16_inlineable(ic, (uint16_t)scale));

        const IrKnown *range = &ic->ir->values[pa->ops[1]].known;
        uint32_t last_offset = (uint32_t)extra_off + (access_bytes > 2u ? access_bytes - 2u : 0u);

        if (scale_ok && (!last_offset || (range->valid &&
            (uint64_t)range->umax * scale + last_offset <= UINT16_MAX)) &&
            match_dp_ptr_load(ic, pa->ops[0], consumer, dp_name, sizeof dp_name, &dp_far) &&
            dp_far == is_far &&
            idx_fits_u16_scaled(ic, pa->ops[1], scale, &narrow_idx)) {
            out->kind = ADDR_TILE_DP_IND_Y;
            out->is_far = dp_far;
            out->is_zp = 1;
            snprintf(out->sym_name, sizeof out->sym_name, "%s", dp_name);
            out->offset = 0;
            out->idx_val = narrow_idx;
            out->index_bias = (uint16_t)extra_off;
            out->scale = scale;
            return 1;
        }
    }

    // Direct local stack slot access: IR_SLOT_ADDR (+ const offset) -> n,s
    if (!is_far && !pval->is_param && pval->def_inst && pval->def_inst->op == IR_SLOT_ADDR) {
        int32_t total = pval->def_inst->u.slot.offset + extra_off;

        if (total >= 0 && total <= 0xFFF0) {
            out->kind = ADDR_TILE_SLOT;
            out->mslot = ic->slot_map[pval->def_inst->u.slot.slot_id];
            out->offset = total;
            return 1;
        }
    }

    if (!is_far && !pval->is_param && pval->def_inst && pval->def_inst->op == IR_VA_START) {
        out->kind = ADDR_TILE_SLOT;
        out->mslot = ic->va_in_slot;
        out->offset = extra_off;
        return 1;
    }

    // Direct symbol access: IR_SYM_ADDR (+ const offset) -> z:_s / a:.loword(_s) / f:_s
    if (!pval->is_param && pval->def_inst && pval->def_inst->op == IR_SYM_ADDR &&
        !pval->def_inst->u.sym.is_func_adapter) {
        const IrInst *sym = pval->def_inst;
        int32_t total = sym->u.sym.offset + extra_off;

        if (total >= 0 && total <= 0xFFF0) {
            out->kind = ADDR_TILE_SYM;

            if (sym->u.sym.sym && sym->u.sym.sym->wram_near && !ic->ir->is_interrupt) {
                out->is_far = 0;
            }

            if (sym->addr_space == AS_DP) {
                uint32_t size = ic->parser && sym->u.sym.sym ?
                                ast_type_width(ic->parser, sym->u.sym.sym->type) : 0u;

                // Only an operand inside the placed symbol is guaranteed to fit one byte
                out->is_zp = (uint8_t)(total == 0 || (uint32_t)total + access_bytes <= size);
            }
            format_ir_sym_name(sym, out->sym_name, sizeof out->sym_name);
            out->offset = total;
            return 1;
        }
    }

    // Indexed symbol array access: IR_PTR_ADD(IR_SYM_ADDR, idx, scale) (+ const offset)
    if ((!ic->parser || !ic->parser->no_indexed_operands) &&
        !pval->is_param && pval->def_inst && pval->def_inst->op == IR_PTR_ADD &&
        pval->def_inst->op_count == 2u) {
        const IrInst *pa = pval->def_inst;
        const IrValue *base_v = &ic->ir->values[pa->ops[0]];
        int widened_symbol = 0;

        // A widened WRAM symbol already has the data bank used by absolute indexed addressing
        if (ic->parser && !ic->ir->is_interrupt && !base_v->is_param && base_v->def_inst &&
            base_v->def_inst->op == IR_NEAR_TO_FAR) {
            const IrValue *near_base = &ic->ir->values[base_v->def_inst->ops[0]];

            if (near_base->addr_space == AS_NEAR && !near_base->is_param &&
                near_base->def_inst && near_base->def_inst->op == IR_SYM_ADDR &&
                near_base->def_inst->u.sym.offset == 0 && near_base->def_inst->u.sym.sym) {
                base_v = near_base;
                widened_symbol = 1;
            }
        }

        if (!base_v->is_param && base_v->def_inst && base_v->def_inst->op == IR_SYM_ADDR &&
            !base_v->def_inst->u.sym.is_func_adapter) {
            const IrInst *sym = base_v->def_inst;
            int specialized_near = widened_symbol || (sym->u.sym.sym &&
                                   sym->u.sym.sym->wram_near && !ic->ir->is_interrupt);
            int64_t total = (int64_t)sym->u.sym.offset + (int64_t)pa->u.ptr_add.imm_offset +
                            (int64_t)extra_off;
            uint32_t scale = pa->u.ptr_add.scale;
            int scale_ok = (scale == 1u || ((scale & (scale - 1u)) == 0u && scale <= 256u) ||
                            is_const_mul16_inlineable(ic, (uint16_t)scale));
            int off_ok = (total >= 0 && total + (int64_t)access_bytes <= 0xFFFE);

            int mirror_index = 0;
            int shared_scaled = !is_far && scale > 1u && pval->use_count >= 2u;
            // The loop guard bounds the element itself, not any offset added on top of it
            int in_object = (pa->u.ptr_add.flags & IR_MEM_IN_OBJECT) != 0u && extra_off == 0;
            int object_bound = 0; // The access itself proves the address stays in the object
            IrValId object_idx = pa->ops[1];

            if (!is_far && !in_object && extra_off == 0 && total == 0 &&
                access && access->u.mem.declared_array_element &&
                !(access->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                sym->u.sym.sym && sym->u.sym.sym->type.array && scale >= access_bytes &&
                access_bytes <= access->u.mem.access_bytes) {
                IrValId narrow_idx = pa->ops[1];

                in_object = idx_fits_u16_scaled(ic, pa->ops[1], scale, &narrow_idx);
            }

            // Only C pointer arithmetic may move into the operand, not a constant taken out of
            // an index sum such as (uint16_t)(k + 1000) that wraps at 64K
            int exact_offsets = (pa->u.ptr_add.flags & IR_MEM_INDEX_WRAP) == 0u;

            if (!is_far && total < 0 && scale == 1u && sym->addr_space == AS_NEAR &&
                ic->parser && sym->u.sym.sym && base_v->known.valid &&
                (int64_t)base_v->known.umin + total >= 0) {
                const IrKnown *index = &ic->ir->values[pa->ops[1]].known;
                uint32_t size = ast_type_width(ic->parser, sym->u.sym.sym->type);

                // A bounded countdown can address a[i - 1] without making a new pointer
                if (index->valid && (int64_t)index->umin + total >= 0 &&
                    (int64_t)index->umax + total + access_bytes <= size) {
                    off_ok = in_object = 1;
                }
            }

            if (!is_far && !in_object &&
                sym_access_stays_in_object(ic, sym, pa->ops[1], total, exact_offsets, access_bytes,
                                           access, &object_idx)) {
                in_object = 1;
                object_bound = 1;

                // A step back from the symbol is proved by the same object bound
                if (total < 0) {
                    off_ok = 1;
                }
            }

            if (widened_symbol && total + access_bytes >
                ast_type_width(ic->parser, sym->u.sym.sym->type)) {
                off_ok = 0;
            }

            if (!is_far && off_ok && !in_object) {
                const IrKnown *range = &ic->ir->values[pa->ops[1]].known;
                uint32_t size = ic->parser && sym->u.sym.sym ?
                                ast_type_width(ic->parser, sym->u.sym.sym->type) : 0u;
                uint64_t upper = range->valid ? range->umax : UINT32_MAX;
                uint64_t fixed = (uint32_t)total + access_bytes;
                uint64_t end = fixed + upper * scale;

                // A dominating index check can keep this access inside the declared array
                if (end > size && consumer && range->valid && ic->parser &&
                    !ic->parser->no_known_values && ir_type_bytes(ic->ir->values[pa->ops[1]].type) <= 2u) {
                    upper = unsigned_max_at(ic, pa->ops[1], consumer->block_id);
                    end = fixed + upper * scale;
                }

                // A DP symbol can be placed as high as $ff. Check where its index can reach
                if (sym->addr_space == AS_DP && range->valid) {
                    uint32_t max_base = size && size < 256u ? 256u - size : 255u;

                    mirror_index = (total == 0 || (uint32_t)total + access_bytes <= size) &&
                                   max_base + end <= 0x2000u;
                    off_ok = max_base + end <= 65536u;
                } else if (!range->valid || end > size) {
                    const IrKnown *base = &base_v->known;
                    int64_t displacement = (int64_t)pa->u.ptr_add.imm_offset + extra_off;

                    // Low RAM plus a bounded index may reach ordinary WRAM in the same data bank
                    off_ok = sym->addr_space == AS_LORAM && !ic->ir->is_interrupt &&
                             scale <= UINT16_MAX && range->valid && base->valid &&
                             (int64_t)base->umin + displacement >= 0 &&
                             (int64_t)base->umax + displacement + (int64_t)upper * scale +
                             access_bytes <= 65536;
                }
            }

            // Keep a complete pointer when another use needs the full address
            // A handler needs every operand off a known object; elsewhere computing the full pointer
            // once keeps A free for the values stored through it
            if (shared_scaled && !shared_local_address_pair(pval) &&
                !(ic->ir->is_interrupt && shared_entry_fields(ic->ir, pval))) {
                off_ok = 0;
            }

            if (off_ok && scale_ok && scale <= 65535u) {
                IrValId narrow_idx = object_bound ? object_idx : pa->ops[1];
                int u16_ok = !object_bound && idx_fits_u16_scaled(ic, pa->ops[1], scale, &narrow_idx);
                // An in-object element offset is below the object size, so it fits in 16 bits
                int fits = object_bound || (in_object && scale == 1u) || u16_ok;

                if (!is_far || fits ||
                    sym_is_u16_bounded_array(ic, sym, pa->ops[1], &narrow_idx)) {
                    out->kind = ADDR_TILE_SYM_IDX;

                    if (specialized_near) {
                        out->is_far = 0;
                    }

                    out->is_zp = (uint8_t)(mirror_index && (!ic->parser || !ic->parser->no_indexed_dpage));
                    format_ir_sym_name(sym, out->sym_name, sizeof out->sym_name);
                    out->offset = (int32_t)total;
                    // An index from inside the array can go backward. Add its origin before indexing
                    if (!fits && sym->u.sym.offset > 0) {
                        out->index_bias = (uint16_t)sym->u.sym.offset;
                        out->offset -= sym->u.sym.offset;
                    }

                    // Far member accesses also share a scaled index within one MIR block
                    out->shared_index_ptr = shared_scaled ||
                        (is_far && scale > 1u && pval->use_count >= 2u) ? cur : IR_VAL_NONE;
                    // Independent far tables can use the same scaled offset in X
                    out->share_scaled_value = (uint8_t)(out->is_far && scale > 1u &&
                        (scale & (scale - 1u)) == 0u &&
                        (ic->ir->values[pa->ops[1]].use_count >= 2u ||
                         ic->ir->values[narrow_idx].use_count >= 2u));
                    out->idx_val = narrow_idx;
                    out->scale = scale;

                    // A loop-shared index can live in Y so it does not fight over X
                    if ((pa->u.ptr_add.flags & IR_MEM_PREFER_Y) && !out->is_far && !out->is_zp &&
                        scale == 1u && !out->index_bias && !out->shared_index_ptr && access_bytes <= 2u) {
                        out->prefer_y = 1u;
                    }

                    // A one-off table lookup inside a cursor loop takes Y instead of the cursor's X
                    if (!out->is_far && !out->is_zp && !out->index_bias && !out->shared_index_ptr &&
                        !out->share_scaled_value && access_bytes <= 2u && (scale & (scale - 1u)) == 0u &&
                        transient_loop_index(ic, pa->ops[1], consumer, scale > 1u)) {
                        out->prefer_y = 1u;
                    }

                    return 1;
                }
            }
        }
    }

    // General near pointer (+ constant offset) -> a:$off,x
    if (!is_far && extra_off >= 0 && extra_off <= 0xFFF0) {
        int offsets_fit = offsets_in_object;

        // A guard on the base can also prove the indexed access stays in its bank
        if (!offsets_fit && extra_off > 0 && consumer &&
            (!ic->parser || !ic->parser->no_known_values)) {
            uint64_t upper = unsigned_max_at(ic, cur, consumer->block_id);

            offsets_fit = upper + (uint32_t)extra_off + access_bytes <= 65536u;
        }

        // A prior dereference of the base in the same or a dominating block proves both accesses stay in bank $7E
        if (!offsets_fit && extra_off > 0 && consumer && access &&
            !(access->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
            near_ptr_only_mem_uses(ic->ir, consumer, ptr)) {
            if (!peeled_index_wrap) {
                offsets_fit = near_ptr_dereferenced_before(ic->ir, consumer, cur, 0);
            } else if (access->u.mem.declared_array_element &&
                       near_ptr_dereferenced_before(ic->ir, consumer, cur, 1)) {
                uint32_t obj_size = near_ptr_declared_array_size(ic, cur);

                offsets_fit = obj_size > 0u &&
                              (uint64_t)obj_size + (uint32_t)extra_off <= 65536u;
            }
        }

        out->kind = ADDR_TILE_NEAR_PTR;
        // Absolute indexed addressing carries into the next bank, unlike near pointer addition
        out->base_val = offsets_fit ? cur : ptr;
        out->offset = offsets_fit ? extra_off : 0;

        if (access_bytes <= 2u &&
            ((ic->ir->values[ptr].def_inst &&
              ic->ir->values[ptr].def_inst->op == IR_PTR_ADD &&
              (ic->ir->values[ptr].def_inst->u.ptr_add.flags & IR_MEM_PREFER_Y)) ||
             (access && (access->u.mem.flags & IR_MEM_PREFER_Y)))) {
            out->prefer_y = 1u;
        }

        // A pointer made in a cursor loop for one access takes Y instead of the cursor's X
        if (access_bytes <= 2u && out->base_val == cur && transient_loop_index(ic, cur, consumer, 0)) {
            out->prefer_y = 1u;
        }

        if (out->offset + (int32_t)access_bytes <= 256 &&
            !out->prefer_y &&
            (!ic->parser || !ic->parser->no_indexed_dpage) &&
            consumer && (consumer->op == IR_LOAD || consumer->op == IR_STORE) &&
            consumer->ops[0] == ptr && !(consumer->u.mem.flags & (IR_MEM_MMIO | IR_MEM_VOLATILE))) {
            const IrKnown *range = &ic->ir->values[out->base_val].known;
            int mirrored = range->valid &&
                           (uint64_t)range->umax + (uint32_t)out->offset + access_bytes <= 0x2000u;

            out->is_zp = (uint8_t)(mirrored || (consumer->u.mem.flags & IR_MEM_LOW_WRAM));
        }

        return 1;
    }

    return 0;
}

static int match_address_tile_at(const IselCtx *ic, IrValId ptr, uint32_t access_bytes,
                                 const IrInst *consumer, AddrTile *out)
{
    const IrInst *access = NULL;

    if (consumer && (consumer->op == IR_LOAD || consumer->op == IR_STORE) &&
        consumer->ops[0] == ptr) {
        access = consumer;
    }

    return match_address_tile_with_access(ic, ptr, access_bytes, consumer, access, out);
}

static int match_load_address_tile(const IselCtx *ic, const IrInst *load, uint32_t access_bytes,
                                   const IrInst *consumer, AddrTile *out)
{
    return match_address_tile_with_access(ic, load->ops[0], access_bytes, consumer, load, out);
}

static int match_address_tile(const IselCtx *ic, IrValId ptr, uint32_t access_bytes,
                              AddrTile *out)
{
    return match_address_tile_at(ic, ptr, access_bytes, ic->cur_ir_inst, out);
}

static void emit_load_word_x(IselCtx *ic, IrValId vid)
{
    uint16_t imm = 0;
    uint32_t psid = 0;
    MirOpnd sym_op;

    if (get_const_word(ic, vid, 0, &imm)) {
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm((int32_t)imm));
        return;
    }

    if (get_sym_imm_opnd(ic, vid, 0, &sym_op)) {
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, sym_op);
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_stack(psid, 0));
        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
        return;
    }

    // Rematerialize folded near sym_addr + idx pointer on cold uses
    if (ic->folded && vid < ic->ir->value_count && ic->folded[vid]) {
        const IrValue *v = &ic->ir->values[vid];
        MirOpnd base_sym;

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_PTR_ADD &&
            v->def_inst->type == IR_PTR16 && v->def_inst->op_count == 2u &&
            v->def_inst->u.ptr_add.scale == 1u && v->def_inst->u.ptr_add.imm_offset == 0 &&
            get_sym_imm_opnd(ic, v->def_inst->ops[0], 0, &base_sym)) {
            emit_load_word_a(ic, v->def_inst->ops[1], 0);
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, base_sym);
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            return;
        }
    }

    mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_X), mop_vreg(vreg_w(ic, vid, 0)), MW_A16);
}

static void emit_load_word_y(IselCtx *ic, IrValId vid)
{
    uint16_t imm = 0;
    uint32_t psid = 0;
    MirOpnd sym_op;

    if (get_const_word(ic, vid, 0, &imm)) {
        mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm((int32_t)imm));
        return;
    }

    if (get_sym_imm_opnd(ic, vid, 0, &sym_op)) {
        mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, sym_op);
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_stack(psid, 0));
        mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_A16, mop_none());
        return;
    }

    // Rematerialize folded near sym_addr + idx pointer on cold uses
    if (ic->folded && vid < ic->ir->value_count && ic->folded[vid]) {
        const IrValue *v = &ic->ir->values[vid];
        MirOpnd base_sym;

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_PTR_ADD &&
            v->def_inst->type == IR_PTR16 && v->def_inst->op_count == 2u &&
            v->def_inst->u.ptr_add.scale == 1u && v->def_inst->u.ptr_add.imm_offset == 0 &&
            get_sym_imm_opnd(ic, v->def_inst->ops[0], 0, &base_sym)) {
            emit_load_word_a(ic, v->def_inst->ops[1], 0);
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, base_sym);
            mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_A16, mop_none());
            return;
        }
    }

    mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_Y), mop_vreg(vreg_w(ic, vid, 0)), MW_A16);
}

// A folded ROM pointer's low-word home can keep its scaled index across MIR branches
static int retains_rom_index(const IselCtx *ic, const AddrTile *tile)
{
    int multi_shift = tile->scale >= 4u && tile->shared_index_ptr &&
                      ic->ir->values[tile->shared_index_ptr].use_count >= 2u;

    return tile->shared_index_ptr && tile->is_far && !tile->index_bias &&
           ((tile->scale & (tile->scale - 1u)) != 0u || multi_shift) &&
           ic->ir->values[tile->shared_index_ptr].addr_space == AS_ROM &&
           ic->folded[tile->shared_index_ptr];
}

static void emit_tile_setup_x(IselCtx *ic, const AddrTile *tile)
{
    int use_y = tile->kind == ADDR_TILE_DP_IND_Y && tile->idx_val != IR_VAL_NONE;
    int share_scaled = tile->shared_index_ptr || tile->share_scaled_value;
    MirBlock *index_header = NULL;

    if (tile->kind == ADDR_TILE_NEAR_PTR) {
        if (tile->prefer_y) {
            emit_load_word_y(ic, tile->base_val);
        } else {
            emit_load_word_x(ic, tile->base_val);
        }

        return;
    }

    if (tile->kind != ADDR_TILE_SYM_IDX && !use_y) {
        return;
    }

    if (tile->scale == 1u && !tile->index_bias) {
        if (use_y || tile->prefer_y) {
            emit_load_word_y(ic, tile->idx_val);
        } else {
            emit_load_word_x(ic, tile->idx_val);
        }

        return;
    }

    if (retains_rom_index(ic, tile)) {
        emit_load_word_x(ic, tile->shared_index_ptr);
        return;
    }

    // The loop header computes this parameter's scaled offset before either guard
    if (tile->reuse_header_index && ic->ir->values[tile->idx_val].is_param) {
        index_header = ic->block_map[ic->ir->values[tile->idx_val].def_block];
    }

    if (share_scaled && ic->scaled_index_block &&
        (ic->scaled_index_block == ic->cur || ic->scaled_index_block == index_header) &&
        ic->scaled_index_value == tile->idx_val && ic->scaled_index_scale == tile->scale &&
        ic->scaled_index_bias == tile->index_bias) {
        mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_X), mop_vreg(ic->scaled_index_vreg), MW_A16);
        return;
    }

    emit_load_word_a(ic, tile->idx_val, 0);
    emit_mul16_a_by_const(ic, (uint16_t)tile->scale, IR_VAL_NONE);

    if (tile->index_bias) {
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(tile->index_bias));
    }

    // Repeated accesses can reuse the byte index even if X is needed between them
    if (share_scaled) {
        ic->scaled_index_block = ic->cur;
        ic->scaled_index_value = tile->idx_val;
        ic->scaled_index_scale = (uint16_t)tile->scale;
        ic->scaled_index_bias = tile->index_bias;
        ic->scaled_index_vreg = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
        emit_store_a_vreg(ic, ic->scaled_index_vreg);
        mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_X), mop_vreg(ic->scaled_index_vreg), MW_A16);
        return;
    }

    mir_emit(ic->mf, ic->cur, use_y || tile->prefer_y ? M65_TAY : M65_TAX, AM_IMP, MW_A16, mop_none());
}

static MirInst *emit_tile_mem_op(IselCtx *ic, MirOp op, MirWidthReq wreq,
                                 const AddrTile *tile, int32_t word_off, int is_vol)
{
    MirInst *m = NULL;

    switch (tile->kind) {
    case ADDR_TILE_CONST_FAR:
        m = mir_emit(ic->mf, ic->cur, op, AM_LONG, wreq,
                     mop_imm((int32_t)((tile->const_far_addr + (uint32_t)word_off) & 0xFFFFFFu)));
        break;
    case ADDR_TILE_SLOT:
        m = mir_emit(ic->mf, ic->cur, op, AM_STACK, wreq,
                     mop_stack(tile->mslot, tile->offset + word_off));
        break;
    case ADDR_TILE_SYM: {
        MirMode mode = tile->is_far ? AM_LONG : (tile->is_zp ? AM_DP : AM_ABS);

        m = mir_emit(ic->mf, ic->cur, op, mode, wreq,
                     mop_sym(tile->sym_name, tile->offset + word_off,
                             tile->is_zp, (uint8_t)tile->is_far));
        break;
    }
    case ADDR_TILE_SYM_IDX: {
        MirMode mode = tile->is_far ? AM_LONG_X : (tile->is_zp ? AM_DP_X : AM_ABS_X);

        // Ops with no absolute Y form copy the index into X first
        if (tile->prefer_y) {
            mode = AM_ABS_Y;

            if (!mir_op_mode_valid(op, AM_ABS_Y)) {
                mir_emit(ic->mf, ic->cur, M65_TYX, AM_IMP, MW_ANY, mop_none());
                mode = AM_ABS_X;
            }
        }

        m = mir_emit(ic->mf, ic->cur, op, mode, wreq,
                     mop_sym(tile->sym_name, tile->offset + word_off,
                             tile->is_zp, (uint8_t)tile->is_far));
        break;
    }
    case ADDR_TILE_NEAR_PTR: {
        char off_str[16];
        MirMode mode = tile->is_zp ? AM_DP_X : AM_ABS_X;

        if (tile->prefer_y) {
            mode = AM_ABS_Y;

            if (!mir_op_mode_valid(op, AM_ABS_Y)) {
                mir_emit(ic->mf, ic->cur, M65_TYX, AM_IMP, MW_ANY, mop_none());
                mode = AM_ABS_X;
            }
        }

        snprintf(off_str, sizeof off_str, "$%04X", (unsigned)(tile->offset + word_off));
        m = mir_emit(ic->mf, ic->cur, op, mode, wreq,
                     mop_sym(off_str, 0, tile->is_zp, 0));
        break;
    }
    case ADDR_TILE_DP_IND: {
        MirMode mode = tile->is_far ? AM_IND_LONG : AM_IND_DP;

        m = mir_emit(ic->mf, ic->cur, op, mode, wreq, mop_sym(tile->sym_name, 0, 1, 0));
        break;
    }
    case ADDR_TILE_DP_IND_Y: {
        if (tile->idx_val == IR_VAL_NONE) {
            int32_t off = tile->offset + word_off;

            if (off == 0) {
                MirMode mode = tile->is_far ? AM_IND_LONG : AM_IND_DP;

                m = mir_emit(ic->mf, ic->cur, op, mode, wreq, mop_sym(tile->sym_name, 0, 1, 0));
            } else {
                MirMode mode = tile->is_far ? AM_IND_LONG_Y : AM_IND_DP_Y;

                mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm(off));
                m = mir_emit(ic->mf, ic->cur, op, mode, wreq, mop_sym(tile->sym_name, 0, 1, 0));
            }
        } else {
            MirMode mode = tile->is_far ? AM_IND_LONG_Y : AM_IND_DP_Y;

            // Wide transfers visit consecutive words. The matcher proved Y can reach the last one
            if (word_off) {
                mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
                mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
            }

            m = mir_emit(ic->mf, ic->cur, op, mode, wreq, mop_sym(tile->sym_name, 0, 1, 0));
        }

        break;
    }
    default:
        break;
    }

    if (m) {
        m->is_volatile = (uint8_t)is_vol;
    }

    return m;
}

// Offset -1 starts one byte before the requested byte, putting it in the high half
static void emit_byte_as_word(IselCtx *ic, const AddrTile *tile, int32_t offset)
{
    MirInst *load = emit_tile_mem_op(ic, M65_LDA, MW_A16, tile, offset, 0);

    load->src.ignored_read_byte = offset < 0 ? MIR_IGNORE_LOW : MIR_IGNORE_HIGH;
}

static int emit_inline_small_memcpy(IselCtx *ic, IrValId dst, IrValId src, uint32_t size)
{
    AddrTile dtile, stile;
    uint32_t off = 0;

    if (!match_address_tile(ic, dst, size, &dtile) ||
        !match_address_tile(ic, src, size, &stile) ||
        (dtile.kind != ADDR_TILE_SLOT && dtile.kind != ADDR_TILE_SYM) ||
        (stile.kind != ADDR_TILE_SLOT && stile.kind != ADDR_TILE_SYM)) {
        return 0;
    }

    while (off < size) {
        uint32_t w = (off + 2u <= size) ? 2u : 1u;

        emit_tile_mem_op(ic, M65_LDA, w == 1u ? MW_A8 : MW_A16, &stile, (int32_t)off, 0);
        emit_tile_mem_op(ic, M65_STA, w == 1u ? MW_A8 : MW_A16, &dtile, (int32_t)off, 0);
        off += w;
    }

    return 1;
}

// Push small arguments a word at a time and move larger fixed objects into reserved stack space
// Peel a store address back to its slot or symbol base and byte offset
static const IrInst *store_base(const IselCtx *ic, IrValId pv, int32_t *off)
{
    const IrInst *pd = (pv < ic->ir->value_count && !ic->ir->values[pv].is_param)
                           ? ic->ir->values[pv].def_inst
                           : NULL;

    *off = 0;

    while (pd && pd->op == IR_PTR_ADD && pd->op_count == 1u) {
        *off += pd->u.ptr_add.imm_offset;
        pv = pd->ops[0];
        pd = (pv < ic->ir->value_count && !ic->ir->values[pv].is_param)
                 ? ic->ir->values[pv].def_inst
                 : NULL;
    }

    return pd;
}

static int same_store_base(const IrInst *a, const IrInst *b)
{
    if (a->op != b->op) {
        return 0;
    }

    if (a->op == IR_SLOT_ADDR) {
        return a->u.slot.slot_id == b->u.slot.slot_id;
    }

    return a->op == IR_SYM_ADDR && a->u.sym.sym == b->u.sym.sym && !b->u.sym.str;
}

// Find constant words stored into [start, start + size) of the pushed object earlier in this block
static void collect_stored_push_words(const IselCtx *ic, const IrInst *call_inst, const IrInst *source,
                                      int32_t start, uint32_t size, uint16_t *words, uint8_t *have)
{
    for (const IrInst *scan = call_inst->prev; scan; scan = scan->prev) {
        if (scan->op == IR_STORE) {
            int32_t off;
            const IrInst *pd = store_base(ic, scan->ops[0], &off);
            uint32_t bytes = scan->u.mem.access_bytes ? scan->u.mem.access_bytes
                                                      : ir_type_bytes(ic->ir->values[scan->ops[1]].type);

            if (!pd || (pd->op != IR_SLOT_ADDR && pd->op != IR_SYM_ADDR)) {
                return;
            }

            if (!same_store_base(pd, source)) {
                continue;
            }

            off += pd->op == IR_SLOT_ADDR ? pd->u.slot.offset : pd->u.sym.offset;
            off -= start;

            // A store wholly outside the pushed bytes cannot change them
            if (off >= (int32_t)size || off + (int32_t)bytes <= 0) {
                continue;
            }

            {
                uint16_t imm = 0;

                if ((scan->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) || bytes != 2u ||
                    off < 0 || (off & 1) || !get_const_word(ic, scan->ops[1], 0, &imm)) {
                    return;
                }

                // The latest store to a word wins, so keep only the first one met going backward
                if (!have[off / 2]) {
                    words[off / 2] = imm;
                    have[off / 2] = 1;
                }
            }
        } else if (scan->op == IR_CALL || scan->op == IR_MEMCPY || scan->op == IR_MEMSET ||
                   scan->op == IR_INLINE_ASM || scan->op == IR_BITFIELD_SET ||
                   scan->op == IR_SLOT_STORE) {
            return;
        }
    }
}

static int emit_fixed_aggregate_push(IselCtx *ic, const IrInst *call_inst, IrValId ptr, uint32_t size)
{
    const IrInst *source = ic->ir->values[ptr].def_inst;
    AddrTile tile;
    uint32_t available;

    if (!size || size > STACK_BYTES || (ic->parser && ic->parser->no_copy_selection) ||
        !match_address_tile(ic, ptr, size, &tile)) {
        return 0;
    }

    if (tile.kind == ADDR_TILE_NEAR_PTR && size <= 12u && !ic->mf->is_interrupt) {
        emit_tile_setup_x(ic, &tile);
    } else {
        if (source && source->op == IR_SLOT_ADDR && tile.kind == ADDR_TILE_SLOT &&
            !ic->ir->slots[source->u.slot.slot_id].is_volatile) {
            available = ic->ir->slots[source->u.slot.slot_id].size;
        } else if (source && source->op == IR_SYM_ADDR && tile.kind == ADDR_TILE_SYM &&
                   ic->parser && source->u.sym.sym && !ast_volatile_type(source->u.sym.sym->type)) {
            available = ast_type_width(ic->parser, source->u.sym.sym->type);
        } else {
            return 0;
        }

        if (tile.offset < 0 || (uint64_t)tile.offset + size > available) {
            return 0;
        }
    }

    // Words just stored as constants into a local or named aggregate can be pushed with PEA
    uint16_t words[6] = {0};
    uint8_t have[6] = {0};
    int base_is_slot = source && source->op == IR_SLOT_ADDR && tile.kind == ADDR_TILE_SLOT &&
                       !ic->ir->slots[source->u.slot.slot_id].is_volatile &&
                       !ic->ir->slots[source->u.slot.slot_id].is_param;
    int base_is_sym = source && source->op == IR_SYM_ADDR && tile.kind == ADDR_TILE_SYM &&
                      source->u.sym.sym && !source->u.sym.str;

    if (call_inst && size <= 12u && (base_is_slot || base_is_sym)) {
        collect_stored_push_words(ic, call_inst, source, tile.offset, size, words, have);
    }

    if (size > 12u) {
        uint32_t reserve = (size + 1u) & ~1u;
        MirInst *adjust, *move;

        if (ic->ir->values[ptr].type != IR_PTR16) {
            return 0;
        }

        // Reserve the argument first so an interrupt can use the stack below it during MVN
        emit_load_word_x(ic, ptr);
        mir_emit(ic->mf, ic->cur, M65_TSC, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm((int32_t)reserve));
        adjust = mir_emit(ic->mf, ic->cur, M65_TCS, AM_IMP, MW_A16, mop_none());
        adjust->stack_delta = -(int16_t)reserve;
        mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PHB, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm((int32_t)size - 1));
        move = mir_emit(ic->mf, ic->cur, MP_MVN, AM_IMP, MW_A16, mop_none());
        move->text = "#$7E";
        move->text2 = "#$00";
        mir_emit(ic->mf, ic->cur, M65_PLB, AM_IMP, MW_ANY, mop_none());
        return 1;
    }

    for (uint32_t end = size; end > 0;) {
        uint32_t width = (end & 1u) ? 1u : 2u;

        end -= width;

        if (width == 2u && size <= 12u && have[end / 2u]) {
            mir_emit(ic->mf, ic->cur, M65_PEA, AM_IMM, MW_ANY, mop_imm((int32_t)words[end / 2u]));
            continue;
        }

        emit_tile_mem_op(ic, M65_LDA, width == 1u ? MW_A8 : MW_A16, &tile, (int32_t)end, 0);

        if (width == 1u) {
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
        }

        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
    }

    return 1;
}

static int emit_fixed_middle_word(IselCtx *ic, IrValId source)
{
    const IrValue *value;
    AddrTile tile;

    source = unwrap_bitcast(ic, source);
    value = &ic->ir->values[source];

    if (!ic->folded[source] || !value->def_inst || value->def_inst->op != IR_LOAD ||
        !match_load_address_tile(ic, value->def_inst, 4u, ic->cur_ir_inst, &tile) ||
        (tile.kind != ADDR_TILE_SYM && tile.kind != ADDR_TILE_SLOT && tile.kind != ADDR_TILE_CONST_FAR)) {
        return 0;
    }

    emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, 1, 0);
    return 1;
}

static int match_indexed_long_shift(const IselCtx *ic, const IrInst *shift, AddrTile *tile)
{
    const IrValue *value;
    const IrInst *load;
    uint16_t count;

    if (shift->op != IR_SHL || ir_type_bytes(shift->type) != 4u ||
        !get_const_word(ic, shift->ops[1], 0, &count) || count != 1u) {
        return 0;
    }

    value = &ic->ir->values[shift->ops[0]];
    load = value->def_inst;
    return value->use_count == 1u && load && load->op == IR_LOAD &&
           load->u.mem.access_bytes == 4u && !(load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
           ic->ir->values[load->ops[0]].type == IR_PTR16 && no_mem_clobber_between(load, shift) &&
           match_load_address_tile(ic, load, 4u, shift, tile) &&
           (tile->kind == ADDR_TILE_NEAR_PTR || tile->kind == ADDR_TILE_SYM_IDX);
}

static int emit_indexed_long_shift(IselCtx *ic, const IrInst *shift)
{
    AddrTile tile;
    uint32_t word;

    if (!match_indexed_long_shift(ic, shift, &tile)) {
        return 0;
    }

    emit_tile_setup_x(ic, &tile);

    for (word = 0; word < 2u; ++word) {
        emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, (int32_t)(word * 2u), 0);
        mir_emit(ic->mf, ic->cur, word ? M65_ROL : M65_ASL, AM_ACC, MW_A16, mop_none());
        emit_store_a_word(ic, shift->result, word);
    }

    return 1;
}

static int try_emit_folded_load_op(IselCtx *ic, MirOp mop, IrValId vid, uint32_t word)
{
    const IrValue *v;
    AddrTile tile;
    uint32_t bytes;

    vid = unwrap_bitcast(ic, vid);

    if (!ic->folded || vid == IR_VAL_NONE || vid >= ic->ir->value_count ||
        !ic->folded[vid]) {
        return 0;
    }

    v = &ic->ir->values[vid];

    if (v->is_param || !v->def_inst) {
        return 0;
    }

    if (v->def_inst->op == IR_SLOT_LOAD) {
        const IrInst *load = v->def_inst;
        uint32_t slot = ic->slot_map[load->u.slot.slot_id];

        mir_emit(ic->mf, ic->cur, mop, AM_STACK, MW_A16,
                 mop_stack(slot, load->u.slot.offset + (int32_t)(2u * word)));

        if (ir_type_bytes(v->type) == 1u && !blocks_load_motion(load)) {
            ic->cur->last->src.ignored_read_byte = MIR_IGNORE_HIGH;
        }

        return 1;
    }

    if (v->def_inst->op != IR_LOAD) {
        return 0;
    }

    bytes = ir_type_bytes(v->type) == 4u ? 4u : 2u;

    if (word * 2u < bytes && match_load_address_tile(ic, v->def_inst, bytes, ic->cur_ir_inst, &tile) &&
        tile.kind != ADDR_TILE_SYM_IDX && tile.kind != ADDR_TILE_NEAR_PTR &&
        !(tile.kind == ADDR_TILE_DP_IND_Y && tile.idx_val != IR_VAL_NONE) &&
        (!word || tile.kind == ADDR_TILE_SLOT || tile.kind == ADDR_TILE_SYM || tile.kind == ADDR_TILE_CONST_FAR)) {
        emit_tile_mem_op(ic, mop, MW_A16, &tile, (int32_t)(2u * word), 0);

        if (v->def_inst->u.mem.access_bytes == 1u && !blocks_load_motion(v->def_inst)) {
            ic->cur->last->src.ignored_read_byte = MIR_IGNORE_HIGH;
        }

        return 1;
    }

    return 0;
}

static int try_emit_folded_byte_op(IselCtx *ic, MirOp mop, IrValId vid)
{
    const IrValue *v;
    AddrTile tile;

    vid = unwrap_bitcast(ic, vid);

    if (!ic->folded || vid == IR_VAL_NONE || vid >= ic->ir->value_count || !ic->folded[vid]) {
        return 0;
    }

    v = &ic->ir->values[vid];

    if (v->is_param || !v->def_inst || v->def_inst->op != IR_LOAD) {
        return 0;
    }

    if (match_load_address_tile(ic, v->def_inst, 1u, ic->cur_ir_inst, &tile) &&
        tile.kind != ADDR_TILE_SYM_IDX && tile.kind != ADDR_TILE_NEAR_PTR &&
        !(tile.kind == ADDR_TILE_DP_IND_Y && tile.idx_val != IR_VAL_NONE)) {
        emit_tile_mem_op(ic, mop, MW_A8, &tile, 0, 0);
        return 1;
    }

    return 0;
}

static MirMode tile_mem_mode(const AddrTile *tile)
{
    switch (tile->kind) {
    case ADDR_TILE_CONST_FAR:
        return AM_LONG;
    case ADDR_TILE_SLOT:
        return AM_STACK;
    case ADDR_TILE_SYM:
        return tile->is_far ? AM_LONG : (tile->is_zp ? AM_DP : AM_ABS);
    case ADDR_TILE_SYM_IDX:
        if (tile->prefer_y) {
            return AM_ABS_Y;
        }

        return tile->is_far ? AM_LONG_X : (tile->is_zp ? AM_DP_X : AM_ABS_X);
    case ADDR_TILE_NEAR_PTR:
        return tile->prefer_y ? AM_ABS_Y : (tile->is_zp ? AM_DP_X : AM_ABS_X);
    case ADDR_TILE_DP_IND:
        return tile->is_far ? AM_IND_LONG : AM_IND_DP;
    case ADDR_TILE_DP_IND_Y:
        return tile->is_far ? AM_IND_LONG_Y : AM_IND_DP_Y;
    default:
        return AM_IMP;
    }
}

static const IrInst *far_access_address(const IselCtx *ic, IrValId ptr, uint32_t bytes, IrValId *index)
{
    const IrFunc *f = ic->ir;
    const IrInst *add = f->values[ptr].def_inst;

    *index = IR_VAL_NONE;

    if (f->values[ptr].type != IR_PTR24 || !add || add->op != IR_PTR_ADD ||
        f->values[add->ops[0]].type != IR_PTR24) {
        return NULL;
    }

    if (add->op_count == 1u && add->u.ptr_add.imm_offset > 0 &&
        (uint32_t)add->u.ptr_add.imm_offset + bytes <= 65536u) {
        return add;
    }

    // One indexed access can consume the word before it was promoted to a long
    if (add->op_count == 2u && (!ic->parser || !ic->parser->no_indexed_operands) &&
        bytes <= 2u && add->u.ptr_add.imm_offset >= 0) {
        uint32_t scale = add->u.ptr_add.scale;
        uint32_t imm_off = (uint32_t)add->u.ptr_add.imm_offset;

        if (scale == 1u && imm_off == 0u) {
            const IrValue *value = &f->values[add->ops[1]];
            const IrInst *cast = value->def_inst;

            if (value->type == IR_U16) {
                *index = add->ops[1];
                return add;
            }

            if (cast && ir_type_bytes(cast->type) == 4u &&
                ((cast->op == IR_ZEXT && f->values[cast->ops[0]].type == IR_U16) ||
                 (cast->op == IR_SEXT && f->values[cast->ops[0]].type == IR_I16))) {
                *index = cast->ops[0];
                return add;
            }
        } else if (scale >= 1u && scale <= 16u && (scale & (scale - 1u)) == 0u) {
            IrValId narrow_idx = add->ops[1];

            if (idx_fits_u16_scaled(ic, add->ops[1], scale, &narrow_idx)) {
                const IrKnown *rk = &f->values[narrow_idx].known;

                if (imm_off == 0u ||
                    (rk->valid && (uint64_t)rk->umax * scale + imm_off <= 0xFFFFu)) {
                    *index = narrow_idx;
                    return add;
                }
            }
        }
    }

    return NULL;
}

static const IrInst *far_store_address(const IselCtx *ic, const IrInst *store, uint32_t bytes, IrValId *index)
{
    IrValId value = unwrap_bitcast(ic, store->ops[1]);
    const IrInst *add = ic->ir->values[store->ops[0]].def_inst;

    // Address-use counting runs before RHS folding. Keep promoted store indexes materialized
    // so a later rejection of indexed emission still has a complete pointer
    if (bytes > 2u || (ic->folded && ic->folded[value]) ||
        (add && add->op == IR_PTR_ADD && add->op_count == 2u &&
         ic->ir->values[add->ops[1]].type != IR_U16)) {
        *index = IR_VAL_NONE;
        return NULL;
    }

    return far_access_address(ic, store->ops[0], bytes, index);
}

static void emit_far_word_index(IselCtx *ic, IrValId index, uint32_t scale, uint32_t imm_offset)
{
    if (scale == 1u && imm_offset == 0u) {
        emit_load_word_y(ic, index);

        if (ic->ir->values[index].type == IR_I16) {
            MirBlock *ready = mir_func_add_block(ic->mf, "signed_far_index");

            // Y adds an unsigned word, so a negative index starts one bank earlier
            mir_emit(ic->mf, ic->cur, M65_CPY, AM_IMM, MW_ANY, mop_imm(0x8000));
            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(ready->id));
            mir_emit(ic->mf, ic->cur, M65_DEC, AM_DP, MW_A16, mop_dp(0x04));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(ready->id));
            ic->cur = ready;
        }

        return;
    }

    emit_load_word_a(ic, index, 0);

    for (uint32_t s = scale; s > 1u; s >>= 1u) {
        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    }

    if (imm_offset > 0u) {
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)imm_offset));
    }

    mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_A16, mop_none());
}

static void emit_far_word_access(IselCtx *ic, MirOp op, MirWidthReq width, uint32_t offset, int indexed, int is_vol)
{
    MirMode mode = (offset || indexed) ? AM_IND_LONG_Y : AM_IND_LONG;
    MirInst *access = mir_emit(ic->mf, ic->cur, op, mode, width, mop_dp(0x02));

    access->is_volatile = (uint8_t)is_vol;
    access->aux = offset;
    mir_inst_compute_effects(access);
}

// Give two byte cursors separate index registers so each can advance in place
static int second_byte_cursor(const IselCtx *ic, IrValId ptr)
{
    const IrValue *value = &ic->ir->values[ptr];
    const IrBlock *header = ic->ir->blocks[value->def_block];

    if ((ic->parser && ic->parser->no_register_loops) || !value->is_param ||
        !header->loop_depth || header->param_count != 2u || header->params[1] != ptr ||
        ic->ir->values[header->params[0]].type != IR_PTR16) {
        return 0;
    }

    // A store through this cursor already needs X, including during an in-place swap
    for (const IrInst *inst = header->first; inst; inst = inst->next) {
        if (inst->op == IR_STORE && inst->ops[0] == ptr) {
            return 0;
        }
    }

    return 1;
}

// A pointer, or a step from it, that some load reads through
static int pointer_is_read(const IrFunc *f, IrValId pointer)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            const IrInst *def;

            if (inst->op != IR_LOAD) {
                continue;
            }

            def = f->values[inst->ops[0]].is_param ? NULL : f->values[inst->ops[0]].def_inst;

            if (inst->ops[0] == pointer || (def && def->op == IR_PTR_ADD && def->ops[0] == pointer)) {
                return 1;
            }
        }
    }

    return 0;
}

static int prefer_y_for_terminated_word_scan(const IselCtx *ic, const IrInst *read)
{
    IrValId ptr = read->ops[0];
    const IrValue *value = &ic->ir->values[ptr];
    const IrBlock *header = ic->ir->blocks[read->block_id];
    uint32_t cursor_param = header->param_count;

    if ((ic->parser && ic->parser->no_register_loops) || !value->is_param ||
        value->def_block != header->id ||
        !header->loop_depth || header->pred_count != 2u) {
        return 0;
    }

    for (uint32_t i = 0; i < header->param_count; ++i) {
        IrValId param = header->params[i];
        IrType type = ic->ir->values[param].type;

        if (param == ptr) {
            cursor_param = i;
        } else if ((type == IR_PTR16 || type == IR_PTR24) && pointer_is_read(ic->ir, param)) {
            // Another read cursor may want Y more. Output cursors, like a writer's, live in
            // direct page for indirect stores anyway
            return 0;
        }
    }

    if (cursor_param == header->param_count) {
        return 0;
    }

    for (uint32_t i = 0; i < header->pred_count; ++i) {
        const IrBlock *pred = ic->ir->blocks[header->preds[i]];
        const IrInst *branch = pred->last;
        const IrValList *args;
        const IrInst *test;
        const IrInst *step;

        if (!branch || branch->op != IR_COND_BR || pred == header) {
            continue;
        }

        if (branch->u.cond_br.true_target == header->id) {
            args = &branch->u.cond_br.true_args;
        } else if (branch->u.cond_br.false_target == header->id) {
            args = &branch->u.cond_br.false_args;
        } else {
            continue;
        }

        step = ic->ir->values[args->items[cursor_param]].def_inst;
        test = ic->ir->values[branch->ops[0]].def_inst;

        if (!step || step->op != IR_PTR_ADD || step->op_count != 1u ||
            step->ops[0] != ptr || step->u.ptr_add.imm_offset != 2 ||
            !test || test->op != IR_CMP ||
            (test->u.cmp.pred != IR_CMP_EQ && test->u.cmp.pred != IR_CMP_NE)) {
            continue;
        }

        for (unsigned side = 0; side < 2u; ++side) {
            IrValId compared = test->ops[side];
            const IrInst *cast = ic->ir->values[compared].def_inst;

            if (compared == step->result ||
                (cast && cast->op == IR_PTR_TO_INT && cast->ops[0] == step->result)) {
                return 1;
            }
        }
    }

    return 0;
}

// A word scan needs its cursor on the next trip whether it loads or compares the word
static void select_word_scan_cursor(IselCtx *ic, const IrInst *read, AddrTile *tile)
{
    IrValId ptr = read->ops[0];

    if (tile->kind == ADDR_TILE_NEAR_PTR && !tile->is_zp && !tile->offset &&
        tile->base_val == ptr && prefer_y_for_terminated_word_scan(ic, read)) {
        tile->prefer_y = 1u;
        ic->mf->vregs[vreg_w(ic, ptr, 0)].prefer_loop_y = 1u;
    }
}

// A byte the tile reads can be fetched with its neighbour when that neighbour is plain memory
static int byte_tile_reads_as_word(const IselCtx *ic, IrValId ptr, const AddrTile *tile,
                                   IrBlockId load_block)
{
    const IrInst *address = ic->ir->values[ptr].def_inst;

    if ((tile->kind == ADDR_TILE_SYM && !tile->is_zp) || tile->kind == ADDR_TILE_SLOT) {
        return 1;
    }

    if (tile->kind != ADDR_TILE_SYM_IDX || tile->is_zp || tile->is_far) {
        return 0;
    }

    // A shared loop index keeps the element inside its array, so the next byte is ordinary data
    if (address && address->op == IR_PTR_ADD && address->op_count == 2u &&
        (address->u.ptr_add.flags & IR_MEM_IN_OBJECT)) {
        return 1;
    }

    // C also keeps any indexed element inside its named array, so the next byte is that array
    // or the memory just after it, never a hardware register. Volatile reads never get here.
    // Loops are left alone, since their byte work can often stay in 8-bit mode all the way round
    return ic->ir->blocks[load_block]->loop_depth == 0u;
}

static void emit_load_inst(IselCtx *ic, const IrInst *inst)
{
    IrValId ptr = inst->ops[0];
    const IrValue *pval = &ic->ir->values[ptr];
    uint32_t bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes : ir_type_bytes(inst->type);
    int is_vol = (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    int is_far = (pval->type == IR_PTR24);
    int discard = (ic->ir->values[inst->result].use_count == 0u);
    AddrTile tile;

    if (match_address_tile(ic, ptr, bytes, &tile)) {
        if (bytes == 2u) {
            select_word_scan_cursor(ic, inst, &tile);
        }

        // A widened byte from a named object or stack slot can be read as a word and
        // masked, which skips the width switch. The extra byte is ordinary memory
        if (bytes == 1u && !is_vol && !discard &&
            !(ic->byte_only && ic->byte_only[inst->result]) &&
            byte_tile_reads_as_word(ic, ptr, &tile, inst->block_id)) {
            emit_tile_setup_x(ic, &tile);
            emit_byte_as_word(ic, &tile, 0);

            if (inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);
            return;
        }

        if (bytes == 1u) {
            if (tile.kind == ADDR_TILE_NEAR_PTR && !tile.prefer_y && !tile.is_zp && !tile.offset &&
                second_byte_cursor(ic, ptr)) {
                MirInst *load;

                emit_load_word_y(ic, ptr);
                load = mir_emit(ic->mf, ic->cur, M65_LDA, AM_ABS_Y, MW_A8, mop_sym("$0000", 0, 0, 0));
                load->is_volatile = (uint8_t)is_vol;
            } else {
                emit_tile_setup_x(ic, &tile);
                emit_tile_mem_op(ic, M65_LDA, MW_A8, &tile, 0, is_vol);
            }

            if (discard) {
                return;
            }

            if (ic->byte_only && ic->byte_only[inst->result]) {
                emit_store_a_byte(ic, inst->result);
                return;
            }

            if (inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);
            return;
        }

        {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            emit_tile_setup_x(ic, &tile);

            for (w = 0; w < nw; ++w) {
                emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, (int32_t)(w * 2u), is_vol);

                if (!discard) {
                    emit_store_a_word(ic, inst->result, w);
                }
            }
        }

        return;
    }

    // Far indirect load via 24-bit pointer in z:$02..$04 ([__arith_lhs] or [__arith_lhs],y)
    if (is_far) {
        IrValId index;
        const IrInst *address = far_access_address(ic, ptr, bytes, &index);
        IrValId far_base = address ? address->ops[0] : ptr;
        uint32_t far_off = address ? (uint32_t)address->u.ptr_add.imm_offset : 0u;
        int indexed = index != IR_VAL_NONE;

        if (ic->cb && ic->cb->need_arithmetic) {
            ic->cb->need_arithmetic(ic->cb_ctx);
        }

        emit_load_word_a(ic, far_base, 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
        emit_load_word_a(ic, far_base, 1);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));

        if (indexed) {
            emit_far_word_index(ic, index, address->u.ptr_add.scale, far_off);
            far_off = 0u;
        }

        if (bytes == 1u) {
            emit_far_word_access(ic, M65_LDA, MW_A8, far_off, indexed, is_vol);

            if (discard) {
                return;
            }

            if (inst->type != IR_I8 && ic->byte_only && ic->byte_only[inst->result]) {
                emit_store_a_byte(ic, inst->result);
                return;
            }

            if (inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);
            return;
        }

        {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                emit_far_word_access(ic, M65_LDA, MW_A16, far_off + 2u * w, indexed, is_vol);

                if (!discard) {
                    emit_store_a_word(ic, inst->result, w);
                }
            }
        }
    }
}

// Read a folded byte load from a named object or stack slot as a word, leaving the high byte unmasked
static int emit_folded_byte_load_word(IselCtx *ic, IrValId vid)
{
    const IrValue *v = &ic->ir->values[vid];
    AddrTile tile;

    if (!ic->folded || !ic->folded[vid] || v->is_param || !v->def_inst ||
        v->def_inst->op != IR_LOAD ||
        (v->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !match_load_address_tile(ic, v->def_inst, 1u, ic->cur_ir_inst, &tile) ||
        !((tile.kind == ADDR_TILE_SYM && !tile.is_zp) || tile.kind == ADDR_TILE_SLOT)) {
        return 0;
    }

    emit_byte_as_word(ic, &tile, 0);
    return 1;
}

static void emit_load_byte_a8(IselCtx *ic, IrValId vid)
{
    uint16_t imm = 0;
    uint32_t psid = 0;

    vid = unwrap_bitcast(ic, vid);

    if (get_const_word(ic, vid, 0, &imm)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A8, mop_imm((int32_t)(imm & 0xFFu)));
        return;
    }

    if (get_direct_stack_param(ic, vid, &psid)) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A8, mop_stack(psid, 0));
        return;
    }

    // If vid was a folded 1-byte load or trunc, emit its direct M8 load here
    if (ic->folded && ic->folded[vid]) {
        const IrValue *v = &ic->ir->values[vid];

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_TRUNC) {
            IrValId inner = v->def_inst->ops[0];
            const IrValue *iv = &ic->ir->values[inner];
            uint16_t sh = 0;

            // Folded trunc(lshr(v16, 8)): emit lda v16; xba (no and #$00FF; peephole folds to lda dp+1)
            if (ic->folded[inner] && !iv->is_param && iv->def_inst &&
                iv->def_inst->op == IR_LSHR && iv->def_inst->op_count == 2u &&
                ir_type_bytes(iv->type) == 2u &&
                get_const_word(ic, iv->def_inst->ops[1], 0, &sh) && sh == 8u) {
                emit_load_word_a(ic, iv->def_inst->ops[0], 0);
                mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
                return;
            }

            emit_load_byte_a8(ic, inner);
            return;
        }

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_LOAD) {
            AddrTile src_tile;

            if (match_load_address_tile(ic, v->def_inst, 1u, ic->cur_ir_inst, &src_tile)) {
                int is_volatile = (v->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;

                emit_tile_setup_x(ic, &src_tile);
                emit_tile_mem_op(ic, M65_LDA, MW_A8, &src_tile, 0, is_volatile);
                return;
            }
        }
    }

    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A8, mop_vreg(vreg_w(ic, vid, 0)));
}

static int try_emit_folded_store_rhs16(IselCtx *ic, IrValId vid)
{
    IrValId u = unwrap_bitcast(ic, vid);
    const IrValue *v;
    const IrInst *d;

    if (!ic->folded || u == IR_VAL_NONE || u >= ic->ir->value_count || !ic->folded[u]) {
        return 0;
    }

    v = &ic->ir->values[u];

    if (v->is_param || !v->def_inst || ir_type_bytes(v->type) != 2u) {
        return 0;
    }

    d = v->def_inst;

    if (d->op == IR_ADD || d->op == IR_SUB) {
        uint16_t imm = 0;

        if (get_const_word(ic, d->ops[1], 0, &imm)) {
            int32_t delta = (d->op == IR_ADD) ? (int16_t)imm : -(int32_t)(int16_t)imm;

            if (delta == 1 || delta == 2 || delta == -1 || delta == -2) {
                MirOp step_op = (delta > 0) ? M65_INC : M65_DEC;
                int steps = (delta > 0) ? delta : -delta;
                int s;

                emit_load_word_a(ic, d->ops[0], 0);

                for (s = 0; s < steps; ++s) {
                    mir_emit(ic->mf, ic->cur, step_op, AM_ACC, MW_A16, mop_none());
                }

                return 1;
            }
        }

        emit_load_word_a(ic, d->ops[0], 0);
        mir_emit(ic->mf, ic->cur, (d->op == IR_ADD) ? M65_CLC : M65_SEC,
                 AM_IMP, MW_ANY, mop_none());
        emit_alu_word(ic, (d->op == IR_ADD) ? M65_ADC : M65_SBC, d->ops[1], 0);
        return 1;
    }

    if (d->op == IR_AND || d->op == IR_OR || d->op == IR_XOR) {
        MirOp mop = (d->op == IR_AND) ? M65_AND : ((d->op == IR_OR) ? M65_ORA : M65_EOR);

        emit_load_word_a(ic, d->ops[0], 0);
        emit_alu_word(ic, mop, d->ops[1], 0);
        return 1;
    }

    return 0;
}

static IrValId near_index_offset(const IselCtx *ic, const IrInst *ptr, uint16_t *offset)
{
    IrValId index = ptr->ops[1];
    const IrInst *def = ic->ir->values[index].def_inst;
    uint16_t bias;

    *offset += (uint16_t)ptr->u.ptr_add.imm_offset;

    if (def && def->op == IR_ADD && ir_type_bytes(def->type) == 2u &&
        get_const_word(ic, def->ops[1], 0, &bias)) {
        *offset = (uint16_t)(*offset + (uint32_t)bias * ptr->u.ptr_add.scale);
        index = def->ops[0];
    }

    return index;
}

static IrValId near_field_base(const IselCtx *ic, IrValId ptr, uint16_t *offset)
{
    const IrInst *add = ic->ir->values[ptr].def_inst;

    while (add && add->op == IR_PTR_ADD && add->type == IR_PTR16 && add->op_count == 1u) {
        *offset += (uint16_t)add->u.ptr_add.imm_offset;
        ptr = add->ops[0];
        add = ic->ir->values[ptr].def_inst;
    }

    return ptr;
}

static int disjoint_near_indexed_store(const IselCtx *ic, IrValId ptr, const IrInst *store)
{
    IrValId other = store->ops[0];
    uint32_t bytes = store->u.mem.access_bytes;
    uint16_t offset = 0;
    uint16_t other_offset = 0;
    uint16_t distance;

    if (!bytes || (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        ic->ir->values[ptr].type != IR_PTR16 || ic->ir->values[other].type != IR_PTR16 ||
        ic->ir->values[ptr].addr_space != ic->ir->values[other].addr_space) {
        return 0;
    }

    ptr = near_field_base(ic, ptr, &offset);
    other = near_field_base(ic, other, &other_offset);

    if (ptr != other) {
        const IrInst *first = ic->ir->values[ptr].def_inst;
        const IrInst *second = ic->ir->values[other].def_inst;

        if (!first || !second || first->op != IR_PTR_ADD || second->op != IR_PTR_ADD ||
            first->op_count != 2u || second->op_count != 2u || first->ops[0] != second->ops[0] ||
            first->u.ptr_add.scale != second->u.ptr_add.scale ||
            near_index_offset(ic, first, &offset) != near_index_offset(ic, second, &other_offset)) {
            return 0;
        }
    }

    // Both addresses wrap in the same bank. Neither byte range may reach around to the other
    distance = (uint16_t)(other_offset - offset);
    return distance >= 4u && distance <= 65536u - bytes;
}


static int match_long_shift_store(const IselCtx *ic, const IrInst *store, const AddrTile *tile)
{
    const IrValue *value = &ic->ir->values[store->ops[1]];
    const IrInst *shift = value->def_inst;
    const IrInst *load;
    const IrInst *boundary;
    const IrInst *inst;
    AddrTile source;

    if (!shift || value->use_count != 1u || store->u.mem.access_bytes != 4u ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !mir_op_mode_valid(M65_ASL, tile_mem_mode(tile)) ||
        !match_indexed_long_shift(ic, shift, &source)) {
        return 0;
    }

    load = ic->ir->values[shift->ops[0]].def_inst;

    if (load->ops[0] != store->ops[0]) {
        return 0;
    }

    boundary = load;

    for (inst = load->next; inst && inst != store; inst = inst->next) {
        if (inst->op == IR_STORE) {
            if (!disjoint_near_indexed_store(ic, load->ops[0], inst) ||
                !no_mem_clobber_between(boundary, inst)) {
                return 0;
            }

            boundary = inst;
        }
    }

    return inst == store && no_mem_clobber_between(boundary, store);
}

static const IrInst *match_long_step_store(const IselCtx *ic, const IrInst *store,
                                           const AddrTile *tile, uint16_t *step)
{
    const IrValue *value = &ic->ir->values[store->ops[1]];
    const IrInst *update = value->def_inst;
    const IrValue *input;
    const IrInst *load;
    uint16_t high;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        tile->kind != ADDR_TILE_SYM || tile->is_far ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !update || value->use_count != 1u || !ir_type_is_int(update->type) ||
        ir_type_bytes(update->type) != 4u || (update->op != IR_ADD && update->op != IR_SUB) ||
        !get_const_word(ic, update->ops[1], 0, step) || !*step ||
        !get_const_word(ic, update->ops[1], 1, &high) || high) {
        return NULL;
    }

    input = &ic->ir->values[update->ops[0]];
    load = input->def_inst;

    // The old value may have other uses: it stays in registers while memory is updated in place
    if (!load || input->is_param || load->op != IR_LOAD ||
        load->u.mem.access_bytes != 4u || load->ops[0] != store->ops[0] ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !no_mem_clobber_between(load, store)) {
        return NULL;
    }

    return load;
}

static int pointer_update_step(const IselCtx *ic, const IrInst *store, const AddrTile *tile)
{
    const IrValue *value = &ic->ir->values[store->ops[1]];
    const IrInst *add = value->def_inst;
    const IrInst *load;

    if ((store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !mir_op_mode_valid(M65_INC, tile_mem_mode(tile)) ||
        !add || add->op != IR_PTR_ADD || add->type != IR_PTR16 || add->op_count != 1u ||
        value->use_count != 1u ||
        (add->u.ptr_add.imm_offset != 1 && add->u.ptr_add.imm_offset != -1)) {
        return 0;
    }

    load = ic->ir->values[add->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->ops[0] != store->ops[0] ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !no_mem_clobber_between(load, store)) {
        return 0;
    }

    return add->u.ptr_add.imm_offset;
}

// A named object and a stack slot cannot overlap, so each word can go straight to its slot
static uint32_t match_named_stack_transfer(const IselCtx *ic, const IrInst *store,
                                           AddrTile *source, AddrTile *dest)
{
    IrValId val = store->ops[store->op == IR_STORE ? 1 : 0];
    const IrValue *value = &ic->ir->values[val];
    const IrInst *load = value->def_inst;
    const IrValue *address;
    uint32_t bytes = ir_type_bytes(value->type);

    if ((ic->parser && ic->parser->no_copy_selection) || (bytes != 4u && bytes != 8u) ||
        (!ir_type_is_int(value->type) && !ir_type_is_float(value->type)) ||
        value->is_param || value->use_count != 1u || !load || load->op != IR_LOAD ||
        load->u.mem.access_bytes != bytes || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !no_mem_clobber_between(load, store) ||
        !match_address_tile_at(ic, load->ops[0], bytes, load, source) ||
        (source->kind != ADDR_TILE_SYM && source->kind != ADDR_TILE_SYM_IDX)) {
        return 0;
    }

    address = &ic->ir->values[load->ops[0]];

    if (address->addr_space != AS_ROM) {
        const IrInst *base = address->def_inst;
        const Symbol *symbol = base && base->op == IR_SYM_ADDR ? base->u.sym.sym : NULL;

        if (address->addr_space != AS_NEAR || source->kind != ADDR_TILE_SYM ||
            !ic->parser || !symbol || !symbol->defined || symbol->function ||
            (uint32_t)source->offset + bytes > ast_type_width(ic->parser, symbol->type)) {
            return 0;
        }
    }

    if (store->op == IR_SLOT_STORE) {
        if (store->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
            return 0;
        }

        dest->kind = ADDR_TILE_SLOT;
        dest->mslot = ic->slot_map[store->u.slot.slot_id];
        dest->offset = store->u.slot.offset;
    } else if (store->u.mem.access_bytes != bytes || (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
               !match_address_tile_at(ic, store->ops[0], bytes, store, dest) || dest->kind != ADDR_TILE_SLOT) {
        return 0;
    }

    return bytes;
}

static int prefer_y_for_word_cursor(const IselCtx *ic, IrValId ptr, IrBlockId block)
{
    const IrValue *value = &ic->ir->values[ptr];
    const IrBlock *header;
    const IrInst *branch = ic->ir->blocks[block]->last;
    const IrValList *args;
    unsigned word_cursors = 0;
    int contains_store_cursor = 0;

    if (!value->is_param || (ic->parser && ic->parser->no_register_loops)) {
        return 0;
    }

    header = ic->ir->blocks[value->def_block];

    if (!header->loop_depth || header->id == block || !branch || branch->op != IR_COND_BR) {
        return 0;
    }

    if (branch->u.cond_br.true_target == header->id) {
        args = &branch->u.cond_br.true_args;
    } else if (branch->u.cond_br.false_target == header->id) {
        args = &branch->u.cond_br.false_args;
    } else {
        return 0;
    }

    // Leave X free when two near cursors both advance one word on the back edge
    for (uint32_t i = 0; i < args->count; ++i) {
        IrValId param = header->params[i];
        const IrInst *step = ic->ir->values[args->items[i]].def_inst;

        if (ic->ir->values[param].type == IR_PTR16 && step && step->op == IR_PTR_ADD &&
            step->op_count == 1u && step->ops[0] == param && step->u.ptr_add.imm_offset == 2) {
            ++word_cursors;
            contains_store_cursor |= param == ptr;
        }
    }

    return contains_store_cursor && word_cursors == 2u;
}

static void emit_store_inst(IselCtx *ic, const IrInst *inst)
{
    IrValId ptr = inst->ops[0];
    IrValId val = inst->ops[1];
    const IrValue *pval = &ic->ir->values[ptr];
    uint32_t bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                              : ir_type_bytes(ic->ir->values[val].type);
    int is_vol = (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    int is_far = (pval->type == IR_PTR24);
    AddrTile tile;
    MirInst *m;

    if (match_address_tile(ic, ptr, bytes, &tile)) {
        if (bytes == 2u && tile.kind == ADDR_TILE_NEAR_PTR && !tile.is_zp &&
            !tile.offset && tile.base_val == ptr && !ic->folded[val] &&
            prefer_y_for_word_cursor(ic, ptr, inst->block_id)) {
            tile.prefer_y = 1u;
        }

        MirMode mode = tile_mem_mode(&tile);

        emit_tile_setup_x(ic, &tile);

        if (bytes == 4u && ic->folded[val]) {
            uint16_t step;

            if (match_long_step_store(ic, inst, &tile, &step)) {
                int add = ic->ir->values[val].def_inst->op == IR_ADD;
                MirBlock *done = mir_func_add_block(ic->mf, "step32_done");

                // Incrementing by one is a plain inc of the low word with a carry check
                if (add && step == 1u) {
                    emit_tile_mem_op(ic, M65_INC, MW_A16, &tile, 0, 0);
                    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(done->id));
                    emit_tile_mem_op(ic, M65_INC, MW_A16, &tile, 2, 0);
                    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
                    ic->cur = done;
                    return;
                }

                emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, 0, 0);
                mir_emit(ic->mf, ic->cur, add ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());
                mir_emit(ic->mf, ic->cur, add ? M65_ADC : M65_SBC, AM_IMM, MW_A16, mop_imm(step));
                emit_tile_mem_op(ic, M65_STA, MW_A16, &tile, 0, 0);

                // The upper word changes only when the lower word carries or borrows
                mir_emit(ic->mf, ic->cur, add ? M65_BCC : M65_BCS, AM_REL, MW_ANY, mop_label(done->id));
                emit_tile_mem_op(ic, add ? M65_INC : M65_DEC, MW_A16, &tile, 2, 0);
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
                ic->cur = done;
                return;
            }
        }

        if (bytes == 4u && ic->folded[val] && match_long_shift_store(ic, inst, &tile)) {
            emit_tile_mem_op(ic, M65_ASL, MW_A16, &tile, 0, 0);
            emit_tile_mem_op(ic, M65_ROL, MW_A16, &tile, 2, 0);
            return;
        }

        if (bytes == 2u && ic->folded[val]) {
            int step = pointer_update_step(ic, inst, &tile);

            if (step) {
                emit_tile_mem_op(ic, step > 0 ? M65_INC : M65_DEC, MW_A16, &tile, 0, 0);
                return;
            }
        }

        if (bytes == 1u) {
            uint16_t imm = 0;

            if (get_const_word(ic, val, 0, &imm) && (imm & 0xFFu) == 0u &&
                mir_op_mode_valid(M65_STZ, mode)) {
                emit_tile_mem_op(ic, M65_STZ, MW_A8, &tile, 0, is_vol);
                return;
            }

            // Load folded byte source via Y when store address already occupies X
            {
                IrValId uval = unwrap_bitcast(ic, val);
                const IrValue *uv = &ic->ir->values[uval];

                if (ic->folded && ic->folded[uval] && !uv->is_param && uv->def_inst &&
                    uv->def_inst->op == IR_LOAD &&
                    !tile.prefer_y && (tile.kind == ADDR_TILE_SYM_IDX || tile.kind == ADDR_TILE_NEAR_PTR)) {
                    AddrTile vt;

                    if (match_load_address_tile(ic, uv->def_inst, 1u, inst, &vt) &&
                        vt.kind == ADDR_TILE_SYM_IDX && vt.scale == 1u &&
                        !vt.is_far && !vt.is_zp && !vt.index_bias) {
                        emit_load_word_y(ic, vt.idx_val);
                        mir_emit(ic->mf, ic->cur, M65_LDA, AM_ABS_Y, MW_A8,
                                 mop_sym(vt.sym_name, vt.offset, 0, 0));
                        emit_tile_mem_op(ic, M65_STA, MW_A8, &tile, 0, is_vol);
                        return;
                    }
                }
            }

            emit_load_byte_a8(ic, val);
            emit_tile_mem_op(ic, M65_STA, MW_A8, &tile, 0, is_vol);
            return;
        }

        if (bytes == 2u && try_emit_folded_store_rhs16(ic, val)) {
            emit_tile_mem_op(ic, M65_STA, MW_A16, &tile, 0, is_vol);
            return;
        }

        {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                uint16_t imm = 0;

                if (get_const_word(ic, val, w, &imm) && imm == 0u &&
                    mir_op_mode_valid(M65_STZ, mode)) {
                    emit_tile_mem_op(ic, M65_STZ, MW_A16, &tile, (int32_t)(w * 2u), is_vol);
                } else {
                    emit_load_word_a(ic, val, w);
                    emit_tile_mem_op(ic, M65_STA, MW_A16, &tile, (int32_t)(w * 2u), is_vol);
                }
            }
        }

        return;
    }

    // Far indirect store via 24-bit pointer in z:$02..$04
    if (is_far) {
        IrValId index;
        const IrInst *address = far_store_address(ic, inst, bytes, &index);
        IrValId base = address ? address->ops[0] : ptr;
        uint32_t offset = address ? (uint32_t)address->u.ptr_add.imm_offset : 0u;
        int indexed = index != IR_VAL_NONE;

        if (ic->cb && ic->cb->need_arithmetic) {
            ic->cb->need_arithmetic(ic->cb_ctx);
        }

        emit_load_word_a(ic, base, 0);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
        emit_load_word_a(ic, base, 1);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));

        if (indexed) {
            emit_far_word_index(ic, index, address->u.ptr_add.scale, offset);
            offset = 0u;
        }

        if (bytes == 1u || bytes == 2u) {
            if (bytes == 1u) {
                emit_load_byte_a8(ic, val);
            } else {
                emit_load_word_a(ic, val, 0);
            }

            emit_far_word_access(ic, M65_STA, bytes == 1u ? MW_A8 : MW_A16, offset, indexed, is_vol);
            return;
        }

        {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                emit_load_word_a(ic, val, w);

                if (w == 0) {
                    m = mir_emit(ic->mf, ic->cur, M65_STA, AM_IND_LONG, MW_A16, mop_dp(0x02));
                    m->is_volatile = (uint8_t)is_vol;
                } else {
                    mir_emit(ic->mf, ic->cur, M65_STY, AM_DP, MW_ANY, mop_dp(0x06));
                    mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm((int32_t)(w * 2u)));
                    m = mir_emit(ic->mf, ic->cur, M65_STA, AM_IND_LONG_Y, MW_A16, mop_dp(0x02));
                    m->is_volatile = (uint8_t)is_vol;
                    mir_emit(ic->mf, ic->cur, M65_LDY, AM_DP, MW_ANY, mop_dp(0x06));
                }
            }
        }
    }
}

static void emit_ftoi_inst(IselCtx *ic, const IrInst *inst)
{
    IrValId src = inst->ops[0];
    IrType src_t = ic->ir->values[src].type;
    IrType dst_t = inst->type;
    int dst_unsigned = !ir_type_is_signed(dst_t);

    if (src_t == IR_F32) {
        emit_load_dp_wide(ic, src, 0x02);

        if (is_64bit(dst_t)) {
            emit_helper_call(ic, "__fext32_64");
            emit_helper_call(ic, dst_unsigned ? "__ufix64_64" : "__fix64_64");
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else {
            emit_helper_call(ic, "__fix32");

            if (dst_t == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else if (dst_t == IR_U8 || dst_t == IR_I1) {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);

            if (is_32bit(dst_t)) {
                mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
                emit_store_a_word(ic, inst->result, 1);
            }
        }
    } else {
        // IR_F64 -> integer
        emit_load_dp_wide(ic, src, 0x02);

        if (is_64bit(dst_t)) {
            emit_helper_call(ic, dst_unsigned ? "__ufix64_64" : "__fix64_64");
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else {
            emit_helper_call(ic, dst_unsigned ? "__ufix64_32" : "__fix64_32");
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));

            if (dst_t == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else if (dst_t == IR_U8 || dst_t == IR_I1) {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);

            if (is_32bit(dst_t)) {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x04));
                emit_store_a_word(ic, inst->result, 1);
            }
        }
    }
}

static void emit_itof_inst(IselCtx *ic, const IrInst *inst)
{
    IrValId src = inst->ops[0];
    IrType src_t = ic->ir->values[src].type;
    IrType dst_t = inst->type;
    int src_unsigned = !ir_type_is_signed(src_t);

    if (dst_t == IR_F32) {
        if (is_64bit(src_t)) {
            emit_load_dp_wide(ic, src, 0x02);
            emit_helper_call(ic, src_unsigned ? "__ufloat32_64" : "__sfloat32_64");
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else if (is_32bit(src_t)) {
            emit_load_dp_wide(ic, src, 0x02);
            emit_helper_call(ic, src_unsigned ? "__ufloat32" : "__sfloat32");
            emit_store_a_word(ic, inst->result, 0);
            mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
            emit_store_a_word(ic, inst->result, 1);
        } else {
            emit_load_word_a(ic, src, 0);
            emit_helper_call(ic, src_unsigned ? "__ufloat16" : "__sfloat16");
            emit_store_a_word(ic, inst->result, 0);
            mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
            emit_store_a_word(ic, inst->result, 1);
        }
    } else {
        // integer -> IR_F64
        if (is_64bit(src_t)) {
            emit_load_dp_wide(ic, src, 0x02);
            emit_helper_call(ic, src_unsigned ? "__ufloat64_64" : "__sfloat64_64");
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else if (is_32bit(src_t)) {
            emit_load_dp_wide(ic, src, 0x02);
            emit_helper_call(ic, src_unsigned ? "__ufloat64_32" : "__sfloat64_32");
            emit_store_dp_wide(ic, inst->result, 0x02);
        } else {
            // Widen 16-bit integer to 32-bit in z:$02..$04 first
            emit_load_word_a(ic, src, 0);
            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));

            if (src_unsigned) {
                mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x04));
            } else {
                MirBlock *neg_bb = mir_func_add_block(ic->mf, "i2d_neg");
                MirBlock *ok_bb = mir_func_add_block(ic->mf, "i2d_ok");

                mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm(0x8000));
                mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(neg_bb->id));
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(ok_bb->id));

                ic->cur = neg_bb;
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0xFFFF));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(ok_bb->id));

                ic->cur = ok_bb;
                mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x04));
            }

            emit_helper_call(ic, src_unsigned ? "__ufloat64_32" : "__sfloat64_32");
            emit_store_dp_wide(ic, inst->result, 0x02);
        }
    }
}

static int tile_uses_x(const AddrTile *tile)
{
    return tile->kind == ADDR_TILE_SYM_IDX || tile->kind == ADDR_TILE_NEAR_PTR;
}

static int tile_uses_y_var(const AddrTile *tile)
{
    return tile->kind == ADDR_TILE_DP_IND_Y && tile->idx_val != IR_VAL_NONE;
}

static int tile_needs_pre_setup(const AddrTile *tile)
{
    return tile_uses_x(tile) || tile_uses_y_var(tile);
}

static int folded_byte_load_uses_x(IselCtx *ic, IrValId vid)
{
    if (ic->folded && ic->folded[vid]) {
        const IrValue *sv = &ic->ir->values[vid];

        if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_LOAD) {
            AddrTile st_tile;

            if (match_load_address_tile(ic, sv->def_inst, 1u, ic->cur_ir_inst, &st_tile) &&
                tile_needs_pre_setup(&st_tile)) {
                return 1;
            }
        }
    }

    return 0;
}

static int tiles_share_index(const AddrTile *a, const AddrTile *b)
{
    return a->kind == ADDR_TILE_SYM_IDX && b->kind == ADDR_TILE_SYM_IDX &&
           a->idx_val == b->idx_val && a->scale == b->scale && a->index_bias == b->index_bias;
}

// Set up both address operands before loading the accumulator
static int try_emit_dual_folded_byte_alu(IselCtx *ic, MirOp mop, IrValId v0, IrValId v1,
                                         int need_clc)
{
    IrValId u0 = unwrap_bitcast(ic, v0);
    IrValId u1 = unwrap_bitcast(ic, v1);
    const IrValue *rv0;
    const IrValue *rv1;
    AddrTile t0;
    AddrTile t1;

    if (!ic->folded || !ic->folded[u0] || !ic->folded[u1]) {
        return 0;
    }

    rv0 = &ic->ir->values[u0];
    rv1 = &ic->ir->values[u1];

    if (rv0->is_param || !rv0->def_inst || rv0->def_inst->op != IR_LOAD ||
        rv1->is_param || !rv1->def_inst || rv1->def_inst->op != IR_LOAD) {
        return 0;
    }

    if (!match_load_address_tile(ic, rv0->def_inst, 1u, ic->cur_ir_inst, &t0) ||
        !match_load_address_tile(ic, rv1->def_inst, 1u, ic->cur_ir_inst, &t1)) {
        return 0;
    }

    if (tiles_share_index(&t0, &t1) || (tile_uses_x(&t0) && tile_uses_y_var(&t1))) {
        if (tile_uses_y_var(&t1)) {
            emit_tile_setup_x(ic, &t1);
        }

        emit_tile_setup_x(ic, &t0);
        emit_tile_mem_op(ic, M65_LDA, MW_A8, &t0, 0, 0);

        if (need_clc) {
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        }

        emit_tile_mem_op(ic, mop, MW_A8, &t1, 0, 0);
        return 1;
    }

    if (tile_uses_y_var(&t0) && tile_uses_x(&t1)) {
        emit_tile_setup_x(ic, &t0);
        emit_tile_setup_x(ic, &t1);
        emit_tile_mem_op(ic, M65_LDA, MW_A8, &t1, 0, 0);

        if (need_clc) {
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        }

        emit_tile_mem_op(ic, mop, MW_A8, &t0, 0, 0);
        return 1;
    }

    return 0;
}

static int blocks_load_motion(const IrInst *inst)
{
    switch (inst->op) {
    case IR_STORE:
    case IR_SLOT_STORE:
    case IR_MEMCPY:
    case IR_MEMSET:
    case IR_BITFIELD_SET:
    case IR_CALL:
    case IR_INLINE_ASM:
        return 1;
    case IR_LOAD:
        return (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_BITFIELD_GET:
        return (inst->u.bitfield.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    case IR_SLOT_LOAD:
        return (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;
    default:
        return 0;
    }
}

static int no_mem_clobber_between(const IrInst *from, const IrInst *to)
{
    const IrInst *cur;

    for (cur = from->next; cur && cur != to; cur = cur->next) {
        if (blocks_load_motion(cur)) {
            return 0;
        }
    }

    return cur == to;
}

// A plain global word that a few ALU ops in one block read is cheaper to read again at each op
// than to copy into scratch once and read from there
static int rereads_shared_global(const IselCtx *ic, const IrInst *load)
{
    const IrValue *value = &ic->ir->values[load->result];
    const IrInst *last = ic->ir->blocks[load->block_id]->last;
    uint32_t found = 0;
    AddrTile tile;

    if (value->use_count < 2u || value->use_count > 4u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        load->u.mem.access_bytes != 2u || ir_type_bytes(load->type) != 2u ||
        !match_address_tile_at(ic, load->ops[0], 2u, load, &tile) || tile.kind != ADDR_TILE_SYM ||
        tile.is_far) {
        return 0;
    }

    for (const IrInst *use = load->next; use; use = use->next) {
        const IrValue *other;
        int alu;

        if (!ir_inst_uses_value(use, load->result)) {
            continue;
        }

        alu = (use->op == IR_ADD || use->op == IR_SUB || use->op == IR_AND ||
               use->op == IR_OR || use->op == IR_XOR) &&
              ir_type_bytes(use->type) == 2u && !ic->folded[use->result];

        if ((!alu && use->op != IR_CMP) || use->ops[1] != load->result ||
            use->ops[0] == load->result) {
            return 0;
        }

        // The other side stays a plain value so each op folds only this one read
        other = &ic->ir->values[use->ops[0]];

        if (ir_type_bytes(other->type) != 2u ||
            (!other->is_param && other->def_inst &&
             (other->def_inst->op == IR_LOAD || other->def_inst->op == IR_SLOT_LOAD))) {
            return 0;
        }

        // A compare may be emitted later at the block's branch, but nowhere else
        if (!alu && (ic->ir->values[use->result].use_count != 1u || last->op != IR_COND_BR ||
                     last->ops[0] != use->result)) {
            return 0;
        }

        if (!no_mem_clobber_between(load, alu ? use : last)) {
            return 0;
        }

        ++found;
    }

    return found == value->use_count;
}

static int match_loaded_wide_argument(const IselCtx *ic, const IrInst *call,
                                      IrValId value, AddrTile *tile)
{
    const IrValue *input = &ic->ir->values[value];
    const IrInst *load = input->def_inst;

    return input->use_count == 1u && ir_type_bytes(input->type) == 8u &&
           load && load->op == IR_LOAD && load->u.mem.access_bytes == 8u &&
           !(load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
           no_mem_clobber_between(load, call) &&
           match_load_address_tile(ic, load, 8u, call, tile) &&
           tile->kind == ADDR_TILE_NEAR_PTR;
}

static int emit_loaded_wide_argument(IselCtx *ic, const IrInst *call, IrValId value)
{
    AddrTile tile;

    if (!match_loaded_wide_argument(ic, call, value, &tile)) {
        return 0;
    }

    // Keep the address in X and put each word in its final stack location
    emit_tile_setup_x(ic, &tile);

    for (uint32_t word = 4u; word > 0u; --word) {
        emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, (int32_t)(word - 1u) * 2, 0);
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
    }

    return 1;
}

static int is_foldable_alu_load_size(const IselCtx *ic, IrValId vid, const IrInst *consumer,
                                     uint32_t bytes, AddrTile *out_tile)
{
    const IrValue *v;
    const IrInst *ld;

    // Unwrap single-use same-width integer/pointer casts (e.g. zext u16 -> i16, ptr_to_int)
    while (vid != IR_VAL_NONE && vid < ic->ir->value_count) {
        v = &ic->ir->values[vid];

        if (!v->is_param && v->def_inst &&
            (v->def_inst->op == IR_ZEXT || v->def_inst->op == IR_SEXT ||
             v->def_inst->op == IR_TRUNC || v->def_inst->op == IR_PTR_TO_INT ||
             v->def_inst->op == IR_INT_TO_PTR) &&
            v->def_inst->op_count == 1u && v->use_count == 1u) {
            uint32_t sb = ir_type_bytes(ic->ir->values[v->def_inst->ops[0]].type);
            uint32_t db = ir_type_bytes(v->type);

            if (sb == db && db >= 2u &&
                ((ic->ir->values[v->def_inst->ops[0]].type != IR_PTR24 && v->type != IR_PTR24) ||
                 (v->def_inst->op == IR_PTR_TO_INT &&
                  ic->ir->values[v->def_inst->ops[0]].type == IR_PTR24))) {
                vid = v->def_inst->ops[0];
                continue;
            }
        }

        break;
    }

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return 0;
    }

    v = &ic->ir->values[vid];

    if (v->is_param || !v->def_inst || v->def_inst->op != IR_LOAD || v->use_count != 1u) {
        return 0;
    }

    ld = v->def_inst;

    if ((ld->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0) {
        return 0;
    }

    if ((ld->u.mem.access_bytes ? ld->u.mem.access_bytes : ir_type_bytes(ld->type)) != bytes) {
        return 0;
    }

    if (v->def_block != ic->ir->values[consumer->result].def_block) {
        return 0;
    }

    if (!no_mem_clobber_between(ld, consumer)) {
        return 0;
    }

    return match_load_address_tile(ic, ld, bytes, consumer, out_tile);
}

// Address forms a 32-bit add or subtract can read at word offsets 0 and 2
static int is_wide_sum_tile(const AddrTile *tile)
{
    if (tile->is_far || tile->index_bias) {
        return 0;
    }

    if (tile->kind == ADDR_TILE_SYM) {
        return 1;
    }

    return tile->kind == ADDR_TILE_NEAR_PTR;
}

static int is_foldable_alu_load(const IselCtx *ic, IrValId vid, const IrInst *consumer, AddrTile *out_tile)
{
    return is_foldable_alu_load_size(ic, vid, consumer, 2u, out_tile);
}

static int indexed_word_equality_side(const IselCtx *ic, const IrInst *cmp, AddrTile *tile)
{
    IrType type = ic->ir->values[cmp->ops[0]].type;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !ir_type_is_int(type) || ir_type_bytes(type) != 2u) {
        return -1;
    }

    for (int side = 0; side < 2; ++side) {
        IrValId operand = cmp->ops[side];
        const IrInst *load = ic->ir->values[operand].def_inst;

        if (!ic->folded[cmp->ops[1 - side]] && load && load->op == IR_LOAD &&
            is_foldable_alu_load(ic, operand, cmp, tile) && tile->kind == ADDR_TILE_NEAR_PTR &&
            ic->ir->values[tile->base_val].is_param &&
            ic->ir->values[tile->base_val].def_block == cmp->block_id &&
            ic->ir->blocks[cmp->block_id]->loop_depth > 0u) {
            return side;
        }
    }

    return -1;
}

static int emit_indexed_word_equality(IselCtx *ic, const IrInst *cmp, MirBlock *target)
{
    AddrTile tile;
    int side = indexed_word_equality_side(ic, cmp, &tile);

    if (side < 0 || !ic->folded[cmp->ops[side]]) {
        return 0;
    }

    // Set the index up before loading the other operand into A
    select_word_scan_cursor(ic, ic->ir->values[cmp->ops[side]].def_inst, &tile);
    emit_tile_setup_x(ic, &tile);
    emit_load_word_a(ic, cmp->ops[1 - side], 0);
    emit_tile_mem_op(ic, M65_CMP, MW_A16, &tile, 0, 0);
    mir_emit(ic->mf, ic->cur, cmp->u.cmp.pred == IR_CMP_EQ ? M65_BEQ : M65_BNE,
             AM_REL, MW_ANY, mop_label(target->id));
    return 1;
}

static int long_memory_equality_side(const IselCtx *ic, const IrInst *cmp, AddrTile *tile)
{
    IrType type = ic->ir->values[cmp->ops[0]].type;

    if ((ic->parser && ic->parser->no_strength_reduction) ||
        (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !ir_type_is_int(type) || ir_type_bytes(type) != 4u ||
        (ic->folded[cmp->result] && (!cmp->next || cmp->next->op != IR_COND_BR ||
                                    cmp->next->ops[0] != cmp->result))) {
        return -1;
    }

    for (int side = 0; side < 2; ++side) {
        IrValId operand = cmp->ops[side];
        const IrInst *load = ic->ir->values[operand].def_inst;
        IrValId other = cmp->ops[1 - side];
        const IrInst *ext = ic->ir->values[other].def_inst;

        if (!load || load->op != IR_LOAD || load->u.mem.access_bytes != 4u ||
            ic->ir->values[operand].use_count != 1u || !no_mem_clobber_between(load, cmp) ||
            !match_load_address_tile(ic, load, 4u, cmp, tile)) {
            continue;
        }

        if (tile->kind == ADDR_TILE_NEAR_PTR && get_const_def(ic, other) &&
            !(load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
            return side;
        }

        if (tile->kind == ADDR_TILE_SYM && !tile->is_far &&
            (load->u.mem.flags & IR_MEM_VOLATILE) && !(load->u.mem.flags & IR_MEM_MMIO) &&
            ext && ext->op == IR_ZEXT && ir_type_bytes(ic->ir->values[ext->ops[0]].type) <= 2u &&
            !ic->folded[other]) {
            return side;
        }
    }

    return -1;
}

static int emit_long_memory_equality(IselCtx *ic, const IrInst *cmp, MirBlock *target)
{
    AddrTile tile;
    int side = long_memory_equality_side(ic, cmp, &tile);
    int equal = cmp->u.cmp.pred == IR_CMP_EQ;
    const IrInst *literal;
    MirBlock *different;

    if (side < 0 || !ic->folded[cmp->ops[side]]) {
        return 0;
    }

    if (tile.kind == ADDR_TILE_SYM) {
        // Both halves of the volatile value must still be read in order
        emit_load_word_a(ic, cmp->ops[1 - side], 0);
        emit_tile_mem_op(ic, M65_EOR, MW_A16, &tile, 0, 1);
        emit_tile_mem_op(ic, M65_ORA, MW_A16, &tile, 2, 1);
        mir_emit(ic->mf, ic->cur, equal ? M65_BEQ : M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
        return 1;
    }

    literal = get_const_def(ic, cmp->ops[1 - side]);
    different = equal ? mir_func_add_block(ic->mf, "long_different") : target;
    emit_tile_setup_x(ic, &tile);

    // Test each half in place without saving the pair in scratch
    for (uint32_t word = 0; word < 2u; ++word) {
        uint16_t expected = const_word(literal, word);
        int final_equal = equal && word == 1u;

        emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, 2 * (int32_t)word, 0);

        if (expected) {
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(expected));
        }

        mir_emit(ic->mf, ic->cur, final_equal ? M65_BEQ : M65_BNE,
                 AM_REL, MW_ANY, mop_label(final_equal ? target->id : different->id));
    }

    if (equal) {
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(different->id));
        ic->cur = different;
    }

    return 1;
}

static const IrInst *match_word_not_load(const IselCtx *ic, const IrInst *inst, AddrTile *tile)
{
    const IrInst *test;
    const IrInst *load;
    uint16_t invert;

    if (inst->op != IR_XOR || inst->type != IR_I1 ||
        !get_const_word(ic, inst->ops[1], 0, &invert) || invert != 1u ||
        ic->ir->values[inst->ops[0]].use_count != 1u) {
        return NULL;
    }

    test = ic->ir->values[inst->ops[0]].def_inst;

    if (!test || test->op != IR_BOOL) {
        return NULL;
    }

    load = ic->ir->values[test->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || !ir_type_is_int(load->type) ||
        ir_type_bytes(load->type) != 2u ||
        !is_foldable_alu_load(ic, load->result, inst, tile) || tile_needs_pre_setup(tile)) {
        return NULL;
    }

    return load;
}

static int is_foldable_byte_load(const IselCtx *ic, IrValId vid, const IrInst *consumer,
                                 AddrTile *out_tile)
{
    const IrValue *v;
    const IrInst *ld;

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return 0;
    }

    vid = unwrap_bitcast(ic, vid);
    v = &ic->ir->values[vid];

    if (v->is_param || !v->def_inst || v->def_inst->op != IR_LOAD) {
        return 0;
    }

    ld = v->def_inst;

    if (v->use_count != 1u || v->def_block != ic->ir->values[consumer->result].def_block) {
        if (consumer->result != IR_VAL_NONE || v->use_count != 1u) {
            return 0;
        }
    }

    if (ld->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
        return 0;
    }

    if ((ld->u.mem.access_bytes ? ld->u.mem.access_bytes : ir_type_bytes(ld->type)) != 1u) {
        return 0;
    }

    if (!no_mem_clobber_between(ld, consumer)) {
        return 0;
    }

    return match_load_address_tile(ic, ld, 1u, consumer, out_tile);
}

static int match_crc_input_load(const IselCtx *ic, const IrInst *inst, AddrTile *tile)
{
    return inst->op_count == 3u && ic->ir->values[inst->ops[0]].is_param &&
           is_foldable_byte_load(ic, inst->ops[2], inst, tile);
}

static void emit_crc_index_input(IselCtx *ic, const IrInst *inst, uint32_t high_word)
{
    AddrTile tile;
    int direct = inst->op_count == 3u && ic->folded[inst->ops[2]] && match_crc_input_load(ic, inst, &tile);

    if (direct) {
        emit_tile_setup_x(ic, &tile);
    }

    emit_load_word_a(ic, inst->ops[0], high_word);

    if (!inst->u.crc.reflected) {
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_ANY, mop_none());
    }

    if (direct) {
        emit_tile_mem_op(ic, M65_EOR, MW_A8, &tile, 0, 0);
    } else if (inst->op_count == 3u) {
        emit_alu_byte_a8(ic, M65_EOR, inst->ops[2]);
    }
}

static const uint8_t *match_complemented_byte_table(const IselCtx *ic, const IrInst *inst,
                                                   IrValId *index, uint32_t *width)
{
    const IrInst *load, *address, *base;
    const Symbol *symbol;
    AddrTile tile;

    if (!ic->parser || ic->parser->no_indexed_operands ||
        ic->parser->lut_synthesis_mode < OPT_LUT_SMALL || inst->type != IR_U8 ||
        !ic->byte_only[inst->result] || !is_foldable_byte_load(ic, inst->ops[0], inst, &tile) ||
        tile.kind != ADDR_TILE_SYM_IDX || !tile.is_far || tile.scale != 1u || tile.index_bias) {
        return NULL;
    }

    load = ic->ir->values[inst->ops[0]].def_inst;
    address = ic->ir->values[load->ops[0]].def_inst;

    if (!address || address->op != IR_PTR_ADD || address->op_count != 2u || address->addr_space != AS_ROM) {
        return NULL;
    }

    base = ic->ir->values[address->ops[0]].def_inst;

    if (!base || base->op != IR_SYM_ADDR || base->u.sym.offset || address->u.ptr_add.imm_offset) {
        return NULL;
    }

    symbol = base->u.sym.sym;

    if (!symbol) {
        return NULL;
    }

    if (symbol->storage) {
        symbol = symbol->storage;
    }

    if (!symbol->defined || !symbol->initializer || symbol->relocations || symbol->runtime_ram ||
        !ast_object_constant(symbol->type)) {
        return NULL;
    }

    *width = ast_type_width(ic->parser, symbol->type);
    *index = tile.idx_val;

    if (*width > 32u || unsigned_max_at(ic, *index, inst->block_id) >= *width) {
        return NULL;
    }

    return symbol->initializer;
}

static int emit_complemented_byte_table(IselCtx *ic, const IrInst *inst)
{
    IrValId index;
    uint32_t width;
    const uint8_t *initializer = match_complemented_byte_table(ic, inst, &index, &width);
    uint8_t bytes[32];
    const char *table;

    if (!initializer || (ic->parser && ic->parser->lut_synthesis_mode < OPT_LUT_SMALL)) {
        return 0;
    }

    for (uint32_t i = 0; i < width; ++i) {
        bytes[i] = (uint8_t)~initializer[i];
    }

    table = add_rodata_table(ic, "complement", bytes, width);
    emit_load_word_x(ic, index);
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_LONG_X, MW_A8, mop_sym(table, 0, 0, 1));
    emit_store_a_byte(ic, inst->result);
    return 1;
}

// Read the preceding byte as part of a word. The requested field occupies bits 8 through 15
static int member_byte_test_tile(const IselCtx *ic, const IrInst *test, AddrTile *tile)
{
    const IrInst *load = ic->ir->values[test->ops[0]].def_inst;
    const IrInst *address;

    if (ic->ir->is_interrupt || ir_type_bytes(ic->ir->values[test->ops[0]].type) != 1u ||
        !is_foldable_byte_load(ic, test->ops[0], test, tile)) {
        return 0;
    }

    address = ic->ir->values[load->ops[0]].def_inst;
    return address && address->op == IR_PTR_ADD && address->op_count == 1u &&
           (address->u.ptr_add.flags & IR_MEM_PREV_DATA) &&
           tile->kind == ADDR_TILE_NEAR_PTR && tile->base_val == address->ops[0] &&
           tile->offset > 0 && !tile->is_far;
}

static int match_low_byte_math(const IselCtx *ic, const IrInst *inst, const IrInst *next)
{
    int product = inst->op == IR_MUL;
    int signed_op = inst->op == IR_SDIV || inst->op == IR_SMOD;
    uint32_t side;

    while (next && next->op == IR_INLINE_MARK) {
        next = next->next;
    }

    if ((!product && !signed_op && inst->op != IR_UDIV && inst->op != IR_UMOD) ||
        ic->mf->is_interrupt || (ic->parser && ic->parser->no_strength_reduction) ||
        !next || next->op != IR_TRUNC || (next->type != IR_U8 && next->type != IR_I8) ||
        next->ops[0] != inst->result || ic->ir->values[inst->result].use_count != 1u) {
        return 0;
    }

    for (side = 0; side < 2u; ++side) {
        const IrInst *cast = ic->ir->values[inst->ops[side]].def_inst;
        uint16_t factor;
        WordScale plan;

        if (product && side == 1u && get_const_word(ic, inst->ops[1], 0, &factor) &&
            choose_word_scale(factor & UINT8_MAX, 1, 0, &plan)) {
            return 1;
        }

        if (!cast || (cast->op != IR_ZEXT && cast->op != IR_SEXT) ||
            ir_type_bytes(ic->ir->values[cast->ops[0]].type) != 1u) {
            return 0;
        }

        // An unsigned division on a sign-extended byte may require full word arithmetic
        if (!product && !signed_op && cast->op == IR_SEXT) {
            return 0;
        }
    }

    return 1;
}

static int is_native_byte_right_shift(const IselCtx *ic, const IrInst *inst)
{
    uint16_t count;

    return ((inst->op == IR_ASHR && inst->type == IR_I8) ||
            (inst->op == IR_LSHR && inst->type == IR_U8)) &&
           ic->ir->values[inst->ops[0]].type == inst->type &&
           get_const_word(ic, inst->ops[1], 0, &count) && count == 1u;
}

static void mark_byte_only_values(IselCtx *ic)
{
    uint32_t nv = ic->ir->value_count;
    uint32_t bi;
    uint32_t vid;
    uint8_t *bad;

    if (!ic->byte_only || nv == 0) {
        return;
    }

    bad = calloc(nv, sizeof *bad);

    if (!bad) {
        return;
    }

    // Signed loads and truncations can stay in M8 until a consumer needs their sign
    for (vid = 1; vid < nv; ++vid) {
        const IrValue *v = &ic->ir->values[vid];

        if (v->is_param || !v->def_inst ||
            (v->type != IR_U8 && v->type != IR_I8 && v->type != IR_I1)) {
            bad[vid] = 1;
            continue;
        }

        switch (v->def_inst->op) {
        case IR_LOAD:
        case IR_SLOT_LOAD:
        case IR_TRUNC:
            break;
        case IR_LSHR:
        case IR_ASHR:
            bad[vid] = !is_native_byte_right_shift(ic, v->def_inst);
            break;
        case IR_ADD:
        case IR_SUB:
        case IR_USUB_SAT:
        case IR_AND:
        case IR_OR:
        case IR_XOR:
        case IR_NOT:
            if (v->type != IR_U8) {
                bad[vid] = 1;
            }

            break;
        default:
            bad[vid] = 1;
            break;
        }
    }

    // Disqualify any value that has a use expecting a 16-bit clean high byte
    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *b = ic->ir->blocks[bi];
        const IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t k;

            if (inst->op == IR_STORE) {
                uint32_t bytes = inst->u.mem.access_bytes
                                     ? inst->u.mem.access_bytes
                                     : ir_type_bytes(ic->ir->values[inst->ops[1]].type);

                if (inst->ops[0] < nv) {
                    bad[inst->ops[0]] = 1;
                }

                if (bytes != 1u && inst->ops[1] < nv) {
                    bad[inst->ops[1]] = 1;
                }

                continue;
            }

            if (inst->op == IR_SLOT_STORE) {
                if (ir_type_bytes(ic->ir->values[inst->ops[0]].type) != 1u && inst->ops[0] < nv) {
                    bad[inst->ops[0]] = 1;
                }

                continue;
            }

            if (inst->op == IR_TRUNC || inst->op == IR_BOOL || is_native_byte_right_shift(ic, inst)) {
                continue;
            }

            // Widen at the conversion, so earlier byte arithmetic can stay in M8
            if ((inst->op == IR_ZEXT && ic->ir->values[inst->ops[0]].type == IR_U8) ||
                (inst->op == IR_SEXT && ic->ir->values[inst->ops[0]].type == IR_I8 &&
                 ic->ir->values[inst->ops[0]].use_count > 1u)) {
                continue;
            }

            if (inst->op == IR_COND_BR) {
                for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                    if (inst->u.cond_br.true_args.items[k] < nv) {
                        bad[inst->u.cond_br.true_args.items[k]] = 1;
                    }
                }

                for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                    if (inst->u.cond_br.false_args.items[k] < nv) {
                        bad[inst->u.cond_br.false_args.items[k]] = 1;
                    }
                }

                continue;
            }

            if (inst->op == IR_CMP) {
                IrType ot = ic->ir->values[inst->ops[0]].type;
                IrCmpPred pr = inst->u.cmp.pred;
                int m8_cmp = (ir_type_bytes(ot) == 1u &&
                              (pr == IR_CMP_EQ || pr == IR_CMP_NE ||
                               (ot != IR_I8 &&
                                (pr == IR_CMP_ULT || pr == IR_CMP_ULE ||
                                 pr == IR_CMP_UGT || pr == IR_CMP_UGE))));

                if (!m8_cmp) {
                    for (k = 0; k < inst->op_count; ++k) {
                        if (inst->ops[k] < nv) {
                            bad[inst->ops[k]] = 1;
                        }
                    }
                }

                continue;
            }

            if ((inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_AND ||
                 inst->op == IR_OR || inst->op == IR_XOR || inst->op == IR_NOT) &&
                inst->type == IR_U8) {
                continue;
            }

            for (k = 0; k < inst->op_count; ++k) {
                if (inst->ops[k] < nv) {
                    bad[inst->ops[k]] = 1;
                }
            }

            if (inst->op == IR_CALL) {
                for (k = 0; k < inst->u.call.args.count; ++k) {
                    if (inst->u.call.args.items[k] < nv) {
                        bad[inst->u.call.args.items[k]] = 1;
                    }
                }

                if (inst->u.call.callee_val < nv) {
                    bad[inst->u.call.callee_val] = 1;
                }

                if (inst->u.call.has_sret && inst->u.call.sret_ptr < nv) {
                    bad[inst->u.call.sret_ptr] = 1;
                }
            } else if (inst->op == IR_BR) {
                for (k = 0; k < inst->u.br.args.count; ++k) {
                    if (inst->u.br.args.items[k] < nv) {
                        bad[inst->u.br.args.items[k]] = 1;
                    }
                }
            }
        }
    }

    // Disqualify any byte ALU whose result ended up bad (it will run in M16 so inputs need M16)
    {
        int changed = 1;

        while (changed) {
            changed = 0;

            for (vid = 1; vid < nv; ++vid) {
                const IrValue *v = &ic->ir->values[vid];

                if (!bad[vid] || v->is_param || !v->def_inst) {
                    continue;
                }

                if ((v->def_inst->op == IR_ADD || v->def_inst->op == IR_SUB ||
                     v->def_inst->op == IR_AND || v->def_inst->op == IR_OR ||
                     v->def_inst->op == IR_XOR || v->def_inst->op == IR_NOT) &&
                    v->type == IR_U8) {
                    uint32_t k;

                    for (k = 0; k < v->def_inst->op_count; ++k) {
                        IrValId opv = v->def_inst->ops[k];

                        if (opv < nv && !bad[opv]) {
                            bad[opv] = 1;
                            changed = 1;
                        }
                    }
                }
            }
        }
    }

    // Also disqualify BIT #imm operands if they were folded into 16-bit BIT #imm
    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *b = ic->ir->blocks[bi];
        const IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_AND && inst->result < nv && ic->folded && ic->folded[inst->result]) {
                if (inst->ops[0] < nv) {
                    bad[inst->ops[0]] = 1;
                }
            }
        }
    }

    // A byte read only for widening is cheaper as a masked word read from a named object or slot
    {
        uint32_t *widen_uses = calloc(nv, sizeof *widen_uses);

        if (widen_uses) {
            for (bi = 0; bi < ic->ir->block_count; ++bi) {
                for (const IrInst *inst = ic->ir->blocks[bi]->first; inst; inst = inst->next) {
                    if ((inst->op == IR_ZEXT || inst->op == IR_SEXT) && inst->op_count == 1u &&
                        inst->ops[0] < nv && ir_type_bytes(inst->type) == 2u) {
                        ++widen_uses[inst->ops[0]];
                    }
                }
            }

            for (vid = 1; vid < nv; ++vid) {
                const IrValue *v = &ic->ir->values[vid];
                AddrTile tile;

                // A shared loop index keeps an element read inside its array, so the spare byte is plain data
                if (!bad[vid] && (v->type == IR_U8 || v->type == IR_I8) && !v->is_param && v->def_inst &&
                    v->def_inst->op == IR_LOAD && v->use_count &&
                    widen_uses[vid] == v->use_count &&
                    !(v->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                    match_load_address_tile(ic, v->def_inst, 1u, ic->cur_ir_inst, &tile) &&
                    byte_tile_reads_as_word(ic, v->def_inst->ops[0], &tile, v->def_inst->block_id)) {
                    bad[vid] = 1;
                }
            }

            free(widen_uses);
        }
    }

    for (vid = 1; vid < nv; ++vid) {
        if (!bad[vid]) {
            ic->byte_only[vid] = 1;
        }
    }

    free(bad);
}

typedef struct {
    int lda_is_imm;
    uint8_t lda_imm;
    IrValId lda_val;
    int cmp_is_imm;
    uint8_t cmp_imm;
    IrValId cmp_val;
    IrValId cond_val;
} CarryCond8;

typedef struct {
    uint32_t count;
    CarryCond8 cond[8];
    IrValId fold_vals[24];
    uint32_t fold_count;
} BitCollectorChain;

static int is_simple_byte_opnd(const IselCtx *ic, IrValId vid)
{
    uint16_t imm = 0;
    uint32_t psid = 0;

    if (vid == IR_VAL_NONE || vid >= ic->ir->value_count) {
        return 0;
    }

    vid = unwrap_bitcast(ic, vid);

    if (get_const_word(ic, vid, 0, &imm) || get_direct_stack_param(ic, vid, &psid)) {
        return 1;
    }

    if (ic->folded && ic->folded[vid]) {
        const IrValue *v = &ic->ir->values[vid];

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_TRUNC &&
            v->def_inst->op_count == 1u) {
            return is_simple_byte_opnd(ic, v->def_inst->ops[0]);
        }

        return 0;
    }

    return 1;
}

static IrCmpPred invert_cmp_pred(IrCmpPred pr)
{
    switch (pr) {
    case IR_CMP_EQ:
        return IR_CMP_NE;
    case IR_CMP_NE:
        return IR_CMP_EQ;
    case IR_CMP_ULT:
        return IR_CMP_UGE;
    case IR_CMP_UGE:
        return IR_CMP_ULT;
    case IR_CMP_ULE:
        return IR_CMP_UGT;
    case IR_CMP_UGT:
        return IR_CMP_ULE;
    default:
        return pr;
    }
}

static int match_carry_cond8(const IselCtx *ic, IrValId cond, int invert, CarryCond8 *out)
{
    const IrValue *cv;

    memset(out, 0, sizeof *out);
    out->cond_val = cond;

    if (cond == IR_VAL_NONE || cond >= ic->ir->value_count) {
        return 0;
    }

    cv = &ic->ir->values[cond];

    if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_BOOL &&
        cv->def_inst->op_count == 1u &&
        ir_type_bytes(ic->ir->values[cv->def_inst->ops[0]].type) == 1u &&
        is_simple_byte_opnd(ic, cv->def_inst->ops[0])) {
        IrValId src = cv->def_inst->ops[0];

        if (invert) {
            out->lda_is_imm = 1;
            out->lda_imm = 0;
            out->cmp_val = src;
        } else {
            out->lda_val = src;
            out->cmp_is_imm = 1;
            out->cmp_imm = 1;
        }

        return 1;
    }

    if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_CMP &&
        cv->def_inst->op_count == 2u) {
        const IrInst *ci = cv->def_inst;
        IrValId a = ci->ops[0];
        IrValId b = ci->ops[1];
        IrCmpPred pr = invert ? invert_cmp_pred(ci->u.cmp.pred) : ci->u.cmp.pred;
        uint16_t ca = 0;
        uint16_t cb = 0;
        int has_ca = get_const_word(ic, a, 0, &ca);
        int has_cb = get_const_word(ic, b, 0, &cb);

        if (ir_type_bytes(ic->ir->values[a].type) != 1u ||
            ir_type_bytes(ic->ir->values[b].type) != 1u ||
            !is_simple_byte_opnd(ic, a) || !is_simple_byte_opnd(ic, b)) {
            return 0;
        }

        if (pr == IR_CMP_UGE) {
            out->lda_val = a;
            out->cmp_val = b;
            return 1;
        }

        if (pr == IR_CMP_ULE) {
            out->lda_val = b;
            out->cmp_val = a;
            return 1;
        }

        if (pr == IR_CMP_UGT && has_cb && (cb & 0xFFu) < 255u) {
            out->lda_val = a;
            out->cmp_is_imm = 1;
            out->cmp_imm = (uint8_t)((cb & 0xFFu) + 1u);
            return 1;
        }

        if (pr == IR_CMP_ULT && has_cb && (cb & 0xFFu) > 0u) {
            out->lda_is_imm = 1;
            out->lda_imm = (uint8_t)((cb & 0xFFu) - 1u);
            out->cmp_val = a;
            return 1;
        }

        if (pr == IR_CMP_NE && has_cb && (cb & 0xFFu) == 0u) {
            out->lda_val = a;
            out->cmp_is_imm = 1;
            out->cmp_imm = 1;
            return 1;
        }

        if (pr == IR_CMP_NE && has_ca && (ca & 0xFFu) == 0u) {
            out->lda_val = b;
            out->cmp_is_imm = 1;
            out->cmp_imm = 1;
            return 1;
        }

        if (pr == IR_CMP_EQ && has_cb && (cb & 0xFFu) == 0u) {
            out->lda_is_imm = 1;
            out->lda_imm = 0;
            out->cmp_val = a;
            return 1;
        }

        if (pr == IR_CMP_EQ && has_ca && (ca & 0xFFu) == 0u) {
            out->lda_is_imm = 1;
            out->lda_imm = 0;
            out->cmp_val = b;
            return 1;
        }

        return 0;
    }

    if (ir_type_bytes(cv->type) == 1u && is_simple_byte_opnd(ic, cond)) {
        if (invert) {
            out->lda_is_imm = 1;
            out->lda_imm = 0;
            out->cmp_val = cond;
        } else {
            out->lda_val = cond;
            out->cmp_is_imm = 1;
            out->cmp_imm = 1;
        }

        return 1;
    }

    return 0;
}

static void emit_carry_cond8(IselCtx *ic, const CarryCond8 *cc)
{
    if (cc->lda_is_imm) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A8, mop_imm((int32_t)cc->lda_imm));
    } else {
        emit_load_byte_a8(ic, cc->lda_val);
    }

    if (cc->cmp_is_imm) {
        mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A8, mop_imm((int32_t)cc->cmp_imm));
    } else {
        emit_alu_byte_a8(ic, M65_CMP, cc->cmp_val);
    }
}

static int bit_index_from_pow2(uint16_t mask, uint32_t *out_bit)
{
    uint32_t b = 0;

    if (mask == 0u || mask > 128u || (mask & (mask - 1u)) != 0u) {
        return 0;
    }

    while ((1u << b) < mask) {
        ++b;
    }

    *out_bit = b;
    return 1;
}

static int match_bit_collector_chain(const IselCtx *ic, const IrInst *root,
                                     BitCollectorChain *out)
{
    const IrInst *cur = root;
    uint32_t bid;
    uint32_t seen_mask = 0u;
    uint32_t count = 0u;

    memset(out, 0, sizeof *out);

    if (!root || root->op != IR_SELECT || root->op_count != 3u ||
        !ir_type_is_int(root->type) || ir_type_bytes(root->type) > 2u) {
        return 0;
    }

    bid = ic->ir->values[root->result].def_block;

    while (cur && count < 8u) {
        int side;
        int matched_step = 0;

        for (side = 0; side < 2; ++side) {
            IrValId arm_v = side ? cur->ops[2] : cur->ops[1];
            IrValId base_v = side ? cur->ops[1] : cur->ops[2];
            CarryCond8 cc;
            uint16_t c_base = 0;
            uint16_t c_arm = 0;
            uint32_t bit = 0;
            const IrValue *av = &ic->ir->values[arm_v];

            if (!match_carry_cond8(ic, cur->ops[0], side, &cc)) {
                continue;
            }

            if (get_const_word(ic, base_v, 0, &c_base) && c_base == 0u &&
                get_const_word(ic, arm_v, 0, &c_arm) && bit_index_from_pow2(c_arm, &bit)) {
                if (seen_mask & (1u << bit)) {
                    return 0;
                }

                seen_mask |= (1u << bit);
                out->cond[bit] = cc;
                ++count;

                if (cur != root && out->fold_count < 24u) {
                    out->fold_vals[out->fold_count++] = cur->result;
                }

                if (ic->ir->values[cur->ops[0]].use_count == 1u &&
                    !ic->ir->values[cur->ops[0]].is_param &&
                    ic->ir->values[cur->ops[0]].def_inst &&
                    (ic->ir->values[cur->ops[0]].def_inst->op == IR_CMP ||
                     ic->ir->values[cur->ops[0]].def_inst->op == IR_BOOL) &&
                    out->fold_count < 24u) {
                    out->fold_vals[out->fold_count++] = cur->ops[0];
                }

                out->count = count;
                return (seen_mask == ((1u << count) - 1u)) ? 1 : 0;
            }

            if (!av->is_param && av->def_inst && av->def_inst->op == IR_OR &&
                av->def_inst->op_count == 2u && av->use_count == 1u && av->def_block == bid) {
                const IrInst *oi = av->def_inst;
                uint16_t cmask = 0;
                int ok_or = 0;

                if (oi->ops[0] == base_v && get_const_word(ic, oi->ops[1], 0, &cmask)) {
                    ok_or = bit_index_from_pow2(cmask, &bit);
                } else if (oi->ops[1] == base_v && get_const_word(ic, oi->ops[0], 0, &cmask)) {
                    ok_or = bit_index_from_pow2(cmask, &bit);
                }

                if (ok_or) {
                    const IrValue *bv = &ic->ir->values[base_v];

                    if (bv->is_param || !bv->def_inst || bv->def_inst->op != IR_SELECT ||
                        bv->def_block != bid || bv->use_count != 2u ||
                        (seen_mask & (1u << bit))) {
                        return 0;
                    }

                    seen_mask |= (1u << bit);
                    out->cond[bit] = cc;
                    ++count;

                    if (cur != root && out->fold_count < 24u) {
                        out->fold_vals[out->fold_count++] = cur->result;
                    }

                    if (out->fold_count < 24u) {
                        out->fold_vals[out->fold_count++] = arm_v;
                    }

                    if (ic->ir->values[cur->ops[0]].use_count == 1u &&
                        !ic->ir->values[cur->ops[0]].is_param &&
                        ic->ir->values[cur->ops[0]].def_inst &&
                        (ic->ir->values[cur->ops[0]].def_inst->op == IR_CMP ||
                         ic->ir->values[cur->ops[0]].def_inst->op == IR_BOOL) &&
                        out->fold_count < 24u) {
                        out->fold_vals[out->fold_count++] = cur->ops[0];
                    }

                    cur = bv->def_inst;
                    matched_step = 1;
                    break;
                }
            }
        }

        if (!matched_step) {
            return 0;
        }
    }

    return 0;
}

typedef struct {
    const IrInst *load;
    AddrTile tile;
    uint16_t mask;
    int high;
} PackedField;

static int match_packed_field(const IselCtx *ic, IrValId value, PackedField *field)
{
    const IrInst *inst;
    int saw_mask = 0;

    field->mask = 255u;
    field->high = 0;

    while (ic->ir->values[value].use_count == 1u) {
        uint16_t k;

        inst = ic->ir->values[value].def_inst;

        if (!inst) {
            break;
        }

        if (inst->op == IR_LOAD && inst->type == IR_U8 && inst->u.mem.access_bytes == 1u) {
            field->load = inst;
            return match_address_tile_at(ic, inst->ops[0], 1, inst, &field->tile) &&
                   (field->tile.kind == ADDR_TILE_CONST_FAR || field->tile.kind == ADDR_TILE_SYM ||
                    field->tile.kind == ADDR_TILE_SLOT ||
                    (field->tile.kind == ADDR_TILE_SYM_IDX && field->tile.is_far &&
                     ic->ir->values[inst->ops[0]].addr_space == AS_ROM && !blocks_load_motion(inst)));
        }

        if (ir_type_bytes(inst->type) != 2u) {
            break;
        }

        if (inst->op == IR_ZEXT && ir_type_bytes(ic->ir->values[inst->ops[0]].type) <= 2u) {
            value = inst->ops[0];
            continue;
        }

        if (inst->op == IR_SHL && !field->high && !saw_mask &&
            get_const_word(ic, inst->ops[1], 0, &k) && k == 8u) {
            field->high = 1;
        } else if (inst->op == IR_AND && get_const_word(ic, inst->ops[1], 0, &k) && k <= 255u) {
            field->mask &= k;
            saw_mask = 1;
        } else {
            break;
        }

        value = inst->ops[0];
    }

    return 0;
}

// The value is a parameter of the block that holds this instruction
static int joined_here(const IselCtx *ic, const IrInst *inst, IrValId value)
{
    const IrValue *v = &ic->ir->values[unwrap_bitcast(ic, value)];

    return v->is_param && v->def_block == inst->block_id;
}

// The two original ROM reads already cover both bytes of this long indexed load
static int adjacent_rom_word(const IselCtx *ic, const IrInst *word,
                             const PackedField *low, const PackedField *high)
{
    const AddrTile *a = &low->tile;
    const AddrTile *b = &high->tile;
    const IrInst *next;
    uint16_t delta;

    if (a->kind != ADDR_TILE_SYM_IDX || b->kind != ADDR_TILE_SYM_IDX ||
        a->scale != 1u || b->scale != 1u || a->index_bias || b->index_bias ||
        low->mask != UINT8_MAX || high->mask != UINT8_MAX ||
        strcmp(a->sym_name, b->sym_name) != 0) {
        return 0;
    }

    if (a->idx_val == b->idx_val && b->offset == a->offset + 1) {
        return 1;
    }

    if (a->offset != b->offset || (ic->parser && ic->parser->no_known_values) ||
        ic->ir->values[a->idx_val].type != IR_U16 ||
        unsigned_max_at(ic, a->idx_val, word->block_id) >= UINT16_MAX) {
        return 0;
    }

    next = ic->ir->values[b->idx_val].def_inst;
    return next && next->op == IR_ADD && next->ops[0] == a->idx_val &&
           next->type == IR_U16 &&
           get_const_word(ic, next->ops[1], 0, &delta) && delta == 1u;
}

static int pack_loaded_bytes(IselCtx *ic, const IrInst *word, int emit)
{
    PackedField fields[2];
    unsigned first;
    unsigned i;
    int indexed;
    const PackedField *low;

    if (word->op != IR_OR || ir_type_bytes(word->type) != 2u ||
        (ic->parser && ic->parser->no_byte_shuffles) ||
        !match_packed_field(ic, word->ops[0], &fields[0]) ||
        !match_packed_field(ic, word->ops[1], &fields[1]) ||
        fields[0].high == fields[1].high || fields[0].load->block_id != word->block_id ||
        fields[1].load->block_id != word->block_id) {
        return 0;
    }

    // Keep the source order of both reads, including volatile device bytes
    if (no_mem_clobber_between(fields[0].load, fields[1].load)) {
        first = 0;
    } else if (no_mem_clobber_between(fields[1].load, fields[0].load)) {
        first = 1;
    } else {
        return 0;
    }

    if (!no_mem_clobber_between(fields[1u - first].load, word)) {
        return 0;
    }

    indexed = fields[0].tile.kind == ADDR_TILE_SYM_IDX || fields[1].tile.kind == ADDR_TILE_SYM_IDX;
    low = &fields[fields[0].high ? 1 : 0];

    if (indexed && !adjacent_rom_word(ic, word, low, &fields[fields[0].high ? 0 : 1])) {
        return 0;
    }

    if (indexed && emit) {
        emit_tile_setup_x(ic, &low->tile);
        emit_tile_mem_op(ic, M65_LDA, MW_A16, &low->tile, 0, 0);
        emit_store_a_word(ic, word->result, 0);
        return 1;
    }

    for (i = 0; i < 2u; ++i) {
        unsigned side = first ^ i;
        const PackedField *field = &fields[side];

        if (emit) {
            int vol = (field->load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0;

            emit_tile_mem_op(ic, M65_LDA, MW_A8, &field->tile, 0, vol);

            if (field->mask != 255u) {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A8, mop_imm(field->mask));
            }

            if (i == 0 || field->high) {
                mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_ANY, mop_none());
            }
        } else {
            IrValId v = word->ops[side];

            while (v != field->load->result) {
                ic->folded[v] = 1;
                v = ic->ir->values[v].def_inst->ops[0];
            }

            ic->folded[v] = 1;
        }
    }

    if (emit) {
        emit_store_a_word(ic, word->result, 0);
    }

    return 1;
}


static const IrInst *returned_near_pointer(const IselCtx *ic, IrValId value)
{
    const IrInst *def = ic->ir->values[value].def_inst;

    if (def && def->op == IR_PTR_TO_INT && ir_type_bytes(def->type) == 4u &&
        ic->ir->values[def->ops[0]].use_count == 1u) {
        def = ic->ir->values[def->ops[0]].def_inst;
    }

    return def && def->op == IR_NEAR_TO_FAR ? def : NULL;
}

// A tiny read-only scan costs less if both comparisons read the end pointer directly
static void fold_short_scan_bound(IselCtx *ic, const IrInst *test)
{
    const IrFunc *f = ic->ir;
    IrValId bound = test->ops[1];
    const IrInst *base = f->values[unwrap_bitcast(ic, test->ops[0])].def_inst;
    IrValId source = unwrap_bitcast(ic, bound);
    const IrInst *load = f->values[source].def_inst;
    unsigned extent;
    int stepped = 0;
    AddrTile tile;

    if (!base || base->op != IR_SYM_ADDR || !base->u.sym.sym || !base->u.sym.sym->type.array ||
        base->type != IR_PTR16 || base->u.sym.offset || f->values[bound].use_count != 2u ||
        !load || load->op != IR_LOAD || load->type != IR_PTR16 || load->u.mem.access_bytes != 2u ||
        blocks_load_motion(load) || !match_load_address_tile(ic, load, 2u, ic->cur_ir_inst, &tile) ||
        tile.kind != ADDR_TILE_SYM) {
        return;
    }

    if (source != bound && (f->values[bound].def_inst->ops[0] != source ||
                            f->values[source].use_count != 1u)) {
        return;
    }

    extent = ast_type_width(NULL, base->u.sym.sym->type);

    if (!extent) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (blocks_load_motion(inst)) {
                return;
            }

            if (inst != test && inst->op == IR_CMP && inst->ops[1] == bound &&
                (inst->u.cmp.pred == IR_CMP_NE || inst->u.cmp.pred == IR_CMP_EQ)) {
                const IrInst *step = f->values[unwrap_bitcast(ic, inst->ops[0])].def_inst;

                if (step && step->op == IR_PTR_ADD && step->op_count == 1u &&
                    step->u.ptr_add.imm_offset > 0 && step->u.ptr_add.imm_offset <= 16 &&
                    extent <= 4u * (unsigned)step->u.ptr_add.imm_offset) {
                    stepped = 1;
                }
            }
        }
    }

    if (stepped) {
        ic->folded[source] = 1;
    }
}

// Both branches can use the captured operands directly when neither test moves into a hotter loop
static void mark_repeated_branch_tests(IselCtx *ic, uint32_t *branch_uses)
{
    memset(branch_uses, 0, ic->ir->value_count * sizeof *branch_uses);

    for (uint32_t bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *block = ic->ir->blocks[bi];
        const IrInst *term = block->last;
        const IrValue *condition;
        const IrInst *test;
        const IrValue *left;

        if (!term || term->op != IR_COND_BR) {
            continue;
        }

        condition = &ic->ir->values[term->ops[0]];
        test = condition->def_inst;

        if (!test || (test->op != IR_CMP && test->op != IR_BOOL) || condition->use_count != 2u ||
            block->loop_depth > ic->ir->blocks[condition->def_block]->loop_depth) {
            continue;
        }

        left = &ic->ir->values[test->ops[0]];

        if (ic->folded[left->id] || left->use_count < 2u || !ir_type_is_int(left->type)) {
            continue;
        }

        // A 32-bit sign or zero test against zero is cheap to repeat at each branch
        if (ir_type_bytes(left->type) == 4u) {
            uint16_t low;
            uint16_t high;

            // A plain nonzero test is the same as comparing against zero
            if (test->op == IR_BOOL) {
                ++branch_uses[condition->id];

                if (branch_uses[condition->id] == condition->use_count) {
                    ic->folded[condition->id] = 1;
                }

                continue;
            }

            if (test->op != IR_CMP ||
                !get_const_word(ic, test->ops[1], 0, &low) ||
                !get_const_word(ic, test->ops[1], 1, &high) || low || high) {
                continue;
            }

            switch (test->u.cmp.pred) {
            case IR_CMP_EQ:
            case IR_CMP_NE:
            case IR_CMP_SLT:
            case IR_CMP_SGE:
                break;
            default:
                continue;
            }

            ++branch_uses[condition->id];

            if (branch_uses[condition->id] == condition->use_count) {
                ic->folded[condition->id] = 1;
            }

            continue;
        }

        if (ir_type_bytes(left->type) > 2u) {
            continue;
        }

        if (test->op == IR_CMP) {
            const IrValue *right = &ic->ir->values[test->ops[1]];
            uint16_t immediate;

            if (test->u.cmp.pred > IR_CMP_UGE ||
                (!get_const_word(ic, right->id, 0, &immediate) &&
                 (ic->folded[right->id] || right->type != left->type || right->use_count < 2u))) {
                continue;
            }
        }

        ++branch_uses[condition->id];

        if (branch_uses[condition->id] == condition->use_count) {
            ic->folded[condition->id] = 1;
        }
    }
}

// A one-bit word or long shift leaves the bit shifted out in carry
static const IrInst *match_shift_carry_test(const IselCtx *ic, const IrInst *branch)
{
    const IrInst *shift = branch->prev;
    const IrValue *condition;
    const IrValue *masked;
    const IrInst *mask;
    const IrInst *count;
    uint16_t bits, other_bits;
    uint16_t wanted;
    uint32_t bytes, tested_word;

    if (branch->op != IR_COND_BR || !shift || (shift->op != IR_SHL && shift->op != IR_LSHR) ||
        !ir_type_is_int(shift->type) || (ic->parser && ic->parser->no_strength_reduction)) {
        return NULL;
    }

    bytes = ir_type_bytes(shift->type);
    wanted = shift->op == IR_SHL ? 0x8000u : 0x0001u;
    tested_word = bytes == 4u && shift->op == IR_SHL ? 1u : 0u;

    if (bytes != 2u && bytes != 4u) {
        return NULL;
    }

    condition = &ic->ir->values[branch->ops[0]];

    if (condition->use_count != 1u || condition->def_block != branch->block_id ||
        !condition->def_inst || condition->def_inst->op != IR_BOOL) {
        return NULL;
    }

    masked = &ic->ir->values[condition->def_inst->ops[0]];
    mask = masked->def_inst;
    count = get_const_def(ic, shift->ops[1]);

    if (masked->use_count != 1u || masked->def_block != branch->block_id ||
        !mask || mask->op != IR_AND || ir_type_bytes(mask->type) != bytes ||
        mask->ops[0] != shift->ops[0] ||
        !get_const_word(ic, mask->ops[1], tested_word, &bits) || bits != wanted ||
        (bytes == 4u && (!get_const_word(ic, mask->ops[1], 1u - tested_word, &other_bits) ||
                        other_bits != 0u)) ||
        !count || count->u.imm.u64 != 1u) {
        return NULL;
    }

    return mask;
}

static const IrInst *byte_product_load(const IselCtx *ic, const IrInst *product,
                                              IrValId value, AddrTile *tile)
{
    const IrInst *mask = ic->ir->values[value].def_inst;
    const IrInst *load;
    uint16_t bits;
    uint32_t source_bytes;

    if (!mask || mask->block_id != product->block_id ||
        ir_type_bytes(mask->type) != 2u || ic->ir->values[value].use_count != 1u) {
        return NULL;
    }

    if (mask->op == IR_ZEXT && ic->ir->values[mask->ops[0]].type == IR_U8) {
        source_bytes = 1u;
    } else if (mask->op == IR_AND && get_const_word(ic, mask->ops[1], 0, &bits) && bits == UINT8_MAX) {
        source_bytes = 2u;
    } else {
        return NULL;
    }

    load = ic->ir->values[mask->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->block_id != product->block_id ||
        load->u.mem.access_bytes != source_bytes || ic->ir->values[load->result].use_count != 1u ||
        blocks_load_motion(load) || !no_mem_clobber_between(load, product) ||
        !match_load_address_tile(ic, load, 1u, product, tile) ||
        (tile->kind != ADDR_TILE_SYM && tile->kind != ADDR_TILE_SLOT &&
         (tile->kind != ADDR_TILE_SYM_IDX || tile->scale != 1u || tile->index_bias))) {
        return NULL;
    }

    return load;
}

// Read a byte and its neighbour in one instruction when both bytes are inside a ROM symbol
static int packed_sample_tile(const IselCtx *ic, const IrInst *load, AddrTile *tile,
                              int32_t *word_offset, int high_lane)
{
    const IrInst *address = ic->ir->values[load->ops[0]].def_inst;
    const IrInst *base = address;
    const Symbol *symbol;
    uint32_t stride, span;
    uint64_t top = 0;

    if (!address || address->addr_space != AS_ROM || load->u.mem.access_bytes != 1u ||
        blocks_load_motion(load) ||
        !match_address_tile_at(ic, load->ops[0], 1u, load, tile) || tile->index_bias ||
        (tile->kind != ADDR_TILE_SYM_IDX && tile->kind != ADDR_TILE_SYM)) {
        return 0;
    }

    while (base && base->op == IR_PTR_ADD) {
        base = ic->ir->values[base->ops[0]].def_inst;
    }

    if (!base || base->op != IR_SYM_ADDR || !base->u.sym.sym || !ic->parser) {
        return 0;
    }

    symbol = base->u.sym.sym;
    span = ast_type_width(ic->parser, symbol->type);
    stride = tile->kind == ADDR_TILE_SYM_IDX ? tile->scale : 0;

    if (stride) {
        uint64_t index = unsigned_max_at(ic, tile->idx_val, load->block_id);

        if (index > UINT16_MAX) {
            return 0;
        }

        top = index * stride;
    }

    if (high_lane && tile->offset > 0 && top + (uint32_t)tile->offset + 1u <= span) {
        *word_offset = -1;
        return 1;
    }

    if (tile->offset >= 0 && top + (uint32_t)tile->offset + 2u <= span) {
        *word_offset = 0;
        return 1;
    }

    if (tile->offset > 0 && top + (uint32_t)tile->offset + 1u <= span) {
        *word_offset = -1;
        return 1;
    }

    return 0;
}

static const IrInst *hardware_mul_addend(const IselCtx *ic, const IrInst *sum, unsigned *other)
{
    if (sum->op != IR_ADD || ir_type_bytes(sum->type) != 2u) {
        return NULL;
    }

    for (unsigned i = 0; i < 2u; ++i) {
        unsigned side = 1u - i;
        const IrValue *value = &ic->ir->values[sum->ops[side]];
        const IrInst *mul = value->def_inst;

        AddrTile tile;

        if (!mul || value->use_count != 1u || mul->block_id != sum->block_id ||
            !no_mem_clobber_between(mul, sum)) {
            continue;
        }

        if (mul->op == IR_PACKED_MUL ||
            (mul->op == IR_MUL && !ic->mf->is_interrupt &&
             ic->ir->blocks[sum->block_id]->loop_depth &&
             (!ic->parser || !ic->parser->no_strength_reduction) &&
             ic->folded[mul->ops[0]] && ic->folded[mul->ops[1]] &&
             byte_product_load(ic, sum, mul->ops[0], &tile) &&
             byte_product_load(ic, sum, mul->ops[1], &tile))) {
            *other = !side;
            return mul;
        }
    }

    return NULL;
}

static const IrInst *wide_boolean_mask(const IselCtx *ic, const IrInst *test)
{
    const IrValue *value = &ic->ir->values[test->ops[0]];
    const IrInst *mask = value->def_inst;
    const IrInst *literal;
    unsigned full = 0, partial = 0;

    if (!mask || mask->op != IR_AND || value->use_count != 1u ||
        !ir_type_is_int(mask->type) || ir_type_bytes(mask->type) <= 2u ||
        !no_mem_clobber_between(mask, test)) {
        return NULL;
    }

    literal = get_const_def(ic, mask->ops[1]);

    if (!literal) {
        return NULL;
    }

    for (uint32_t word = 0; word < type_word_count(mask->type); ++word) {
        uint16_t bits = const_word(literal, word);

        full += bits == UINT16_MAX;
        partial += bits && bits != UINT16_MAX;
    }

    return full && partial == 1u ? literal : NULL;
}

static void emit_wide_mask_branch(IselCtx *ic, const IrInst *mask, const IrInst *literal, MirBlock *target)
{
    int first_word = 1;
    uint32_t partial_word = 0;

    for (uint32_t word = 0; word < type_word_count(mask->type); ++word) {
        uint16_t bits = const_word(literal, word);

        if (bits == UINT16_MAX) {
            if (first_word) {
                emit_load_word_a(ic, mask->ops[0], word);
                first_word = 0;
            } else {
                emit_alu_word(ic, M65_ORA, mask->ops[0], word);
            }
        } else if (bits) {
            partial_word = word;
        }
    }

    // Any set bit in the whole words makes the partial word unnecessary
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
    emit_load_word_a(ic, mask->ops[0], partial_word);
    mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm(const_word(literal, partial_word)));
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(target->id));
}

// Return the negate a near pointer step subtracts instead of adding, or NULL
static const IrInst *negated_pointer_step(const IselCtx *ic, const IrInst *inst)
{
    const IrValue *base;
    const IrValue *step;
    const IrInst *neg;

    if (inst->op != IR_PTR_ADD || inst->type != IR_PTR16 || inst->op_count != 2u ||
        inst->u.ptr_add.scale != 1u || inst->addr_space == AS_ROM) {
        return NULL;
    }

    base = &ic->ir->values[inst->ops[0]];
    step = &ic->ir->values[inst->ops[1]];
    neg = step->def_inst;

    // A named array base can index by the step itself, so leave those to the address tiles
    if (base->def_inst && base->def_inst->op == IR_SYM_ADDR) {
        return NULL;
    }

    if (step->is_param || !neg || neg->op != IR_NEG || ir_type_bytes(neg->type) != 2u ||
        step->use_count != 1u || inst->ops[0] == neg->ops[0]) {
        return NULL;
    }

    return neg;
}

// Fold a single-use negate into the pointer step that consumes it, so it becomes one subtract
static void mark_negated_pointer_steps(IselCtx *ic)
{
    uint32_t bi;

    if (ic->parser && ic->parser->no_body_optimizations) {
        return;
    }

    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrInst *inst;

        for (inst = ic->ir->blocks[bi]->first; inst; inst = inst->next) {
            const IrInst *neg = negated_pointer_step(ic, inst);

            if (!neg || ic->folded[inst->result] || ic->folded[neg->result] ||
                ic->folded[neg->ops[0]] || ic->folded[inst->ops[0]] ||
                (ic->byte_only && ic->byte_only[neg->result])) {
                continue;
            }

            ic->folded[neg->result] = 1;
        }
    }
}

// A slot below eight selects the same bit in either byte of a word
static IrValId bit_slot(const IselCtx *ic, const IrInst *inst, int *high)
{
    const IrValue *values = ic->ir->values;
    const IrInst *shift = values[inst->ops[1]].def_inst;
    const IrInst *index;
    IrValId slot;
    uint16_t k;

    if (!shift || shift->op != IR_SHL || shift->type != IR_U16 ||
        shift->block_id != inst->block_id || values[shift->result].use_count != 1u ||
        !get_const_word(ic, shift->ops[0], 0, &k) || k != 1u) {
        return IR_VAL_NONE;
    }

    slot = shift->ops[1];
    index = values[slot].def_inst;
    *high = index && (index->op == IR_OR || index->op == IR_ADD) &&
            index->type == IR_U16 && get_const_word(ic, index->ops[1], 0, &k) && k == 8u;

    if (*high) {
        slot = index->ops[0];
    }

    return values[slot].type == IR_U16 && unsigned_max_at(ic, slot, shift->block_id) < 8u
        ? slot : IR_VAL_NONE;
}

static void mark_bit_pairs(IselCtx *ic)
{
    uint8_t *halves = NULL;

    // Only pay for the full word table when both halves are needed
    for (int pass = 0; pass < 2; ++pass) {
        for (uint32_t bi = 0; bi < ic->ir->block_count; ++bi) {
            const IrBlock *block = ic->ir->blocks[bi];

            for (const IrInst *inst = block->first; inst; inst = inst->next) {
                IrValId slot;
                int high;

                if (inst->op != IR_OR || inst->type != IR_U16 || ic->folded[inst->result] ||
                    ic->folded[inst->ops[0]] || ic->folded[inst->ops[1]]) {
                    continue;
                }

                slot = bit_slot(ic, inst, &high);

                if (slot == IR_VAL_NONE || ic->folded[slot]) {
                    continue;
                }

                if (!halves) {
                    halves = calloc(ic->ir->value_count, sizeof *halves);

                    if (!halves) {
                        return;
                    }
                }

                if (!pass) {
                    halves[slot] |= 1u << high;
                } else if (halves[slot] == 3u) {
                    const IrInst *shift = ic->ir->values[inst->ops[1]].def_inst;
                    IrValId index = shift->ops[1];

                    ic->folded[shift->result] = 1;

                    if (high && ic->ir->values[index].use_count == 1u) {
                        ic->folded[index] = 1;
                    }
                }
            }
        }

        if (!halves) {
            return;
        }
    }

    free(halves);
}

static int emit_bit_pair_operand(IselCtx *ic, const IrInst *inst)
{
    AddrTile tile = {0};
    int high;

    tile.idx_val = bit_slot(ic, inst, &high);

    if (tile.idx_val == IR_VAL_NONE) {
        return 0;
    }

    if (!ic->word_bits) {
        uint8_t bytes[32] = {0};

        for (unsigned i = 0; i < 16; ++i) {
            bytes[2 * i + i / 8] = (uint8_t)(1u << (i % 8));
        }

        ic->word_bits = add_shift_table(ic, bytes, sizeof bytes);
    }

    tile.kind = ADDR_TILE_SYM_IDX;
    tile.scale = 2;
    tile.share_scaled_value = 1;
    tile.reuse_header_index = 1;
    emit_tile_setup_x(ic, &tile);
    emit_load_word_a(ic, inst->ops[0], 0);
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_LONG_X, MW_A16, mop_sym(ic->word_bits, high * 16, 0, 1));
    emit_store_a_word(ic, inst->result, 0);
    return 1;
}

static void mark_folded_insts(IselCtx *ic)
{
    uint32_t bi;
    uint32_t nv = ic->ir->value_count;
    uint32_t *non_addr_uses = calloc(nv ? nv : 1u, sizeof *non_addr_uses);

    if (!non_addr_uses) {
        fputs("zicc: out of memory in mark_folded_insts\n", stderr);
        exit(EXIT_FAILURE);
    }

    // 1a. Mark cmp/bool->br and (x & imm)==0 -> BIT #imm before load->ALU folding
    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *b = ic->ir->blocks[bi];
        const IrInst *inst;

        const IrInst *carry_mask = b->last ? match_shift_carry_test(ic, b->last) : NULL;

        if (carry_mask) {
            ic->folded[carry_mask->result] = 1;
            ic->folded[b->last->ops[0]] = 1;
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (bi == 0 && inst->op == IR_CMP &&
                (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)) {
                fold_short_scan_bound(ic, inst);
            }

            if (inst->op == IR_RET && inst->op_count && ic->ir->values[inst->ops[0]].use_count == 1u) {
                const IrInst *near = returned_near_pointer(ic, inst->ops[0]);

                if (near) {
                    ic->folded[near->result] = 1;
                    ic->folded[inst->ops[0]] = 1;
                }
            }

            if (inst->op == IR_SHL) {
                AddrTile tile;

                if (match_indexed_long_shift(ic, inst, &tile)) {
                    ic->folded[inst->ops[0]] = 1;
                }
            }

            // Only function addresses still used after direct-call folding need an adapter
            if (inst->op == IR_SYM_ADDR && inst->u.sym.is_func_adapter && inst->u.sym.sym) {
                inst->u.sym.sym->adapter_used = 1;
            }

            // Same-width integer/pointer casts (e.g. u16 <-> i16, ptr16 <-> u16) share vregs
            if ((inst->op == IR_ZEXT || inst->op == IR_SEXT || inst->op == IR_TRUNC ||
                 inst->op == IR_PTR_TO_INT || inst->op == IR_INT_TO_PTR) &&
                inst->op_count == 1u) {
                uint32_t sb = ir_type_bytes(ic->ir->values[inst->ops[0]].type);
                uint32_t db = ir_type_bytes(inst->type);

                if (sb == db && db >= 2u &&
                    ((ic->ir->values[inst->ops[0]].type != IR_PTR24 && inst->type != IR_PTR24) ||
                     (inst->op == IR_PTR_TO_INT &&
                      ic->ir->values[inst->ops[0]].type == IR_PTR24))) {
                    ic->folded[inst->result] = 1;
                }
            }

            if ((inst->op == IR_CMP || inst->op == IR_BOOL) &&
                ic->ir->values[inst->result].use_count == 1u) {
                const IrInst *scan = inst->next;

                while (scan && (scan->op == IR_CONST || scan->op == IR_NOP)) {
                    scan = scan->next;
                }

                if (scan && scan->op == IR_COND_BR && scan->ops[0] == inst->result) {
                    ic->folded[inst->result] = 1;

                    if (inst->op == IR_BOOL) {
                        const IrValue *source = &ic->ir->values[inst->ops[0]];
                        uint16_t mask;
                        AddrTile tile;

                        if (source->type == IR_U8 && source->use_count == 1u &&
                            source->def_block == bi && source->def_inst &&
                            source->def_inst->op == IR_AND &&
                            no_mem_clobber_between(source->def_inst, inst) &&
                            get_const_word(ic, source->def_inst->ops[1], 0, &mask)) {
                            const IrValue *input = &ic->ir->values[source->def_inst->ops[0]];

                            ic->folded[source->id] = 1;

                            if (input->use_count == 1u && input->def_inst &&
                                input->def_inst->op == IR_TRUNC &&
                                ic->ir->values[input->def_inst->ops[0]].type == IR_I8) {
                                ic->folded[input->id] = 1;
                            }
                        } else if (wide_boolean_mask(ic, inst) || member_byte_test_tile(ic, inst, &tile)) {
                            ic->folded[source->id] = 1;
                        }
                    }
                }
            }

            // Single-use (x & imm) == 0 / != 0 -> BIT #imm
            if (inst->op == IR_CMP &&
                (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE) &&
                ir_type_bytes(ic->ir->values[inst->ops[0]].type) <= 2u) {
                uint16_t zval = 0;

                if (get_const_word(ic, inst->ops[1], 0, &zval) && zval == 0u) {
                    const IrValue *lv = &ic->ir->values[inst->ops[0]];

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_AND &&
                        lv->use_count == 1u && lv->def_block == bi &&
                        get_const_word(ic, lv->def_inst->ops[1], 0, &zval)) {
                        ic->folded[inst->ops[0]] = 1;
                    }
                }
            }

            // Single-use ~b < a / a > ~b / ~b >= a / a <= ~b -> clc; adc; bcs/bcc
            if (inst->op == IR_CMP && ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 2u &&
                ic->folded[inst->result]) {
                IrCmpPred pr = inst->u.cmp.pred;

                if (pr == IR_CMP_ULT || pr == IR_CMP_UGE ||
                    pr == IR_CMP_UGT || pr == IR_CMP_ULE) {
                    int not_on_lhs = (pr == IR_CMP_ULT || pr == IR_CMP_UGE);
                    IrValId nv_id = not_on_lhs ? inst->ops[0] : inst->ops[1];
                    IrValId a_v = not_on_lhs ? inst->ops[1] : inst->ops[0];
                    IrValId b_v = IR_VAL_NONE;
                    const IrValue *nv_val = &ic->ir->values[nv_id];

                    if (!nv_val->is_param && nv_val->def_inst && nv_val->use_count == 1u &&
                        nv_val->def_block == bi) {
                        const IrInst *nd = nv_val->def_inst;

                        if (nd->op == IR_NOT) {
                            b_v = nd->ops[0];
                        } else if (nd->op == IR_XOR && nd->op_count == 2u) {
                            uint16_t kc = 0;

                            if (get_const_word(ic, nd->ops[1], 0, &kc) && kc == 0xFFFFu) {
                                b_v = nd->ops[0];
                            } else if (get_const_word(ic, nd->ops[0], 0, &kc) && kc == 0xFFFFu) {
                                b_v = nd->ops[1];
                            }
                        }
                    }

                    if (b_v != IR_VAL_NONE) {
                        const IrInst *cbr = inst->next;

                        ic->folded[nv_id] = 1;

                        while (cbr && (cbr->op == IR_CONST || cbr->op == IR_NOP)) {
                            cbr = cbr->next;
                        }

                        if (cbr && cbr->op == IR_COND_BR && cbr->ops[0] == inst->result) {
                            int want_c = (pr == IR_CMP_ULT || pr == IR_CMP_UGT);
                            IrBlockId nc_bid = want_c ? cbr->u.cond_br.false_target
                                                      : cbr->u.cond_br.true_target;
                            const IrBlock *nc_b = ic->ir->blocks[nc_bid];

                            if (nc_b->pred_count == 1u) {
                                const IrInst *si;

                                for (si = nc_b->first; si; si = si->next) {
                                    if (si->op == IR_ADD && si->op_count == 2u &&
                                        ir_type_bytes(si->type) == 2u &&
                                        ((si->ops[0] == a_v && si->ops[1] == b_v) ||
                                         (si->ops[0] == b_v && si->ops[1] == a_v))) {
                                        ic->folded[si->result] = 1;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Identify values whose consumers can use the native byte width
    mark_byte_only_values(ic);

    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrInst *inst;

        for (inst = ic->ir->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t side;

            if (!match_low_byte_math(ic, inst, inst->next)) {
                continue;
            }

            for (side = 0; side < 2u; ++side) {
                const IrValue *value = &ic->ir->values[inst->ops[side]];

                if (value->def_inst->op == IR_CONST) {
                    continue;
                }

                IrValId raw = value->def_inst->ops[0];
                const IrValue *input = &ic->ir->values[raw];

                if (value->use_count == 1u) {
                    ic->folded[value->id] = 1;

                    if (input->use_count == 1u && input->def_inst &&
                        (input->def_inst->op == IR_LOAD || input->def_inst->op == IR_TRUNC)) {
                        ic->byte_only[raw] = 1;
                    }
                }
            }
        }
    }

    // 1a3. Mark branchless bit-collector IR_SELECT chains (scanning backward for maximal chains)
    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *b = ic->ir->blocks[bi];
        const IrInst *inst;

        for (inst = b->last; inst; inst = inst->prev) {
            if (inst->op == IR_SELECT && !ic->folded[inst->result]) {
                BitCollectorChain chain;

                if (match_bit_collector_chain(ic, inst, &chain)) {
                    uint32_t k;

                    for (k = 0; k < chain.fold_count; ++k) {
                        ic->folded[chain.fold_vals[k]] = 1;
                    }

                    for (k = 0; k < chain.count; ++k) {
                        IrValId ops[2] = {chain.cond[k].lda_val, chain.cond[k].cmp_val};
                        int j;

                        for (j = 0; j < 2; ++j) {
                            IrValId ov = ops[j];

                            if (ov != IR_VAL_NONE && ov < nv) {
                                const IrValue *ovv = &ic->ir->values[ov];

                                if (!ovv->is_param && ovv->def_inst &&
                                    ovv->def_inst->op == IR_TRUNC && ovv->use_count == 1u &&
                                    ovv->def_block == bi &&
                                    ir_type_bytes(ic->ir->values[ovv->def_inst->ops[0]].type) >=
                                        2u) {
                                    ic->folded[ov] = 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 1b. Mark single-use non-volatile loads folded into non-folded ALU ops or 1-byte stores/cmps
    for (bi = 0; bi < ic->ir->block_count; ++bi) {
        const IrBlock *b = ic->ir->blocks[bi];
        const IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_LOAD && inst->result != IR_VAL_NONE && rereads_shared_global(ic, inst)) {
                ic->folded[inst->result] = 1;
            }

            if (inst->op == IR_NOT) {
                IrValId index;
                uint32_t width;

                if (match_complemented_byte_table(ic, inst, &index, &width)) {
                    ic->folded[inst->ops[0]] = 1;
                }
            }

            if (inst->op == IR_CRC8) {
                AddrTile tile;

                if (match_crc_input_load(ic, inst, &tile)) {
                    ic->folded[inst->ops[2]] = 1;
                }
            }

            if ((inst->op == IR_LSHR || inst->op == IR_ASHR) && ir_type_bytes(inst->type) == 4u) {
                AddrTile tile;
                uint16_t count;

                if (get_const_word(ic, inst->ops[1], 0, &count) && count >= 7u && count <= 15u &&
                    (!ic->parser || !ic->parser->no_byte_shuffles) &&
                    is_foldable_alu_load_size(ic, inst->ops[0], inst, 4u, &tile) &&
                    (tile.kind == ADDR_TILE_SLOT || tile.kind == ADDR_TILE_SYM || tile.kind == ADDR_TILE_CONST_FAR)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                }
            }

            // Add a stable far base directly from its two words after scaling the index
            if (inst->op == IR_PTR_ADD && inst->type == IR_PTR24 && inst->op_count == 2u &&
                inst->u.ptr_add.scale > 1u && !ic->folded[inst->result] &&
                (!ic->parser || !ic->parser->no_indexed_operands)) {
                AddrTile tile;

                if (is_foldable_alu_load_size(ic, inst->ops[0], inst, 4u, &tile) &&
                    tile.kind == ADDR_TILE_SYM) {
                    ic->folded[inst->ops[0]] = 1;
                }
            }

            // A fixed long operand can supply both halves directly to a comparison
            if (inst->op == IR_CMP && ir_type_is_int(ic->ir->values[inst->ops[0]].type) &&
                ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 4u &&
                (!ic->folded[inst->result] || (inst->next && inst->next->op == IR_COND_BR &&
                                                inst->next->ops[0] == inst->result))) {
                uint32_t side;

                for (side = 0; side < 2u; ++side) {
                    AddrTile tile;

                    if (is_foldable_alu_load_size(ic, inst->ops[side], inst, 4u, &tile) &&
                        (tile.kind == ADDR_TILE_SLOT || tile.kind == ADDR_TILE_SYM ||
                         tile.kind == ADDR_TILE_CONST_FAR)) {
                        ic->folded[unwrap_bitcast(ic, inst->ops[side])] = 1;
                    }
                }
            }

            // Fold single-use 1-byte load(s) into native M8 byte ALU (add/sub/and/or/xor)
            if (!ic->folded[inst->result] &&
                (inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_AND ||
                 inst->op == IR_OR || inst->op == IR_XOR) &&
                inst->type == IR_U8 && ic->byte_only && ic->byte_only[inst->result]) {
                AddrTile t0;
                AddrTile t1;
                int f0 = is_foldable_byte_load(ic, inst->ops[0], inst, &t0);
                int f1 = is_foldable_byte_load(ic, inst->ops[1], inst, &t1);

                if (f0 && f1 && inst->op != IR_SUB &&
                    (!tile_needs_pre_setup(&t0) || !tile_needs_pre_setup(&t1) || tiles_share_index(&t0, &t1) ||
                     (tile_uses_x(&t0) && tile_uses_y_var(&t1)) ||
                     (tile_uses_y_var(&t0) && tile_uses_x(&t1)))) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                    ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                } else if (f0) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                } else if (f1 && (inst->op != IR_SUB || !tile_needs_pre_setup(&t1))) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                }
            }

            if (inst->op == IR_XOR && inst->type == IR_I1) {
                AddrTile tile;
                const IrInst *load = match_word_not_load(ic, inst, &tile);

                if (load) {
                    ic->folded[load->result] = 1;
                    ic->folded[inst->ops[0]] = 1;
                }
            }

            if (inst->op == IR_CALL) {
                for (uint32_t arg = 0; arg < inst->u.call.args.count; ++arg) {
                    IrValId value = inst->u.call.args.items[arg];
                    AddrTile tile;

                    // Bank-specialized entries take only pointers and words
                    if ((!inst->u.call.arg_sizes || !inst->u.call.arg_sizes[arg]) &&
                        match_loaded_wide_argument(ic, inst, value, &tile)) {
                        ic->folded[value] = 1;
                    }
                }
            }

            // Compare two array bytes using the same scaled index once
            if (inst->op == IR_CMP && (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)) {
                AddrTile lhs, rhs;

                if (is_foldable_byte_load(ic, inst->ops[0], inst, &lhs) &&
                    is_foldable_byte_load(ic, inst->ops[1], inst, &rhs) && tiles_share_index(&lhs, &rhs)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                    ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                }
            }

            // Compare two promoted unsigned bytes without materializing their word masks
            if (inst->op == IR_CMP &&
                (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE) &&
                ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 2u) {
                uint32_t side;
                int can_fold = 1;

                for (side = 0; side < 2u; ++side) {
                    const IrValue *value = &ic->ir->values[inst->ops[side]];
                    uint16_t mask = 0;

                    if (value->is_param || !value->def_inst || value->def_inst->op != IR_AND ||
                        value->use_count != 1u || value->def_block != bi ||
                        !get_const_word(ic, value->def_inst->ops[1], 0, &mask) ||
                        mask != 0x00FFu) {
                        can_fold = 0;
                        break;
                    }
                }

                if (can_fold) {
                    ic->folded[inst->ops[0]] = 1;
                    ic->folded[inst->ops[1]] = 1;
                }
            }

            // Fold single-use 1-byte load into native M8 IR_CMP
            if (inst->op == IR_CMP && !ic->folded[inst->result] &&
                ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 1u &&
                !ic->folded[inst->ops[0]]) {
                IrType ot = ic->ir->values[inst->ops[0]].type;
                IrCmpPred pr = inst->u.cmp.pred;

                if (pr == IR_CMP_EQ || pr == IR_CMP_NE ||
                    (ot != IR_I8 &&
                     (pr == IR_CMP_ULT || pr == IR_CMP_ULE ||
                      pr == IR_CMP_UGT || pr == IR_CMP_UGE))) {
                    IrValId a = (pr == IR_CMP_UGT || pr == IR_CMP_ULE) ? inst->ops[1] : inst->ops[0];
                    IrValId bv = (pr == IR_CMP_UGT || pr == IR_CMP_ULE) ? inst->ops[0] : inst->ops[1];
                    AddrTile tile;

                    if (is_foldable_byte_load(ic, a, inst, &tile)) {
                        ic->folded[unwrap_bitcast(ic, a)] = 1;
                    } else {
                        const IrValue *av = &ic->ir->values[a];

                        if (!av->is_param && av->def_inst && av->def_inst->op == IR_TRUNC &&
                            av->use_count == 1u && av->def_block == bi &&
                            ir_type_bytes(ic->ir->values[av->def_inst->ops[0]].type) >= 2u) {
                            IrValId inner = av->def_inst->ops[0];
                            const IrValue *iv = &ic->ir->values[inner];
                            uint16_t sh = 0;

                            ic->folded[a] = 1;

                            if (!iv->is_param && iv->def_inst && iv->def_inst->op == IR_LSHR &&
                                iv->def_inst->op_count == 2u && iv->use_count == 1u &&
                                iv->def_block == bi && ir_type_bytes(iv->type) == 2u &&
                                get_const_word(ic, iv->def_inst->ops[1], 0, &sh) && sh == 8u) {
                                ic->folded[inner] = 1;
                            }

                            if (is_foldable_byte_load(ic, bv, inst, &tile) &&
                                !tile_needs_pre_setup(&tile)) {
                                ic->folded[unwrap_bitcast(ic, bv)] = 1;
                            }
                        } else if (is_foldable_byte_load(ic, bv, inst, &tile) &&
                                   !tile_needs_pre_setup(&tile)) {
                            ic->folded[unwrap_bitcast(ic, bv)] = 1;
                        }
                    }
                }
            }

            // Fold single-use 1-byte load into IR_BOOL / IR_COND_BR
            if (inst->op == IR_BOOL && !ic->folded[inst->result] &&
                ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 1u) {
                AddrTile tile;

                if (is_foldable_byte_load(ic, inst->ops[0], inst, &tile)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                }
            } else if (inst->op == IR_COND_BR &&
                       ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 1u &&
                       !ic->folded[inst->ops[0]]) {
                const IrValue *cv = &ic->ir->values[inst->ops[0]];

                if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_LOAD &&
                    cv->def_block == bi && cv->use_count == 1u) {
                    AddrTile tile;

                    const IrInst *load = cv->def_inst;

                    // An adjacent volatile read can set the branch flags without a scratch copy
                    if (is_foldable_byte_load(ic, inst->ops[0], inst, &tile) ||
                        (load->next == inst && load->u.mem.access_bytes == 1u &&
                         (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                         match_load_address_tile(ic, load, 1u, inst, &tile) &&
                         (tile.kind == ADDR_TILE_SYM || tile.kind == ADDR_TILE_CONST_FAR))) {
                        ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                    }
                }
            }

            if (!ic->folded[inst->result] &&
                (inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_AND ||
                 inst->op == IR_OR || inst->op == IR_XOR) &&
                ir_type_bytes(inst->type) == 2u) {
                AddrTile tile;
                int comm = (inst->op != IR_SUB);
                uint16_t c1 = 0;
                int small_inc = (inst->op == IR_ADD && get_const_word(ic, inst->ops[1], 0, &c1) &&
                                 (c1 == 1u || c1 == 2u || c1 == 0xFFFFu || c1 == 0xFFFEu));

                const IrInst *store = inst->next;
                const IrInst *old = ic->ir->values[inst->ops[0]].def_inst;

                // Keep the destination index set up for the store after a read-modify-write
                if (comm && !small_inc && store && store->op == IR_STORE && store->ops[1] == inst->result &&
                    old && old->op == IR_LOAD && store->ops[0] == old->ops[0] &&
                    is_foldable_alu_load(ic, inst->ops[0], inst, &tile) && tile.kind == ADDR_TILE_SYM_IDX &&
                    tile.scale == 1u && !tile.is_far && is_foldable_alu_load(ic, inst->ops[1], inst, &tile) &&
                    tile.kind == ADDR_TILE_SYM_IDX && tile.is_far) {
                    ic->folded[inst->ops[0]] = 1;
                } else if (is_foldable_alu_load(ic, inst->ops[1], inst, &tile)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                } else if (comm && !small_inc && is_foldable_alu_load(ic, inst->ops[0], inst, &tile)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                }
            }

            // A 32-bit sum can read one loaded operand word by word straight from memory
            if ((inst->op == IR_ADD || inst->op == IR_SUB) && ir_type_bytes(inst->type) == 4u &&
                !ic->folded[inst->result] && ir_type_is_int(inst->type) &&
                !ic->folded[inst->ops[0]] && !ic->folded[inst->ops[1]] &&
                inst->ops[0] != inst->ops[1]) {
                for (uint32_t side = 0; side < 2u; ++side) {
                    AddrTile tile;

                    if (is_foldable_alu_load_size(ic, inst->ops[side], inst, 4u, &tile) &&
                        is_wide_sum_tile(&tile)) {
                        ic->folded[inst->ops[side]] = 1;
                        break;
                    }
                }
            }

            // Read each stack word as the carry chain needs it
            if ((inst->op == IR_ADD || inst->op == IR_SUB) && ir_type_bytes(inst->type) == 4u) {
                for (uint32_t side = 0; side < 2u; ++side) {
                    IrValId operand = inst->ops[side];
                    const IrValue *value = &ic->ir->values[operand];
                    const IrInst *load = value->def_inst;

                    if (!value->is_param && value->use_count == 1u && value->def_block == bi &&
                        load && load->op == IR_SLOT_LOAD && !blocks_load_motion(load) &&
                        no_mem_clobber_between(load, inst)) {
                        ic->folded[operand] = 1;
                    }
                }
            }

            if (inst->op == IR_MUL && !ic->folded[inst->result]) {
                int factor = two_bit_factor(ic, inst);
                AddrTile tile;

                if (factor >= 0 && is_foldable_alu_load(ic, inst->ops[1 - factor], inst, &tile) &&
                    (tile.kind == ADDR_TILE_SYM || tile.kind == ADDR_TILE_SLOT)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[1 - factor])] = 1;
                }

                if (factor < 0 && !ic->mf->is_interrupt &&
                    (!ic->parser || !ic->parser->no_strength_reduction) && ir_type_bytes(inst->type) == 2u) {
                    const IrInst *lhs = byte_product_load(ic, inst, inst->ops[0], &tile);
                    const IrInst *rhs = byte_product_load(ic, inst, inst->ops[1], &tile);

                    if (lhs && rhs) {
                        ic->folded[inst->ops[0]] = 1;
                        ic->folded[inst->ops[1]] = 1;
                        ic->folded[lhs->result] = 1;
                        ic->folded[rhs->result] = 1;
                    }
                }
            }

            if (inst->op == IR_LOAD && ir_type_bytes(inst->type) == 1u) {
                const IrValue *sample = &ic->ir->values[inst->result];
                AddrTile tile;
                int32_t word_offset;
                uint32_t products[2] = {0, 0};

                if (sample->use_count && packed_sample_tile(ic, inst, &tile, &word_offset, 0)) {
                    for (const IrInst *use = inst->next; use; use = use->next) {
                        if (use->op == IR_PACKED_MUL && use->ops[0] == inst->result) {
                            const IrInst *lane = get_const_def(ic, use->ops[2]);

                            ++products[lane->u.imm.u64 != 0];
                        }
                    }

                    if (products[0] + products[1] == sample->use_count) {
                        int high_lane = products[1] != 0;

                        // Keep the masked word in scratch when another product would reread ROM
                        if (products[high_lane] >= 2u && products[high_lane] == sample->use_count &&
                            packed_sample_tile(ic, inst, &tile, &word_offset, high_lane)) {
                            ic->packed_sample_lane[inst->result] = (uint8_t)(high_lane + 1);
                        } else {
                            ic->folded[inst->result] = 1;
                        }
                    }
                }
            }

            // Fold single-use pure 16-bit RHS into indexed IR_STORE (arr[i] = x +/- c)
            if (inst->op == IR_STORE && (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0) {
                uint32_t bytes = inst->u.mem.access_bytes
                                     ? inst->u.mem.access_bytes
                                     : ir_type_bytes(ic->ir->values[inst->ops[1]].type);
                AddrTile st_tile;

                if (bytes == 1u &&
                    match_address_tile_at(ic, inst->ops[0], 1u, inst, &st_tile) &&
                    st_tile.kind == ADDR_TILE_SYM_IDX && st_tile.scale > 1u) {
                    AddrTile vt;

                    if (is_foldable_byte_load(ic, inst->ops[1], inst, &vt) &&
                        vt.kind == ADDR_TILE_SYM_IDX && vt.scale == 1u &&
                        !vt.is_far && !vt.is_zp && !vt.index_bias) {
                        ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                    }
                } else if (bytes == 2u &&
                    match_address_tile_at(ic, inst->ops[0], 2u, inst, &st_tile) &&
                    st_tile.kind == ADDR_TILE_SYM_IDX && !st_tile.prefer_y) {
                    IrValId u = unwrap_bitcast(ic, inst->ops[1]);
                    const IrValue *uv = &ic->ir->values[u];
                    unsigned other;

                    if (!uv->is_param && uv->def_inst && uv->use_count == 1u &&
                        uv->def_block == bi && !ic->folded[u] && ir_type_bytes(uv->type) == 2u &&
                        (uv->def_inst->op == IR_ADD || uv->def_inst->op == IR_SUB ||
                         uv->def_inst->op == IR_AND || uv->def_inst->op == IR_OR ||
                         uv->def_inst->op == IR_XOR) &&
                        !hardware_mul_addend(ic, uv->def_inst, &other) &&
                        !ic->folded[unwrap_bitcast(ic, uv->def_inst->ops[0])] &&
                        !ic->folded[unwrap_bitcast(ic, uv->def_inst->ops[1])]) {
                        ic->folded[u] = 1;
                    }
                }
            }

            // Fold single-use non-indexed 2-byte memory loads into 16-bit IR_CMP
            if (inst->op == IR_CMP && ir_type_bytes(ic->ir->values[inst->ops[0]].type) == 2u &&
                !ic->folded[inst->ops[0]]) {
                AddrTile tile;

                if (is_foldable_alu_load(ic, inst->ops[1], inst, &tile) &&
                    !tile_needs_pre_setup(&tile)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[1])] = 1;
                } else if (is_foldable_alu_load(ic, inst->ops[0], inst, &tile) &&
                           !tile_needs_pre_setup(&tile)) {
                    ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
                }
            }

            if (inst->op == IR_STORE || inst->op == IR_SLOT_STORE) {
                IrValId val = (inst->op == IR_STORE) ? inst->ops[1] : inst->ops[0];
                uint32_t bytes = (inst->op == IR_STORE && inst->u.mem.access_bytes)
                                     ? inst->u.mem.access_bytes
                                     : ir_type_bytes(ic->ir->values[val].type);
                AddrTile source, dest;

                if (match_named_stack_transfer(ic, inst, &source, &dest)) {
                    ic->folded[val] = 1;
                }

                if (bytes == 4u && inst->op == IR_STORE) {
                    AddrTile tile;
                    uint16_t step;

                    if (match_address_tile_at(ic, inst->ops[0], bytes, inst, &tile)) {
                        const IrInst *load = match_long_step_store(ic, inst, &tile, &step);

                        if (load) {
                            if (ic->ir->values[load->result].use_count == 1u) {
                                ic->folded[load->result] = 1;
                            }

                            ic->folded[val] = 1;
                        } else if (match_long_shift_store(ic, inst, &tile)) {
                            ic->folded[val] = 1;
                        }
                    }
                }

                if (bytes == 1u && val < nv) {
                    const IrValue *vv = &ic->ir->values[val];

                    if (!vv->is_param && vv->def_inst && vv->def_inst->op == IR_TRUNC &&
                        vv->use_count == 1u &&
                        ir_type_is_int(ic->ir->values[vv->def_inst->ops[0]].type)) {
                        ic->folded[val] = 1;
                    } else if (inst->op == IR_STORE && !vv->is_param && vv->def_inst &&
                               vv->def_inst->op == IR_LOAD &&
                               vv->use_count == 1u && vv->def_block == bi &&
                               (vv->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0 &&
                               (vv->def_inst->u.mem.access_bytes
                                    ? vv->def_inst->u.mem.access_bytes
                                    : ir_type_bytes(vv->def_inst->type)) == 1u &&
                               no_mem_clobber_between(vv->def_inst, inst)) {
                        AddrTile src_tile;
                        AddrTile dst_tile;

                        if (match_load_address_tile(ic, vv->def_inst, 1u, ic->cur_ir_inst, &src_tile) &&
                            match_address_tile(ic, inst->ops[0], 1u, &dst_tile) &&
                            (!tile_uses_x(&src_tile) || !tile_uses_x(&dst_tile))) {
                            ic->folded[val] = 1;
                        }
                    }
                }
            }
        }
    }

    // 2. Count uses of address producers that are NOT absorbed by a tiled load/store
    {
        uint8_t *live_def = calloc(nv ? nv : 1u, sizeof *live_def);

        if (!live_def) {
            fputs("zicc: out of memory in mark_folded_insts\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (bi = 0; bi < ic->ir->block_count; ++bi) {
            const IrBlock *b = ic->ir->blocks[bi];
            const IrInst *inst;

            for (inst = b->first; inst; inst = inst->next) {
                uint32_t k;

                if (inst->result != IR_VAL_NONE && inst->result < nv) {
                    live_def[inst->result] = 1;
                }

                if (inst->op == IR_LOAD || inst->op == IR_STORE) {
                uint32_t bytes = inst->u.mem.access_bytes
                                     ? inst->u.mem.access_bytes
                                     : ir_type_bytes(inst->op == IR_LOAD
                                                         ? inst->type
                                                         : ic->ir->values[inst->ops[1]].type);
                AddrTile tile;

                if (match_address_tile_at(ic, inst->ops[0], bytes, inst, &tile)) {
                    if (tile.kind == ADDR_TILE_NEAR_PTR) {
                        ++non_addr_uses[tile.base_val];
                    } else if (tile.kind == ADDR_TILE_SYM_IDX) {
                        ++non_addr_uses[tile.idx_val];
                    } else if (tile.kind == ADDR_TILE_DP_IND_Y && tile.idx_val != IR_VAL_NONE) {
                        ++non_addr_uses[tile.idx_val];
                    }

                    if (inst->op == IR_STORE &&
                        !(bytes == 2u && pointer_update_step(ic, inst, &tile))) {
                        ++non_addr_uses[inst->ops[1]];
                    }

                    continue;
                }

                {
                    IrValId index;
                    const IrInst *address = inst->op == IR_LOAD ? far_access_address(ic, inst->ops[0], bytes, &index)
                                                                : far_store_address(ic, inst, bytes, &index);

                    if (address) {
                        ++non_addr_uses[address->ops[0]];

                        if (index != IR_VAL_NONE) {
                            ++non_addr_uses[index];
                        }

                        if (inst->op == IR_STORE) {
                            ++non_addr_uses[inst->ops[1]];
                        }

                        continue;
                    }
                }
            }

            for (k = 0; k < inst->op_count; ++k) {
                if (inst->ops[k] < nv) {
                    ++non_addr_uses[inst->ops[k]];
                }
            }

            if (inst->op == IR_CALL) {
                IrValId mc_dst = IR_VAL_NONE;
                IrValId mc_src = IR_VAL_NONE;
                uint32_t mc_count = 0;

                if (match_near_memcpy(ic, inst, &mc_dst, &mc_src, &mc_count)) {
                    if (mc_dst < nv) {
                        ++non_addr_uses[mc_dst];
                    }

                    if (mc_src < nv) {
                        ++non_addr_uses[mc_src];
                    }

                    if (mc_count == 0u && inst->u.call.args.items[2] < nv) {
                        ++non_addr_uses[inst->u.call.args.items[2]];
                    }

                    continue;
                }

                for (k = 0; k < inst->u.call.args.count; ++k) {
                    if (inst->u.call.args.items[k] < nv) {
                        ++non_addr_uses[inst->u.call.args.items[k]];
                    }
                }

                if (inst->u.call.callee_val < nv) {
                    ++non_addr_uses[inst->u.call.callee_val];
                }

                if (inst->u.call.has_sret && inst->u.call.sret_ptr < nv) {
                    ++non_addr_uses[inst->u.call.sret_ptr];
                }
            } else if (inst->op == IR_BR) {
                for (k = 0; k < inst->u.br.args.count; ++k) {
                    if (inst->u.br.args.items[k] < nv) {
                        ++non_addr_uses[inst->u.br.args.items[k]];
                    }
                }
            } else if (inst->op == IR_COND_BR) {
                for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                    if (inst->u.cond_br.true_args.items[k] < nv) {
                        ++non_addr_uses[inst->u.cond_br.true_args.items[k]];
                    }
                }

                for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                    if (inst->u.cond_br.false_args.items[k] < nv) {
                        ++non_addr_uses[inst->u.cond_br.false_args.items[k]];
                    }
                }
            }
        }
    }

    // Mark pure address producers whose only uses were absorbed into tiles (iterate for chains)
    {
        int changed = 1;

        while (changed) {
            uint32_t vid;

            changed = 0;

            for (vid = 1; vid < nv; ++vid) {
                const IrValue *v = &ic->ir->values[vid];

                if (!live_def[vid] || ic->folded[vid] || v->is_param || !v->def_inst) {
                    continue;
                }

                if (non_addr_uses[vid] != 0) {
                    continue;
                }

                if ((v->def_inst->op == IR_SYM_ADDR && !v->def_inst->u.sym.is_func_adapter) ||
                    v->def_inst->op == IR_SLOT_ADDR ||
                    v->def_inst->op == IR_PTR_ADD ||
                    v->def_inst->op == IR_NEAR_TO_FAR ||
                    v->def_inst->op == IR_ZEXT ||
                    v->def_inst->op == IR_SEXT) {
                    uint32_t k;

                    ic->folded[vid] = 1;
                    changed = 1;

                    for (k = 0; k < v->def_inst->op_count; ++k) {
                        IrValId opv = v->def_inst->ops[k];

                        if (opv < nv && non_addr_uses[opv] > 0) {
                            --non_addr_uses[opv];
                        }
                    }
                }
            }
        }

        // Rematerialize near sym_addr + idx pointers whose only non-tiled use is a cold call arg
        {
            uint32_t vid;

            for (vid = 1; vid < nv; ++vid) {
                const IrValue *v = &ic->ir->values[vid];
                const IrInst *d;
                MirOpnd base_sym;

                if (!live_def[vid] || ic->folded[vid] || non_addr_uses[vid] != 1u ||
                    v->is_param || !v->def_inst) {
                    continue;
                }

                d = v->def_inst;

                if (d->op == IR_PTR_ADD && d->type == IR_PTR16 && d->op_count == 2u &&
                    d->u.ptr_add.scale == 1u && d->u.ptr_add.imm_offset == 0 &&
                    !ic->folded[d->ops[1]] && get_sym_imm_opnd(ic, d->ops[0], 0, &base_sym)) {
                    uint32_t ubi;
                    int call_only = 0;

                    for (ubi = 0; ubi < ic->ir->block_count; ++ubi) {
                        const IrInst *u;

                        if (ubi == v->def_block) {
                            continue;
                        }

                        for (u = ic->ir->blocks[ubi]->first; u; u = u->next) {
                            if (u->op == IR_CALL) {
                                uint32_t ai;

                                for (ai = 0; ai < u->u.call.args.count; ++ai) {
                                    if (u->u.call.args.items[ai] == vid) {
                                        call_only = 1;
                                        break;
                                    }
                                }
                            }

                            if (call_only) {
                                break;
                            }
                        }

                        if (call_only) {
                            break;
                        }
                    }

                    if (call_only) {
                        ic->folded[vid] = 1;
                    }
                }
            }
        }

        free(live_def);
    }
    }

    // Delay stack loads to cold uses and to the first edge into a pointer loop
    if (ic->ir->block_count > 0) {
        enum { NEEDS_HOME = 1u, LOOP_ENTRY = 2u, COLD_EDGE = 4u };
        uint8_t *bad_param = calloc(nv ? nv : 1u, sizeof *bad_param);

        if (bad_param) {
            for (bi = 0; bi < ic->ir->block_count; ++bi) {
                const IrBlock *b = ic->ir->blocks[bi];
                const IrInst *inst;

                for (inst = b->first; inst; inst = inst->next) {
                    uint32_t k;
                    int block_param = (b->loop_depth > 0 || inst->op == IR_BR);

                    if (!block_param && inst->op == IR_SELECT) {
                        BitCollectorChain bc;

                        if (!ic->folded[inst->result] && !match_bit_collector_chain(ic, inst, &bc)) {
                            block_param = 1;
                        }
                    }

                    if (block_param) {
                        for (k = 0; k < inst->op_count; ++k) {
                            if (inst->ops[k] < nv) {
                                bad_param[inst->ops[k]] |= NEEDS_HOME;
                            }
                        }
                    }

                    if (inst->op == IR_BR) {
                        const IrBlock *target = ic->ir->blocks[inst->u.br.target];
                        uint8_t edge = target->loop_depth > b->loop_depth ? LOOP_ENTRY :
                                       (target->loop_depth || b->loop_depth ? NEEDS_HOME : COLD_EDGE);

                        for (k = 0; k < inst->u.br.args.count; ++k) {
                            if (inst->u.br.args.items[k] < nv) {
                                bad_param[inst->u.br.args.items[k]] |= edge;
                            }
                        }
                    } else if (inst->op == IR_COND_BR) {
                        const IrBlock *yes = ic->ir->blocks[inst->u.cond_br.true_target];
                        const IrBlock *no = ic->ir->blocks[inst->u.cond_br.false_target];
                        uint8_t yes_edge = yes->loop_depth || b->loop_depth ? NEEDS_HOME : COLD_EDGE;
                        uint8_t no_edge = no->loop_depth || b->loop_depth ? NEEDS_HOME : COLD_EDGE;

                        for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                            if (inst->u.cond_br.true_args.items[k] < nv) {
                                bad_param[inst->u.cond_br.true_args.items[k]] |= yes_edge;
                            }
                        }

                        for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                            if (inst->u.cond_br.false_args.items[k] < nv) {
                                bad_param[inst->u.cond_br.false_args.items[k]] |= no_edge;
                            }
                        }
                    }
                }
            }

            {
                const IrInst *inst;

                for (inst = ic->ir->blocks[0]->first; inst; inst = inst->next) {
                    uint32_t index;
                    uint32_t uses;

                    if (inst->op != IR_PARAM || inst->u.param.index >= ic->param_count ||
                        ic->param_reg[inst->u.param.index] >= 0) {
                        continue;
                    }

                    index = inst->u.param.index;
                    uses = ic->ir->values[inst->result].use_count;

                    if (!bad_param[inst->result] && uses <= 2u && ir_type_bytes(inst->type) >= 1u) {
                        ic->folded[inst->result] = 1;
                    } else if (!ic->mf->slots[ic->param_slot[index]].addr_taken) {
                        if ((bad_param[inst->result] == LOOP_ENTRY &&
                             ((uses == 1u && inst->type == IR_PTR16) ||
                              (uses <= 2u && inst->type == IR_PTR24))) ||
                            (bad_param[inst->result] == COLD_EDGE && uses <= 2u && inst->type == IR_F32)) {
                            ic->folded[inst->result] = 1;
                        }
                    }
                }
            }
        }

        // Symbol addresses also fold into the copies on block edges
        for (uint32_t vid = 1u; vid < nv; ++vid) {
            const IrValue *v = &ic->ir->values[vid];

            if (!v->is_param && v->def_inst && v->def_inst->op == IR_SYM_ADDR) {
                ic->folded[vid] = 1;
            }
        }

        free(bad_param);
    }

    for (IrValId vid = 1u; !ic->mf->is_interrupt && vid < nv; ++vid) {
        const IrInst *inst = ic->ir->values[vid].def_inst;

        if (returns_incremented_call(ic, inst) || returns_stack_bitwise_word_pair(ic, inst)) {
            ic->folded[vid] = 1;
            continue;
        }

        if (inst && (inst->op == IR_ADD || inst->op == IR_SUB) &&
            ir_type_bytes(inst->type) == 4u && ic->ir->values[vid].use_count == 1u &&
            inst->next && inst->next->op == IR_RET && inst->next->op_count &&
            inst->next->ops[0] == vid) {
            uint32_t stack_operands = 0;
            int has_local_load = 0;
            const IrInst *sign = ic->ir->values[inst->ops[1]].def_inst;
            uint32_t left_slot;

            if (inst->op == IR_ADD && sign && sign->op == IR_SEXT && sign->next == inst &&
                ir_type_bytes(ic->ir->values[sign->ops[0]].type) == 2u &&
                ic->ir->values[sign->result].use_count == 1u &&
                get_direct_stack_param(ic, inst->ops[0], &left_slot)) {
                ic->folded[sign->result] = 1;
                ic->folded[vid] = 1;
                continue;
            }

            for (uint32_t side = 0; side < 2u; ++side) {
                IrValId operand = inst->ops[side];
                const IrInst *load = ic->ir->values[operand].def_inst;
                uint32_t slot;

                if (ic->folded[operand] && load && load->op == IR_SLOT_LOAD) {
                    has_local_load = 1;
                    ++stack_operands;
                } else if (get_direct_stack_param(ic, operand, &slot)) {
                    ++stack_operands;
                }
            }

            // The ordinary leaf path can keep the low word in direct page
            if (stack_operands == 2u && has_local_load) {
                ic->folded[vid] = 1;
            }
        }

        if (inst && inst->op == IR_PTR_ADD && inst->type == IR_PTR16 &&
            inst->op_count == 2u && !ic->folded[vid]) {
            AddrTile tile;

            // The near sum uses ADC directly on a single-use global pointer
            if (is_foldable_alu_load(ic, inst->ops[0], inst, &tile) && tile.kind == ADDR_TILE_SYM) {
                ic->folded[unwrap_bitcast(ic, inst->ops[0])] = 1;
            }
        }

        if (inst && inst->op == IR_LSHR && !ic->folded[vid] && high_byte_step(ic, inst) != M65_NOP) {
            const IrInst *sum = ic->ir->values[inst->ops[0]].def_inst;

            if (!ic->folded[sum->ops[0]]) {
                ic->folded[inst->ops[0]] = 1;
            }
        }

        if (inst && inst->op == IR_MUL && is_32bit(inst->type) && !ic->folded[vid]) {
            uint32_t uses = inst->ops[0] == inst->ops[1] ? 2u : 1u;

            for (uint32_t side = 0; side < 2u; ++side) {
                IrValId arg = inst->ops[side];
                IrValId base = unwrap_bitcast(ic, arg);
                const IrInst *cast = product_word_cast(ic, base);
                uint32_t references = uses;

                while (arg != base && ic->ir->values[arg].use_count == references) {
                    arg = ic->ir->values[arg].def_inst->ops[0];
                    references = 1u;
                }

                // Keep a snapshot in place if a call or store separates it from the multiply
                if (cast && arg == base && ic->ir->values[base].use_count == references &&
                    no_mem_clobber_between(cast, inst)) {
                    ic->folded[base] = 1;
                }
            }
        }
    }

    for (IrValId v = 1; v < nv; ++v) {
        const IrInst *inst = ic->ir->values[v].def_inst;

        if (inst && !ic->folded[v]) {
            pack_loaded_bytes(ic, inst, 0);

            if (inst->op == IR_SHL && low_byte_shift_source(ic, inst) != IR_VAL_NONE) {
                ic->folded[inst->ops[0]] = 1;
            }
        }
    }

    for (bi = 0; !ic->mf->is_interrupt && bi < ic->ir->block_count; ++bi) {
        for (const IrInst *call = ic->ir->blocks[bi]->first; call; call = call->next) {
            if (call->op != IR_CALL) {
                continue;
            }

            for (uint32_t i = 0; i < call->u.call.args.count; ++i) {
                IrValId arg = call->u.call.args.items[i];
                const IrInst *sum = signed_stack_argument(ic, call, arg);

                if (sum && (!call->u.call.arg_sizes || !call->u.call.arg_sizes[i])) {
                    ic->folded[arg] = 1;
                    ic->folded[sum->ops[1]] = 1;
                }
            }
        }
    }

    mark_repeated_branch_tests(ic, non_addr_uses);

    for (IrValId value = 1; value < nv; ++value) {
        const IrInst *inst = ic->ir->values[value].def_inst;

        if (!inst) {
            continue;
        }

        // Put the product at the add only when both surviving values have homes
        if (inst->op == IR_ADD && !ic->folded[value]) {
            unsigned other;
            const IrInst *mul = hardware_mul_addend(ic, inst, &other);

            if (mul && !ic->folded[inst->ops[other]]) {
                ic->folded[mul->result] = 1;
            }
        }

        if (inst->op == IR_CMP) {
            const IrInst *cmp = inst;

            AddrTile tile;
            int side = indexed_word_equality_side(ic, cmp, &tile);

            if (side < 0) {
                side = long_memory_equality_side(ic, cmp, &tile);
            }

            if (side >= 0) {
                ic->folded[cmp->ops[side]] = 1;
            }
        }
    }

    mark_negated_pointer_steps(ic);
    free(non_addr_uses);
}

// Selecting adjacent constants only adds the condition's zero or one to the lower value
static int emit_adjacent_const_select(IselCtx *ic, const IrInst *inst)
{
    const IrInst *when_true = ic->ir->values[inst->ops[1]].def_inst;
    const IrInst *when_false = ic->ir->values[inst->ops[2]].def_inst;
    uint64_t base;
    uint32_t word;
    int may_carry;

    if (!when_true || !when_false || when_true->op != IR_CONST || when_false->op != IR_CONST ||
        ir_type_bytes(inst->type) < 2u || ic->ir->values[inst->ops[0]].type != IR_I1) {
        return 0;
    }

    base = when_false->u.imm.u64;

    if (when_true->u.imm.u64 != base + 1u) {
        return 0;
    }

    emit_load_word_a(ic, inst->ops[0], 0);

    if ((uint16_t)base) {
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm((uint16_t)base));
    }

    emit_store_a_word(ic, inst->result, 0);
    may_carry = (uint16_t)base == 0xffffu;

    for (word = 1; word < type_word_count(inst->type); ++word) {
        uint16_t upper = (uint16_t)(base >> (word * 16u));

        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(upper));

        if (may_carry) {
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(0));
            may_carry = upper == 0xffffu;
        }

        emit_store_a_word(ic, inst->result, word);
    }

    return 1;
}

static void emit_signed_pow2_remainder(IselCtx *ic, IrValId x, IrValId result, uint32_t mask)
{
    MirBlock *done = mir_func_add_block(ic->mf, "smod_done");
    uint16_t lo = (uint16_t)mask;
    uint16_t hi = (uint16_t)(mask >> 16);

    if (ir_type_bytes(ic->ir->values[result].type) == 2u) {
        MirBlock *positive = mir_func_add_block(ic->mf, "smod_pos");

        emit_load_word_a(ic, x, 0);
        mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(positive->id));
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(lo));
        mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm((uint16_t)~lo));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = positive;
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(lo));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;
        emit_store_a_word(ic, result, 0);
        return;
    }

    // Start with the unsigned remainder, then extend its sign only if it is nonzero
    emit_load_word_a(ic, x, 0);

    if (lo != 0xffffu) {
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(lo));
    }

    emit_store_a_word(ic, result, 0);

    if (hi) {
        emit_load_word_a(ic, x, 1);
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(hi));
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
    }

    emit_store_a_word(ic, result, 1);
    emit_alu_word(ic, M65_ORA, result, 0);
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    emit_load_word_a(ic, x, 1);
    mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(done->id));

    if (lo != 0xffffu) {
        emit_load_word_a(ic, result, 0);
        mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm((uint16_t)~lo));
        emit_store_a_word(ic, result, 0);
    }

    if (hi) {
        emit_load_word_a(ic, result, 1);
        mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm((uint16_t)~hi));
    } else {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0xffff));
    }

    emit_store_a_word(ic, result, 1);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

// Word arithmetic cannot move changes in the high byte into the low byte
static int reaches_byte_truncation(const IrFunc *f, const IrInst *value)
{
    for (const IrInst *use = value->next; use; use = use->next) {
        if (!ir_inst_uses_value(use, value->result)) {
            continue;
        }

        if (f->values[value->result].use_count != 1u) {
            return 0;
        }

        if (use->op == IR_TRUNC && ir_type_bytes(use->type) == 1u) {
            return 1;
        }

        if ((use->op != IR_ADD && use->op != IR_SUB && use->op != IR_MUL) ||
            ir_type_bytes(use->type) != 2u) {
            return 0;
        }

        value = use;
    }

    return 0;
}

static void emit_signed_word_div128(IselCtx *ic)
{
    MirBlock *nonnegative = mir_func_add_block(ic->mf, "sdiv7_nonnegative");
    MirBlock *done = mir_func_add_block(ic->mf, "sdiv7_done");

    nonnegative->loop_depth = done->loop_depth = ic->cur->loop_depth;

    // Moving the sign into carry also aligns the quotient with the high byte
    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(nonnegative->id));

    // On the negative path carry adds one to the scaled round-toward-zero bias
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(0x00fd));
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(nonnegative->id));
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0xff00));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = nonnegative;
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00ff));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static void emit_signed_word_div_short(IselCtx *ic, uint32_t shift)
{
    MirBlock *nonnegative = mir_func_add_block(ic->mf, "sdiv_nonnegative");
    MirBlock *done = mir_func_add_block(ic->mf, "sdiv_done");
    uint16_t bias = (uint16_t)((1u << shift) - 1u);

    nonnegative->loop_depth = done->loop_depth = ic->cur->loop_depth;
    mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(nonnegative->id));
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(bias));

    // The rounding bias can turn a negative dividend into a nonnegative value
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(nonnegative->id));
    emit_shift16_const_a(ic, IR_LSHR, shift, 0);
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm((uint16_t)(0xffffu << (16u - shift))));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = nonnegative;
    emit_shift16_const_a(ic, IR_LSHR, shift, 0);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static int emit_signed_const_divmod(IselCtx *ic, const IrInst *inst, const IrInst *next)
{
    const IrInst *divisor = get_const_def(ic, inst->ops[1]);
    uint32_t bits = ir_type_bits(inst->type);
    uint32_t width_mask = bits == 16u ? 0xffffu : UINT32_MAX;
    uint32_t raw;
    uint32_t magnitude;
    int negative;

    if (!divisor || (ic->parser && ic->parser->no_strength_reduction) ||
        (bits != 16u && bits != 32u)) {
        return 0;
    }

    raw = (uint32_t)divisor->u.imm.u64 & width_mask;
    negative = (raw & (UINT32_C(1) << (bits - 1u))) != 0;
    magnitude = negative ? (0u - raw) & width_mask : raw;

    if (!magnitude || (magnitude & (magnitude - 1u))) {
        return 0;
    }

    if (inst->op == IR_SMOD) {
        emit_signed_pow2_remainder(ic, inst->ops[0], inst->result, magnitude - 1u);
        return 1;
    }

    if (bits == 16u) {
        uint32_t shift = 0;
        int truncate;

        while ((1u << shift) != magnitude) {
            ++shift;
        }

        truncate = shift <= 8u && reaches_byte_truncation(ic->ir, inst);
        emit_load_word_a(ic, inst->ops[0], 0);

        if (shift == 7u && !truncate && (!ic->parser || !ic->parser->no_byte_shuffles)) {
            emit_signed_word_div128(ic);
        } else if (shift >= 3u && shift <= 6u && !truncate) {
            emit_signed_word_div_short(ic, shift);
        } else {
            MirBlock *adjusted = mir_func_add_block(ic->mf, "sdiv_shift");

            mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(adjusted->id));
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm((int32_t)(magnitude - 1u)));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(adjusted->id));
            ic->cur = adjusted;
            // The word's sign fill cannot reach bits 0 to 7 for shifts of up to eight
            emit_shift16_const_a(ic, truncate ? IR_LSHR : IR_ASHR, shift, 0);
        }

        if (negative) {
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xffff));
            mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
        }

        emit_store_a_word(ic, inst->result, 0);

        if (next && next->op == IR_DIVMOD_REM && next->ops[0] == inst->result) {
            emit_signed_pow2_remainder(ic, inst->ops[0], next->result, magnitude - 1u);
        }

        return 1;
    }

    return 0;
}

static void emit_math_mmio(IselCtx *ic, MirOp op, MirWidthReq width, int address)
{
    MirInst *access = mir_emit(ic->mf, ic->cur, op, AM_LONG, width, mop_imm(address));

    access->is_volatile = 1;
}

// Use only two byte products when the word being scaled fits in a byte
static int emit_guarded_constant_product(IselCtx *ic, const IrInst *mul)
{
    const IrInst *literal = get_const_def(ic, mul->ops[1]);
    IrValId input = mul->ops[0];
    const IrInst *cast;
    MirBlock *wide, *done;
    uint16_t constant, low, high;

    if (ic->mf->is_interrupt || !ic->cur->loop_depth ||
        (ic->parser && (ic->parser->no_strength_reduction || ic->parser->no_body_optimizations))) {
        return 0;
    }

    if (!literal) {
        literal = get_const_def(ic, mul->ops[0]);
        input = mul->ops[1];
    }

    if (!literal || literal->u.imm.u64 > UINT16_MAX) {
        return 0;
    }

    constant = (uint16_t)literal->u.imm.u64;
    low = constant & UINT8_MAX;
    high = constant >> 8u;
    input = unwrap_bitcast(ic, input);
    cast = product_word_cast(ic, input);

    if (!low || !high || !cast || cast->op != IR_ZEXT) {
        return 0;
    }

    wide = mir_func_add_block(ic->mf, "mul_const_wide");
    done = mir_func_add_block(ic->mf, "mul_const_done");
    wide->loop_depth = done->loop_depth = ic->cur->loop_depth;
    emit_load_word_a(ic, ic->folded[input] ? cast->ops[0] : input, 0);
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x100));
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(wide->id));

    // Each word write sets both factor registers and starts one product
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(low << 8u));
    emit_math_mmio(ic, M65_STA, MW_A16, 0x4202);
    mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm((low ^ high) << 8u));
    mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());

    // EOR, TAX and the long read's fetches cover the first product's latency
    emit_math_mmio(ic, M65_LDA, MW_A16, 0x4216);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    emit_math_mmio(ic, M65_STA, MW_A16, 0x4202);

    // Two NOPs and the long read's fetches cover the second product's latency
    mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
    emit_math_mmio(ic, M65_LDA, MW_A16, 0x4216);

    // Add the second product one byte higher. Its sum with the first
    // product's top byte fits a word, so the fourth byte is zero
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_DP, MW_A16, mop_dp(0x03));
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x03));
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xFF));
    mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x02));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = wide;
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x04));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(constant));
    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
    mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x08));
    emit_helper_call(ic, "__mul16wide");
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = done;
    emit_store_a_word(ic, mul->result, 0);
    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
    emit_store_a_word(ic, mul->result, 1);
    return 1;
}

// Read both results from the same hardware division without staging a helper call
static void emit_inline_word_divmod(IselCtx *ic, const IrInst *div, const IrInst *rem)
{
    MirInst *comment;

    emit_load_word_a(ic, div->ops[0], 0);
    emit_math_mmio(ic, M65_STA, MW_A16, 0x4204);
    comment = mir_emit(ic->mf, ic->cur, MP_COMMENT, AM_IMP, MW_ANY, mop_none());
    comment->text = "divmod reuse";
    emit_load_byte_a8(ic, div->ops[1]);
    emit_math_mmio(ic, M65_STA, MW_A8, 0x4206);

    // Five NOPs, the required REP, and four fetch cycles before the long read
    // put its first data access at least 17 cycles after the divider starts
    for (unsigned wait = 0; wait < 5u; ++wait) {
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
    }

    emit_math_mmio(ic, M65_LDA, MW_A16, 0x4216);
    emit_store_a_word(ic, rem->result, 0);
    emit_math_mmio(ic, M65_LDA, MW_A16, 0x4214);
    emit_store_a_word(ic, div->result, 0);
}

// A hot byte product can use the hardware operands without staging a call
static void emit_inline_byte_product(IselCtx *ic, const IrInst *mul, const IrInst *site,
                                     IrValId addend)
{
    for (unsigned i = 0; i < 2u; ++i) {
        IrValId value = mul->ops[i];
        AddrTile tile;

        if (ic->folded[value] && byte_product_load(ic, site, value, &tile)) {
            emit_tile_setup_x(ic, &tile);
            emit_tile_mem_op(ic, M65_LDA, MW_A8, &tile, 0, 0);
        } else {
            emit_load_byte_a8(ic, value);
        }

        emit_math_mmio(ic, M65_STA, MW_A8, 0x4202 + i);
    }

    if (addend != IR_VAL_NONE) {
        emit_load_word_a(ic, addend, 0);

        // REP, CLC and the long read's fetches cover the eight-cycle multiply
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        emit_math_mmio(ic, M65_ADC, MW_A16, 0x4216);
    } else {
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
        emit_math_mmio(ic, M65_LDA, MW_A16, 0x4216);
    }

    emit_store_a_word(ic, site->result, 0);
}

// Pack the magnitude and the mask used to move a signed sample into the unsigned range
static void emit_packed_coefficient(IselCtx *ic, const IrInst *inst)
{
    const IrInst *lane = get_const_def(ic, inst->ops[1]);
    MirBlock *positive = mir_func_add_block(ic->mf, "positive_coefficient");
    MirBlock *done = mir_func_add_block(ic->mf, "packed_coefficient");

    positive->loop_depth = ic->cur->loop_depth;
    done->loop_depth = ic->cur->loop_depth;
    emit_load_word_a(ic, inst->ops[0], 0);
    mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(positive->id));
    mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xffff));
    mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0x7f00));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = positive;
    mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0x8000));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;

    if (lane->u.imm.u64 == 0u) {
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    }

    emit_store_a_word(ic, inst->result, 0);
}

static void mask_packed_sample(IselCtx *ic, int high_lane, int in_high_byte)
{
    if (high_lane != in_high_byte) {
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
    }

    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(high_lane ? 0xff00 : 0x00ff));
}

static int emit_packed_rom_sample(IselCtx *ic, const IrInst *load, int high_lane)
{
    AddrTile tile;
    int32_t word_offset;

    if (!load || load->op != IR_LOAD || !packed_sample_tile(ic, load, &tile, &word_offset, high_lane)) {
        return 0;
    }

    emit_tile_setup_x(ic, &tile);
    emit_byte_as_word(ic, &tile, word_offset);
    mask_packed_sample(ic, high_lane, word_offset < 0);
    return 1;
}

static void emit_packed_product(IselCtx *ic, const IrInst *mul, IrValId addend, IrValId result)
{
    IrValId sample = mul->ops[0];
    const IrInst *load = ic->ir->values[sample].def_inst;
    const IrInst *lane = get_const_def(ic, mul->ops[2]);
    int high_lane = lane->u.imm.u64 != 0u;
    uint16_t sample_bits;

    if (get_const_word(ic, sample, 0, &sample_bits) && sample_bits == 0u) {
        emit_load_word_a(ic, mul->ops[1], 0);
    } else {
        if (ic->packed_sample_lane[sample]) {
            emit_load_word_a(ic, sample, 0);
        } else if (!ic->folded[sample] || !emit_packed_rom_sample(ic, load, high_lane)) {
            emit_load_word_a(ic, sample, 0);
            mask_packed_sample(ic, high_lane, 0);
        }

        emit_alu_word(ic, M65_EOR, mul->ops[1], 0);
    }

    emit_math_mmio(ic, M65_STA, MW_A16, 0x4202);

    if (addend != IR_VAL_NONE) {
        emit_load_word_a(ic, addend, 0);
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());

        // Even if a later pass removes the load, CLC, NOP and the long fetch give eight cycles
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
        emit_math_mmio(ic, M65_ADC, MW_A16, 0x4216);
    } else {
        // Four fetch cycles of the long read and two NOPs cover the multiply latency
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
        emit_math_mmio(ic, M65_LDA, MW_A16, 0x4216);
    }

    emit_store_a_word(ic, result, 0);
}

static void emit_abs_byte(IselCtx *ic, MirOp track_sign)
{
    MirBlock *done = mir_func_add_block(ic->mf, "byte_abs");

    mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A8, mop_imm(0xff));
    mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A8, mop_none());

    if (track_sign != M65_NOP) {
        mir_emit(ic->mf, ic->cur, track_sign, AM_IMP, MW_ANY, mop_none());
    }

    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

// Both inputs have already been evaluated, including each volatile byte read
static void emit_low_byte_math(IselCtx *ic, const IrInst *inst)
{
    const IrInst *left = ic->ir->values[inst->ops[0]].def_inst;
    const IrInst *right = ic->ir->values[inst->ops[1]].def_inst;
    int product = inst->op == IR_MUL;
    int quotient = inst->op == IR_SDIV || inst->op == IR_UDIV;
    int signed_op = inst->op == IR_SDIV || inst->op == IR_SMOD;
    int signed_left = signed_op && left->op == IR_SEXT;
    int signed_right = signed_op && right->op == IR_SEXT;
    unsigned wait;
    int sign_result;
    uint16_t factor;

    if (product && get_const_word(ic, inst->ops[1], 0, &factor)) {
        WordScale plan;
        MirWordScale scale = {ic, left->ops[0], MW_A8};

        choose_word_scale(factor & UINT8_MAX, 1, 0, &plan);
        emit_load_byte_a8(ic, scale.base);
        walk_word_scale(&plan, 0, emit_word_scale_step, &scale);
        emit_store_a_byte(ic, inst->result);
        return;
    }

    sign_result = signed_left || (signed_right && quotient);

    if (sign_result) {
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    }

    emit_load_byte_a8(ic, left->ops[0]);

    if (signed_left) {
        emit_abs_byte(ic, M65_INX);
    }

    emit_math_mmio(ic, M65_STA, MW_A8, product ? 0x4202 : 0x4204);

    if (!product) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A8, mop_imm(0));
        emit_math_mmio(ic, M65_STA, MW_A8, 0x4205);
    }

    emit_load_byte_a8(ic, right->ops[0]);

    if (signed_right) {
        emit_abs_byte(ic, quotient ? M65_DEX : M65_NOP);
    }

    emit_math_mmio(ic, M65_STA, MW_A8, product ? 0x4203 : 0x4206);

    // The long load's fetches plus these idle cycles cover the math unit's latency
    for (wait = 0; wait < (product ? 2u : 7u); ++wait) {
        mir_emit(ic->mf, ic->cur, M65_NOP, AM_IMP, MW_ANY, mop_none());
    }

    emit_math_mmio(ic, M65_LDA, MW_A8, quotient ? 0x4214 : 0x4216);

    if (sign_result) {
        MirBlock *done = mir_func_add_block(ic->mf, "byte_sign");

        mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A8, mop_imm(0xff));
        mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A8, mop_none());
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;
    }

    emit_store_a_byte(ic, inst->result);
}

static int near_pointer_nonnull(const IselCtx *ic, IrValId ptr, const IrInst *use)
{
    const IrValue *value = &ic->ir->values[ptr];
    const IrBlock *block = ic->ir->blocks[use->block_id];
    const IrInst *end = use;

    if (value->def_inst &&
        ((value->def_inst->op == IR_SYM_ADDR && value->def_inst->u.sym.offset == 0) ||
         (value->def_inst->op == IR_SLOT_ADDR && value->def_inst->u.slot.offset == 0))) {
        return 1;
    }

    if (ic->parser && ic->parser->no_known_values) {
        return 0;
    }

    if (value->known.valid && value->known.umin) {
        return 1;
    }

    // A preceding dereference or a successful pointer test applies to every path below it
    for (;;) {
        const IrInst *inst;

        for (inst = block->first; inst && inst != end; inst = inst->next) {
            if ((inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == ptr) {
                return 1;
            }
        }

        if (block->idom == IR_BLOCK_NONE || block->idom == block->id) {
            break;
        }

        if (block->pred_count == 1u) {
            const IrInst *term = ic->ir->blocks[block->preds[0]]->last;

            if (term && term->op == IR_COND_BR && term->u.cond_br.true_target == block->id &&
                term->u.cond_br.false_target != block->id) {
                const IrInst *test = ic->ir->values[term->ops[0]].def_inst;

                if (test && test->op == IR_BOOL && test->ops[0] == ptr) {
                    return 1;
                }
            }
        }

        block = ic->ir->blocks[block->idom];
        end = NULL;
    }

    return 0;
}

static void emit_far_cursor_step(IselCtx *ic, const IrInst *inst)
{
    int32_t step = inst->u.ptr_add.imm_offset;
    IrValId base = inst->ops[0];
    MirBlock *done = mir_func_add_block(ic->mf, "cursor_advanced");
    MirOp no_wrap;

    done->loop_depth = ic->cur->loop_depth;
    mir_emit_copy(ic->mf, ic->cur, mop_vreg(vreg_w(ic, inst->result, 1)),
                  mop_vreg(vreg_w(ic, base, 1)), MW_A16);
    emit_load_word_a(ic, base, 0);

    if (step == 1) {
        mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
        no_wrap = M65_BNE;
    } else {
        mir_emit(ic->mf, ic->cur, step > 0 ? M65_CLC : M65_SEC, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, step > 0 ? M65_ADC : M65_SBC, AM_IMM, MW_A16,
                 mop_imm(step > 0 ? step : -step));
        no_wrap = step > 0 ? M65_BCC : M65_BCS;
    }

    emit_store_a_word(ic, inst->result, 0);
    mir_emit(ic->mf, ic->cur, no_wrap, AM_REL, MW_ANY, mop_label(done->id));

    // The bank changes only when the 16-bit offset carries or borrows
    emit_load_word_a(ic, inst->result, 1);
    mir_emit(ic->mf, ic->cur, step > 0 ? M65_INC : M65_DEC, AM_ACC, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(255));
    emit_store_a_word(ic, inst->result, 1);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static void emit_bitwise_word(IselCtx *ic, MirOp op, IrValId lhs, IrValId rhs,
                              uint32_t word, int wide)
{
    uint16_t constant = 0;
    uint16_t identity = op == M65_AND ? UINT16_MAX : 0u;
    int known = get_const_word(ic, rhs, word, &constant);

    // Each word of a wide bitwise operation can use its own identity value
    if (!known && wide && word < 2u) {
        const IrKnown *bits = &ic->ir->values[rhs].known;
        uint32_t matching_bits = op == M65_AND ? bits->one_mask : bits->zero_mask;
        uint32_t mask = (uint32_t)UINT16_MAX << (word * 16u);

        if (bits->valid && (matching_bits & mask) == mask) {
            known = 1;
            constant = identity;
        }
    }

    if (known && ((op == M65_AND && !constant) || (op == M65_ORA && constant == UINT16_MAX))) {
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(constant));
    } else {
        emit_load_word_a(ic, lhs, word);

        if (!known || constant != identity) {
            emit_alu_word(ic, op, rhs, word);
        }
    }
}

static int emit_folded_wide_return(IselCtx *ic, const IrInst *math)
{
    MirOp op;
    const IrInst *sign;

    if (math->op == IR_AND || math->op == IR_OR || math->op == IR_XOR) {
        op = math->op == IR_AND ? M65_AND : (math->op == IR_OR ? M65_ORA : M65_EOR);

        // The two halves are independent, so return the low word without a spill
        emit_bitwise_word(ic, op, math->ops[0], math->ops[1], 1, 1);
        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
        emit_bitwise_word(ic, op, math->ops[0], math->ops[1], 0, 1);
        return 1;
    }

    if ((math->op != IR_ADD && math->op != IR_SUB) || ir_type_bytes(math->type) != 4u) {
        return 0;
    }

    if (returns_incremented_call(ic, math)) {
        MirBlock *carry = mir_func_add_block(ic->mf, "increment_high");
        MirBlock *done = mir_func_add_block(ic->mf, "return_increment");

        // A and X still hold the call result after argument cleanup
        mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(carry->id));
        ic->cur = carry;
        mir_emit(ic->mf, ic->cur, M65_INX, AM_IMP, MW_ANY, mop_none());
        ic->cur = done;
        return 1;
    }

    sign = ic->ir->values[math->ops[1]].def_inst;

    if (math->op == IR_ADD && sign && sign->op == IR_SEXT && ic->folded[sign->result]) {
        MirBlock *negative = mir_func_add_block(ic->mf, "negative_word");
        MirBlock *add = mir_func_add_block(ic->mf, "signed_word_add");

        // Keep the sign word in X and add the low word directly from A
        emit_load_word_a(ic, sign->ops[0], 0);
        mir_emit(ic->mf, ic->cur, M65_BMI, AM_REL, MW_ANY, mop_label(negative->id));
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(add->id));
        ic->cur = negative;
        mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0xFFFF));
        ic->cur = add;
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        emit_alu_word(ic, M65_ADC, math->ops[0], 0);
        mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
        emit_alu_word(ic, M65_ADC, math->ops[0], 1);
        mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
        return 1;
    }

    op = math->op == IR_ADD ? M65_ADC : M65_SBC;
    mir_emit(ic->mf, ic->cur, math->op == IR_ADD ? M65_CLC : M65_SEC,
             AM_IMP, MW_ANY, mop_none());
    emit_load_word_a(ic, math->ops[0], 0);
    emit_alu_word(ic, op, math->ops[1], 0);
    // Pushing the low word leaves carry intact for the high word
    mir_emit(ic->mf, ic->cur, M65_PHA, AM_IMP, MW_A16, mop_none());
    emit_load_word_a(ic, math->ops[0], 1);
    emit_alu_word(ic, op, math->ops[1], 1);
    mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
    mir_emit(ic->mf, ic->cur, M65_PLA, AM_IMP, MW_A16, mop_none());
    return 1;
}

static void emit_return(IselCtx *ic, IrValId value)
{
    MirOp op = (ic->mf->is_long_return || !strcmp(ic->ir->name, "main")) ? M65_RTL : M65_RTS;

    if (ic->mf->is_interrupt && ic->interrupt_exit_bb) {
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(ic->interrupt_exit_bb->id));
        return;
    }

    if (value != IR_VAL_NONE) {
        const IrInst *near = ic->folded[value] ? returned_near_pointer(ic, value) : NULL;

        if (near && ic->folded[near->result]) {
            emit_load_word_a(ic, near->ops[0], 0);

            if (!near_pointer_nonnull(ic, near->ops[0], near)) {
                MirBlock *done = mir_func_add_block(ic->mf, "return_far_pointer");

                mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
                mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
                mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
                mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0x007E));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
                ic->cur = done;
            } else {
                mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0x007E));
            }
        } else if (is_64bit(ic->ir->ret_type)) {
            emit_load_dp_wide(ic, value, 0x02);
        } else if (!ic->folded[value] || !ic->ir->values[value].def_inst ||
                   !emit_folded_wide_return(ic, ic->ir->values[value].def_inst)) {
            if (is_32bit(ic->ir->ret_type)) {
                emit_load_word_a(ic, value, 1);
                mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            }

            emit_load_word_a(ic, value, 0);
        }
    }

    mir_emit(ic->mf, ic->cur, op, AM_IMP, MW_A16, mop_none());
}

static void emit_block_edge(IselCtx *ic, const IrBlock *dst, const IrValList *args)
{
    const IrInst *ret = dst->last;

    // A constant early exit needs no copies into the normal return value's home
    if (args->count == 1u && ret && ret == dst->first && ret->op == IR_RET &&
        ret->op_count == 1u && ret->ops[0] == dst->params[0] &&
        !is_64bit(ic->ir->ret_type) && get_const_def(ic, args->items[0])) {
        emit_return(ic, args->items[0]);
        return;
    }

    for (uint32_t i = 0; i < args->count; ++i) {
        IrValId arg = args->items[i];

        if (ic->far_cursors[arg] == FAR_CURSOR_EDGE_STEP) {
            emit_far_cursor_step(ic, ic->ir->values[arg].def_inst);
        }
    }

    emit_parallel_copies(ic, dst->params, args, edge_crosses_other_edge(ic, dst, args));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(ic->block_map[dst->id]->id));
}

// A nearby address from the same base can advance by one or two bytes in place
static void advance_near_address(const IselCtx *ic, const IrInst *inst, IrValId *base, uint16_t *offset)
{
    unsigned distance = 0;

    if (*offset <= 2u || (ic->parser && ic->parser->no_strength_reduction)) {
        return;
    }

    for (const IrInst *past = inst->prev; past && distance < 32u; past = past->prev, ++distance) {
        uint16_t step;

        if (past->op == IR_CALL || past->op == IR_INLINE_ASM) {
            break;
        }

        if (past->op != IR_PTR_ADD || past->type != IR_PTR16 || past->op_count != 1u ||
            past->ops[0] != *base || ic->folded[past->result] || !ic->ir->values[past->result].use_count) {
            continue;
        }

        // The subtraction wraps in the same 16-bit address space as the original addition
        step = (uint16_t)(*offset - (uint16_t)past->u.ptr_add.imm_offset);

        if (step == 1u || step == 2u) {
            *base = past->result;
            *offset = step;
            return;
        }

        // Interleaved address streams need extra homes and are cheaper to recalculate
        return;
    }
}

static void emit_adjacent_byte_pass(IselCtx *ic, const IrInst *inst)
{
    const IrInst *base = ic->ir->values[inst->ops[0]].def_inst;
    MirBlock *start = mir_func_add_block(ic->mf, "adjacent_byte_start");
    MirBlock *test = mir_func_add_block(ic->mf, "adjacent_byte_test");
    MirBlock *unequal = mir_func_add_block(ic->mf, "adjacent_byte_unequal");
    MirBlock *swap = mir_func_add_block(ic->mf, "adjacent_byte_swap");
    MirBlock *load_next = mir_func_add_block(ic->mf, "adjacent_byte_read");
    MirBlock *step = mir_func_add_block(ic->mf, "adjacent_byte_step");
    MirBlock *done = mir_func_add_block(ic->mf, "adjacent_byte_done");
    uint32_t depth = ic->cur->loop_depth + 1u;
    char name[140];
    const char *symbol;
    MirOpnd low, high;

    format_ir_sym_name(base, name, sizeof name);
    symbol = ir_pool_strdup(&ic->mf->pool, name);
    low = mop_sym(symbol, base->u.sym.offset, 0, 0);
    high = mop_sym(symbol, base->u.sym.offset + 1, 0, 0);
    test->loop_depth = unequal->loop_depth = swap->loop_depth = load_next->loop_depth = step->loop_depth = depth;
    emit_load_word_a(ic, inst->ops[1], 0);
    mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(start->id));

    ic->cur = start;
    mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(0));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_ABS_X, MW_A8, low);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(test->id));

    ic->cur = test;
    mir_emit(ic->mf, ic->cur, M65_CMP, AM_ABS_X, MW_A8, high);
    mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(step->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(unequal->id));

    ic->cur = unequal;
    mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(load_next->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(swap->id));

    // Save the carried byte in the high half of A during the swap
    ic->cur = swap;
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A8, mop_none());
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_ABS_X, MW_A8, high);
    mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, low);
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A8, mop_none());
    mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, high);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(step->id));

    ic->cur = load_next;
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_ABS_X, MW_A8, high);
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(step->id));

    ic->cur = step;
    mir_emit(ic->mf, ic->cur, M65_INX, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_DEY, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(test->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
    ic->cur = done;
}

static void emit_byte_sum_result(IselCtx *ic, IrValId result)
{
    uint32_t saved_low = mir_func_add_vreg(ic->mf, RC_ANY, 1, 0);

    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A8, mop_vreg(saved_low));
    mir_emit(ic->mf, ic->cur, M65_TYA, AM_IMP, MW_A8, mop_none());
    mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A8, mop_none());
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A8, mop_vreg(saved_low));
    emit_store_a_word(ic, result, 0);
}

static void emit_fixed_byte_sum(IselCtx *ic, const IrInst *inst, MirOpnd address,
                                uint16_t count, uint16_t seed)
{
    MirBlock *lane[4], *carry[4], *step[4];
    MirBlock *done;
    uint32_t depth = ic->cur->loop_depth + 1u;

    for (unsigned i = 0; i < 4u; ++i) {
        lane[i] = mir_func_add_block(ic->mf, "byte_sum_fixed");
        carry[i] = mir_func_add_block(ic->mf, "byte_sum_fixed_carry");
        step[i] = mir_func_add_block(ic->mf, "byte_sum_fixed_step");
        lane[i]->loop_depth = depth;
        carry[i]->loop_depth = depth;
        step[i]->loop_depth = depth;
    }

    done = mir_func_add_block(ic->mf, "byte_sum_fixed_done");
    mir_emit(ic->mf, ic->cur, M65_LDX, AM_IMM, MW_ANY, mop_imm(count - 1u));
    mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm(seed >> 8));
    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A8, mop_imm(seed & 255u));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(lane[0]->id));

    for (unsigned i = 0; i < 4u; ++i) {
        ic->cur = lane[i];

        if (i == 0u) {
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_ADC, AM_ABS_X, MW_A8, address);
        mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(step[i]->id));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(carry[i]->id));
        ic->cur = carry[i];
        mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());

        if (i != 3u) {
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        }

        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(step[i]->id));
        ic->cur = step[i];
        mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());

        if (i == 3u) {
            mir_emit(ic->mf, ic->cur, M65_BPL, AM_REL, MW_ANY, mop_label(lane[0]->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        } else {
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(lane[i + 1u]->id));
        }
    }

    ic->cur = done;
    emit_byte_sum_result(ic, inst->result);
}

static void emit_byte_sum(IselCtx *ic, const IrInst *inst)
{
    const IrInst *base = ic->ir->values[inst->ops[0]].def_inst;
    IrValId count = inst->ops[1];
    IrValId seed = inst->ops[2];
    char name[140];
    const char *symbol;
    uint16_t literal, fixed_count;
    MirOpnd start;

    format_ir_sym_name(base, name, sizeof name);
    symbol = ir_pool_strdup(&ic->mf->pool, name);

    // An array span that stays in its own bank can use the index sign for a four-byte loop
    if (ic->parser && base->u.sym.sym && base->u.sym.offset >= 0 &&
        get_const_word(ic, count, 0, &fixed_count) && fixed_count >= 16u && fixed_count <= 32768u &&
        !(fixed_count & 3u) && (uint64_t)base->u.sym.offset + fixed_count <= ast_type_width(ic->parser, base->u.sym.sym->type) &&
        get_const_word(ic, seed, 0, &literal)) {
        emit_fixed_byte_sum(ic, inst, mop_sym(symbol, base->u.sym.offset, 0, 0), fixed_count, literal);
        return;
    }

    MirBlock *loop = mir_func_add_block(ic->mf, "byte_sum");
    MirBlock *second = mir_func_add_block(ic->mf, "byte_sum_second");
    MirBlock *next = mir_func_add_block(ic->mf, "byte_sum_next");
    MirBlock *done = mir_func_add_block(ic->mf, "byte_sum_done");
    MirBlock *odd = mir_func_add_block(ic->mf, "byte_sum_odd");
    MirBlock *first_carry = mir_func_add_block(ic->mf, "byte_sum_carry_first");
    MirBlock *second_carry = mir_func_add_block(ic->mf, "byte_sum_carry_second");
    start = mop_imm_sym(symbol, base->u.sym.offset, SYM_MOD_LOWORD);
    emit_load_word_a(ic, count, 0);
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, start);
    mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_ANY, mop_none());

    if (get_const_word(ic, seed, 0, &literal)) {
        mir_emit(ic->mf, ic->cur, M65_LDY, AM_IMM, MW_ANY, mop_imm(literal >> 8));
    } else {
        emit_load_word_a(ic, seed, 0);
        mir_emit(ic->mf, ic->cur, M65_XBA, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(255));
        mir_emit(ic->mf, ic->cur, M65_TAY, AM_IMP, MW_ANY, mop_none());
    }

    emit_load_word_a(ic, count, 0);
    mir_emit(ic->mf, ic->cur, M65_LSR, AM_ACC, MW_A16, mop_none());
    emit_load_byte_a8(ic, seed);
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(odd->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(loop->id));

    // X is the actual WRAM address, so DEX wraps in the same bank as the forward cursor
    // Y counts carries into the high byte while A keeps the low byte
    ic->cur = loop;
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(first_carry->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(second->id));

    ic->cur = second;
    mir_emit(ic->mf, ic->cur, M65_DEX, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_ADC, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
    mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(second_carry->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(next->id));

    ic->cur = odd;
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(second->id));

    ic->cur = first_carry;
    mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(second->id));

    ic->cur = second_carry;
    mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(next->id));

    ic->cur = next;
    mir_emit(ic->mf, ic->cur, M65_CPX, AM_IMM, MW_ANY, start);
    mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(loop->id));
    mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));

    ic->cur = done;
    emit_byte_sum_result(ic, inst->result);
}

static void isel_inst(IselCtx *ic, const IrInst *inst, const IrInst *next_inst)
{
    if (inst->result != IR_VAL_NONE && ic->folded && ic->folded[inst->result]) {
        AddrTile tile;

        if (inst->op == IR_PTR_ADD && inst->addr_space == AS_ROM &&
            match_address_tile_at(ic, inst->result, 1u, inst, &tile) &&
            tile.shared_index_ptr == inst->result && retains_rom_index(ic, &tile)) {
            emit_load_word_a(ic, tile.idx_val, 0);
            emit_mul16_a_by_const(ic, (uint16_t)tile.scale, IR_VAL_NONE);
            emit_store_a_word(ic, inst->result, 0);
        }

        return;
    }

    if (match_low_byte_math(ic, inst, next_inst)) {
        emit_low_byte_math(ic, inst);
        return;
    }

    if (inst->op == IR_STORE || inst->op == IR_SLOT_STORE) {
        IrValId val = inst->ops[inst->op == IR_STORE ? 1 : 0];

        if (ic->folded[val]) {
            AddrTile source, dest;
            uint32_t bytes = match_named_stack_transfer(ic, inst, &source, &dest);

            if (bytes) {
                emit_tile_setup_x(ic, &source);

                for (int32_t offset = 0; (uint32_t)offset < bytes; offset += 2) {
                    emit_tile_mem_op(ic, M65_LDA, MW_A16, &source, offset, 0);
                    emit_tile_mem_op(ic, M65_STA, MW_A16, &dest, offset, 0);
                }

                return;
            }
        }
    }

    switch (inst->op) {
    case IR_NOP:
    case IR_CONST:
        // Constants are folded directly into consumer immediates via emit_load_word_a
        break;
    case IR_PARAM: {
        uint32_t pi = inst->u.param.index;

        if (ic->param_reg[pi] < 0) {
            uint32_t sid = ic->param_slot[pi];
            uint32_t nw = type_word_count(inst->type);
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16,
                         mop_stack(sid, (int32_t)(w * 2u)));
                emit_store_a_word(ic, inst->result, w);
            }
        }

        break;
    }
    case IR_UNDEF: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;

        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));

        for (w = 0; w < nw; ++w) {
            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_SYM_ADDR: {
        char full[140];

        if (inst->u.sym.is_func_adapter) {
            snprintf(full, sizeof full, "%s%s",
                     inst->u.sym.is_wide_adapter ? "__fnptr64_" : "__fnptr_",
                     inst->u.sym.name);
        } else if (inst->u.sym.str) {
            snprintf(full, sizeof full, "%s", inst->u.sym.name);
        } else {
            snprintf(full, sizeof full, "%s", inst->u.sym.name);
        }

        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16,
                 mop_imm_sym(full, inst->u.sym.offset, SYM_MOD_LOWORD));
        emit_store_a_word(ic, inst->result, 0);

        if (inst->type == IR_PTR24) {
            if (inst->addr_space == AS_NEAR || inst->addr_space == AS_LORAM) {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
            } else {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16,
                         mop_imm_sym(full, inst->u.sym.offset, SYM_MOD_BANKBYTE));
            }

            emit_store_a_word(ic, inst->result, 1);
        }

        break;
    }
    case IR_SLOT_ADDR: {
        uint32_t mslot = ic->slot_map[inst->u.slot.slot_id];
        MirInst *addr_inst;

        mir_emit(ic->mf, ic->cur, M65_TSC, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        addr_inst = mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16,
                             mop_stack(mslot, inst->u.slot.offset));
        addr_inst->is_frame_access = 1;
        emit_store_a_word(ic, inst->result, 0);
        break;
    }
    case IR_VA_START: {
        MirInst *addr_inst;

        mir_emit(ic->mf, ic->cur, M65_TSC, AM_IMP, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
        addr_inst = mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_stack(ic->va_in_slot, 0));
        addr_inst->is_frame_access = 1;
        emit_store_a_word(ic, inst->result, 0);
        break;
    }
    case IR_RESULT_ADDR:
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16, mop_stack(ic->sret_in_slot, 0));
        emit_store_a_word(ic, inst->result, 0);
        break;
    case IR_SLOT_LOAD: {
        uint32_t mslot = ic->slot_map[inst->u.slot.slot_id];
        uint32_t bytes = ir_type_bytes(inst->type);
        int is_vol = (inst->u.slot.mem_flags & IR_MEM_VOLATILE) != 0;
        MirInst *m;

        if (bytes == 1u) {
            int byte = ic->byte_only[inst->result];

            m = mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, (is_vol || byte) ? MW_A8 : MW_A16,
                         mop_stack(mslot, inst->u.slot.offset));
            m->is_volatile = (uint8_t)is_vol;

            if (m->width_req == MW_A16 && !blocks_load_motion(inst)) {
                m->src.ignored_read_byte = MIR_IGNORE_HIGH;
            }

            if (byte) {
                emit_store_a_byte(ic, inst->result);
                break;
            }

            if (inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            } else {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            }

            emit_store_a_word(ic, inst->result, 0);
        } else {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                m = mir_emit(ic->mf, ic->cur, M65_LDA, AM_STACK, MW_A16,
                             mop_stack(mslot, inst->u.slot.offset + (int32_t)(w * 2u)));
                m->is_volatile = (uint8_t)is_vol;
                emit_store_a_word(ic, inst->result, w);
            }
        }

        break;
    }
    case IR_SLOT_STORE: {
        uint32_t mslot = ic->slot_map[inst->u.slot.slot_id];
        IrValId val = inst->ops[0];
        uint32_t bytes = ir_type_bytes(ic->ir->values[val].type);
        int is_vol = (inst->u.slot.mem_flags & IR_MEM_VOLATILE) != 0;
        MirInst *m;

        if (bytes == 1u) {
            emit_load_byte_a8(ic, val);
            m = mir_emit(ic->mf, ic->cur, M65_STA, AM_STACK, MW_A8,
                         mop_stack(mslot, inst->u.slot.offset));
            m->is_volatile = (uint8_t)is_vol;
        } else {
            uint32_t nw = bytes / 2u;
            uint32_t w;

            for (w = 0; w < nw; ++w) {
                emit_load_word_a(ic, val, w);
                m = mir_emit(ic->mf, ic->cur, M65_STA, AM_STACK, MW_A16,
                             mop_stack(mslot, inst->u.slot.offset + (int32_t)(w * 2u)));
                m->is_volatile = (uint8_t)is_vol;
            }
        }

        break;
    }
    case IR_LOAD:
        if (ic->packed_sample_lane[inst->result] &&
            emit_packed_rom_sample(ic, inst, ic->packed_sample_lane[inst->result] == 2u)) {
            emit_store_a_word(ic, inst->result, 0);
        } else {
            ic->packed_sample_lane[inst->result] = 0;
            emit_load_inst(ic, inst);
        }

        break;
    case IR_STORE:
        emit_store_inst(ic, inst);
        break;
    case IR_MEMCPY:
        emit_memcpy_inst(ic, inst);
        break;
    case IR_ADJACENT_BYTE_PASS:
        emit_adjacent_byte_pass(ic, inst);
        break;
    case IR_BYTE_SUM:
        emit_byte_sum(ic, inst);
        break;
    case IR_PTR_ADD: {
        int is_far = (inst->type == IR_PTR24);

        if (ic->far_cursors[inst->result]) {
            if (ic->far_cursors[inst->result] == FAR_CURSOR) {
                emit_far_cursor_step(ic, inst);
            }

            break;
        }

        if (is_far) {
            uint32_t scale = inst->u.ptr_add.scale;
            unsigned factor = 1u;
            uint32_t d_lo = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
            uint32_t d_hi = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);

            if (!ic->parser || !ic->parser->no_strength_reduction) {
                if (scale == 3u || scale == 6u || scale == 12u || scale == 24u) {
                    factor = 3u;
                } else if (scale == 20u) {
                    factor = 5u;
                }
            }

            if (inst->op_count == 1) {
                int32_t off = inst->u.ptr_add.imm_offset;

                mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                emit_load_word_a(ic, inst->ops[0], 0);

                if (off & 0xFFFF) {
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(off & 0xFFFF));
                }

                emit_store_a_word(ic, inst->result, 0);
                emit_load_word_a(ic, inst->ops[0], 1);
                mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16,
                         mop_imm((off >> 16) & 0xFFFF));
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                emit_store_a_word(ic, inst->result, 1);
            } else {
                IrValId narrow_idx = inst->ops[1];
                const IrValue *base_v = &ic->ir->values[inst->ops[0]];
                int bounded_arr = (!base_v->is_param && base_v->def_inst &&
                                   base_v->def_inst->op == IR_SYM_ADDR &&
                                   base_v->def_inst->u.sym.offset == 0 &&
                                   sym_is_u16_bounded_array(ic, base_v->def_inst, inst->ops[1],
                                                            &narrow_idx));
                int scale_inline = (scale == 1u || ((scale & (scale - 1u)) == 0u && scale <= 256u) ||
                                    is_const_mul16_inlineable(ic, (uint16_t)scale));

                // Fast 16-bit non-negative offset path (eliminates __mul32 on far arrays!)
                if (scale <= 65535u &&
                    ((scale_inline && idx_fits_u16_scaled(ic, inst->ops[1], scale, &narrow_idx)) ||
                     bounded_arr)) {
                    emit_load_word_a(ic, narrow_idx, 0);

                    if (scale > 1u) {
                        if (scale_inline) {
                            emit_mul16_a_by_const(ic, (uint16_t)scale, IR_VAL_NONE);
                        } else {
                            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
                            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16,
                                     mop_imm((int32_t)scale));
                            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
                            emit_helper_call(ic, (!ic->mf->is_interrupt && scale <= 255u)
                                                     ? "__mul16x8"
                                                     : "__mul16");
                        }
                    }

                    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                    emit_alu_word(ic, M65_ADC, inst->ops[0], 0);
                    emit_store_a_word(ic, inst->result, 0);
                    emit_load_word_a(ic, inst->ops[0], 1);
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(0));
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                    emit_store_a_word(ic, inst->result, 1);

                    if (inst->u.ptr_add.imm_offset != 0) {
                        int32_t off = inst->u.ptr_add.imm_offset;

                        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                        emit_load_word_a(ic, inst->result, 0);
                        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(off & 0xFFFF));
                        emit_store_a_word(ic, inst->result, 0);
                        emit_load_word_a(ic, inst->result, 1);
                        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16,
                                 mop_imm((off >> 16) & 0xFFFF));
                        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                        emit_store_a_word(ic, inst->result, 1);
                    }

                    break;
                }

                // Compute 32-bit scaled offset: idx * scale
                if (scale == 1u) {
                    emit_load_word_a(ic, inst->ops[1], 0);
                    emit_store_a_vreg(ic, d_lo);
                    emit_load_word_a(ic, inst->ops[1], 1);
                    emit_store_a_vreg(ic, d_hi);
                } else if (((scale & (scale - 1u)) == 0u && scale <= 16u) || factor > 1u) {
                    uint32_t s = scale / factor;
                    uint16_t hi_c = 0;
                    int zero_high = get_const_word(ic, inst->ops[1], 1, &hi_c) && hi_c == 0u;

                    if (ic->cb && ic->cb->need_arithmetic) {
                        ic->cb->need_arithmetic(ic->cb_ctx);
                    }

                    if (zero_high) {
                        mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x06));
                    } else {
                        emit_load_word_a(ic, inst->ops[1], 1);
                        mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
                    }

                    emit_load_word_a(ic, inst->ops[1], 0);

                    if (factor > 1u) {
                        // Form 2x + x or 4x + x, carrying every shifted bit into the bank word
                        for (unsigned n = factor - 1u; n > 1u; n >>= 1) {
                            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
                            mir_emit(ic->mf, ic->cur, M65_ROL, AM_DP, MW_A16, mop_dp(0x06));
                        }

                        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                        emit_alu_word(ic, M65_ADC, inst->ops[1], 0);

                        if (zero_high) {
                            MirBlock *done = mir_func_add_block(ic->mf, "scale_carry");

                            // Only the carry can change the high word. Keep the low product in A
                            done->loop_depth = ic->cur->loop_depth;
                            mir_emit(ic->mf, ic->cur, M65_BCC, AM_REL, MW_ANY, mop_label(done->id));
                            mir_emit(ic->mf, ic->cur, M65_INC, AM_DP, MW_A16, mop_dp(0x06));
                            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
                            ic->cur = done;
                        } else {
                            emit_store_a_vreg(ic, d_lo);
                            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x06));
                            emit_alu_word(ic, M65_ADC, inst->ops[1], 1);
                            mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
                            mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_vreg(d_lo));
                        }
                    }

                    while (s > 1u) {
                        mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
                        mir_emit(ic->mf, ic->cur, M65_ROL, AM_DP, MW_A16, mop_dp(0x06));
                        s >>= 1;
                    }

                    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                    emit_alu_word(ic, M65_ADC, inst->ops[0], 0);
                    emit_store_a_word(ic, inst->result, 0);
                    emit_load_word_a(ic, inst->ops[0], 1);
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_DP, MW_A16, mop_dp(0x06));
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                    emit_store_a_word(ic, inst->result, 1);

                    if (inst->u.ptr_add.imm_offset != 0) {
                        int32_t off = inst->u.ptr_add.imm_offset;

                        mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                        emit_load_word_a(ic, inst->result, 0);
                        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(off & 0xFFFF));
                        emit_store_a_word(ic, inst->result, 0);
                        emit_load_word_a(ic, inst->result, 1);
                        mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16,
                                 mop_imm((off >> 16) & 0xFFFF));
                        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                        emit_store_a_word(ic, inst->result, 1);
                    }

                    break;
                } else {
                    emit_load_dp_wide(ic, inst->ops[1], 0x02);
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16,
                             mop_imm((int32_t)(scale & 0xFFFFu)));
                    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16,
                             mop_imm((int32_t)((scale >> 16) & 0xFFFFu)));
                    mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x08));
                    emit_helper_call(ic, "__mul32");
                    emit_store_a_vreg(ic, d_lo);
                    mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
                    emit_store_a_vreg(ic, d_hi);
                }

                mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                emit_load_word_a(ic, inst->ops[0], 0);
                mir_emit(ic->mf, ic->cur, M65_ADC, AM_DP, MW_A16, mop_vreg(d_lo));
                emit_store_a_word(ic, inst->result, 0);
                emit_load_word_a(ic, inst->ops[0], 1);
                mir_emit(ic->mf, ic->cur, M65_ADC, AM_DP, MW_A16, mop_vreg(d_hi));
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                emit_store_a_word(ic, inst->result, 1);

                if (inst->u.ptr_add.imm_offset != 0) {
                    int32_t off = inst->u.ptr_add.imm_offset;

                    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                    emit_load_word_a(ic, inst->result, 0);
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(off & 0xFFFF));
                    emit_store_a_word(ic, inst->result, 0);
                    emit_load_word_a(ic, inst->result, 1);
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16,
                             mop_imm((off >> 16) & 0xFFFF));
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                    emit_store_a_word(ic, inst->result, 1);
                }
            }

            break;
        }

        // Near 16-bit pointer addition
        if (inst->op_count == 1) {
            IrValId base = inst->ops[0];
            uint16_t offset = (uint16_t)inst->u.ptr_add.imm_offset;

            advance_near_address(ic, inst, &base, &offset);
            emit_load_word_a(ic, base, 0);

            if (offset) {
                mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(offset));
            }
            emit_store_a_word(ic, inst->result, 0);
        } else {
            uint32_t scale = inst->u.ptr_add.scale;
            MirOpnd base;
            int32_t offset = inst->u.ptr_add.imm_offset;
            int carry_clear = 0;
            const IrInst *neg = negated_pointer_step(ic, inst);

            // Stepping back by a folded negate is a plain subtract from the base
            if (neg && ic->folded[neg->result]) {
                emit_load_word_a(ic, inst->ops[0], 0);
                mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
                emit_alu_word(ic, M65_SBC, neg->ops[0], 0);

                if (offset & 0xFFFF) {
                    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(offset & 0xFFFF));
                }

                emit_store_a_word(ic, inst->result, 0);
                break;
            }

            if (scale == 1u) {
                emit_load_word_a(ic, inst->ops[1], 0);
            } else if ((scale & (scale - 1u)) == 0u) {
                uint32_t s = scale;

                emit_load_word_a(ic, inst->ops[1], 0);

                while (s > 1u) {
                    mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
                    s >>= 1;
                }

                // A scaled index that fits in a word cannot shift a set bit into carry
                if (scale > 1u && (!ic->parser || !ic->parser->no_known_values)) {
                    uint64_t maximum = unsigned_max_at(ic, inst->ops[1], inst->block_id);

                    carry_clear = maximum <= UINT16_MAX / scale;
                }
            } else if (is_const_mul16_inlineable(ic, (uint16_t)scale)) {
                emit_load_word_a(ic, inst->ops[1], 0);
                emit_mul16_a_by_const(ic, (uint16_t)scale, IR_VAL_NONE);
            } else {
                emit_load_word_a(ic, inst->ops[1], 0);
                mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x02));
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm((int32_t)scale));
                mir_emit(ic->mf, ic->cur, M65_STA, AM_DP, MW_A16, mop_dp(0x06));
                emit_helper_call(ic, "__mul16");
            }

            if (!carry_clear) {
                mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            }

            if (offset && get_sym_imm_opnd(ic, inst->ops[0], 0, &base)) {
                base.offset += offset;
                mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, base);
            } else {
                emit_alu_word(ic, M65_ADC, inst->ops[0], 0);

                if (offset) {
                    mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                    mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(offset & 0xFFFF));
                }
            }

            emit_store_a_word(ic, inst->result, 0);
        }

        break;
    }
    case IR_USUB_SAT: {
        MirBlock *done = mir_func_add_block(ic->mf, "sub_no_borrow");
        int byte = ir_type_bytes(inst->type) == 1u;
        MirWidthReq width = byte ? MW_A8 : MW_A16;

        if (byte) {
            emit_load_byte_a8(ic, inst->ops[0]);
        } else {
            emit_load_word_a(ic, inst->ops[0], 0);
        }

        mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());

        if (byte) {
            emit_alu_byte_a8(ic, M65_SBC, inst->ops[1]);
        } else {
            emit_alu_word(ic, M65_SBC, inst->ops[1], 0);
        }

        mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, width, mop_imm(0));
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;

        if (byte && ic->byte_only && ic->byte_only[inst->result]) {
            emit_store_a_byte(ic, inst->result);
            break;
        }

        if (byte) {
            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(255));
        }

        emit_store_a_word(ic, inst->result, 0);
        break;
    }
    case IR_PTR_DIFF:
    case IR_ADD:
    case IR_SUB: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;
        MirOp mop = (inst->op == IR_ADD) ? M65_ADC : M65_SBC;

        unsigned other;
        const IrInst *product = hardware_mul_addend(ic, inst, &other);

        if (product && ic->folded[product->result] && !ic->folded[inst->ops[other]]) {
            if (product->op == IR_PACKED_MUL) {
                emit_packed_product(ic, product, inst->ops[other], inst->result);
            } else {
                emit_inline_byte_product(ic, product, inst, inst->ops[other]);
            }

            break;
        }

        // Native M8 8-bit add/sub when result stays in M8
        if (inst->type == IR_U8 && ic->byte_only && ic->byte_only[inst->result]) {
            uint16_t imm = 0;

            if (get_const_word(ic, inst->ops[1], 0, &imm)) {
                int32_t d8 = (int8_t)((inst->op == IR_ADD) ? (imm & 0xFFu) : (-(int32_t)(imm & 0xFFu)));

                if (d8 == 1 || d8 == 2 || d8 == -1 || d8 == -2) {
                    MirOp step_op = (d8 > 0) ? M65_INC : M65_DEC;
                    int steps = (d8 > 0) ? d8 : -d8;
                    int s;

                    emit_load_byte_a8(ic, inst->ops[0]);

                    for (s = 0; s < steps; ++s) {
                        mir_emit(ic->mf, ic->cur, step_op, AM_ACC, MW_A8, mop_none());
                    }

                    emit_store_a_byte(ic, inst->result);
                    break;
                }
            }

            if (inst->op == IR_ADD &&
                try_emit_dual_folded_byte_alu(ic, M65_ADC, inst->ops[0], inst->ops[1], 1)) {
                emit_store_a_byte(ic, inst->result);
                break;
            }

            if (inst->op == IR_ADD && folded_byte_load_uses_x(ic, inst->ops[1]) &&
                !folded_byte_load_uses_x(ic, inst->ops[0])) {
                emit_load_byte_a8(ic, inst->ops[1]);
                mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
                emit_alu_byte_a8(ic, mop, inst->ops[0]);
            } else {
                emit_load_byte_a8(ic, inst->ops[0]);
                mir_emit(ic->mf, ic->cur, (inst->op == IR_ADD) ? M65_CLC : M65_SEC,
                         AM_IMP, MW_ANY, mop_none());
                emit_alu_byte_a8(ic, mop, inst->ops[1]);
            }

            emit_store_a_byte(ic, inst->result);
            break;
        }

        // Folded 16-bit memory operand (e.g. delta + p->value -> clc; adc a:$0002,x)
        if (ir_type_bytes(inst->type) == 2u && ic->folded) {
            IrValId u1 = unwrap_bitcast(ic, inst->ops[1]);
            IrValId u0 = unwrap_bitcast(ic, inst->ops[0]);
            int f1 = (ic->folded[u1] != 0 && !ic->ir->values[u1].is_param &&
                      ic->ir->values[u1].def_inst && ic->ir->values[u1].def_inst->op == IR_LOAD);
            int f0 = (inst->op == IR_ADD && !f1 && ic->folded[u0] != 0 &&
                      !ic->ir->values[u0].is_param && ic->ir->values[u0].def_inst &&
                      ic->ir->values[u0].def_inst->op == IR_LOAD);

            if (f1 || f0) {
                IrValId mem_v = f1 ? u1 : u0;
                IrValId reg_v = f1 ? inst->ops[0] : inst->ops[1];
                const IrInst *ld = ic->ir->values[mem_v].def_inst;
                AddrTile tile;

                if (ld && ld->op == IR_LOAD && match_load_address_tile(ic, ld, 2u, ic->cur_ir_inst, &tile)) {
                    emit_tile_setup_x(ic, &tile);
                    emit_load_word_a(ic, reg_v, 0);
                    mir_emit(ic->mf, ic->cur, (inst->op == IR_ADD) ? M65_CLC : M65_SEC,
                             AM_IMP, MW_ANY, mop_none());
                    emit_tile_mem_op(ic, mop, MW_A16, &tile, 0, 0);
                    emit_store_a_word(ic, inst->result, 0);
                    break;
                }
            }
        }

        // Folded 32-bit memory operand read one word at a time beside the carry chain
        if (ir_type_bytes(inst->type) == 4u && ic->folded) {
            uint32_t side;

            for (side = 0; side < 2u; ++side) {
                const IrValue *mem = &ic->ir->values[inst->ops[side]];
                AddrTile tile;

                if (!ic->folded[mem->id] || mem->is_param || !mem->def_inst ||
                    mem->def_inst->op != IR_LOAD ||
                    !match_load_address_tile(ic, mem->def_inst, 4u, ic->cur_ir_inst, &tile) ||
                    !is_wide_sum_tile(&tile)) {
                    continue;
                }

                emit_tile_setup_x(ic, &tile);
                mir_emit(ic->mf, ic->cur, (inst->op == IR_ADD) ? M65_CLC : M65_SEC,
                         AM_IMP, MW_ANY, mop_none());

                for (w = 0; w < 2u; ++w) {
                    if (side == 0u) {
                        emit_tile_mem_op(ic, M65_LDA, MW_A16, &tile, (int32_t)(w * 2u), 0);
                        emit_alu_word(ic, mop, inst->ops[1], w);
                    } else {
                        emit_load_word_a(ic, inst->ops[0], w);
                        emit_tile_mem_op(ic, mop, MW_A16, &tile, (int32_t)(w * 2u), 0);
                    }

                    emit_store_a_word(ic, inst->result, w);
                }

                break;
            }

            if (side < 2u) {
                break;
            }
        }

        // A small byte step can use the word register when its inputs cannot wrap
        if (ir_type_bytes(inst->type) == 2u || inst->type == IR_U8) {
            uint16_t imm = 0;

            if (get_const_word(ic, inst->ops[1], 0, &imm)) {
                int32_t delta = (inst->op == IR_ADD) ? (int16_t)imm : -(int16_t)imm;
                const IrKnown *input = &ic->ir->values[inst->ops[0]].known;
                uint32_t upper = ~input->zero_mask & 0xffu;
                uint32_t lower = input->one_mask & 0xffu;
                int fits_word_step;

                if (input->umax < upper) {
                    upper = input->umax;
                }

                if (input->umin > lower) {
                    lower = input->umin;
                }

                fits_word_step = inst->type != IR_U8 ||
                    (ic->ir->values[inst->ops[0]].type == IR_U8 && input->valid &&
                     (int32_t)lower + delta >= 0 && (int32_t)upper + delta <= UINT8_MAX);

                if (fits_word_step && (delta == 1 || delta == 2 || delta == -1 || delta == -2)) {
                    MirOp step_op = (delta > 0) ? M65_INC : M65_DEC;
                    int steps = (delta > 0) ? delta : -delta;
                    int s;

                    emit_load_word_a(ic, inst->ops[0], 0);

                    for (s = 0; s < steps; ++s) {
                        mir_emit(ic->mf, ic->cur, step_op, AM_ACC, MW_A16, mop_none());
                    }

                    emit_store_a_word(ic, inst->result, 0);
                    break;
                }
            }
        }

        mir_emit(ic->mf, ic->cur, (inst->op == IR_ADD) ? M65_CLC : M65_SEC,
                 AM_IMP, MW_ANY, mop_none());

        for (w = 0; w < nw; ++w) {
            emit_load_word_a(ic, inst->ops[0], w);
            emit_alu_word(ic, mop, inst->ops[1], w);

            if (w == 0 && inst->type == IR_U8) {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            } else if (w == 0 && inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            }

            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_AND:
    case IR_OR:
    case IR_XOR: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;
        MirOp mop = inst->op == IR_AND ? M65_AND : (inst->op == IR_OR ? M65_ORA : M65_EOR);

        if (inst->op == IR_OR && inst->type == IR_U16 && ic->folded[inst->ops[1]] &&
            emit_bit_pair_operand(ic, inst)) {
            break;
        }

        if (inst->op == IR_XOR && ic->folded[inst->ops[0]]) {
            AddrTile tile;

            if (match_word_not_load(ic, inst, &tile)) {
                // Zero is the only word that sets carry when compared with zero in A
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
                emit_tile_mem_op(ic, M65_CMP, MW_A16, &tile, 0, 0);
                mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());
                emit_store_a_word(ic, inst->result, 0);
                break;
            }
        }

        if (pack_loaded_bytes(ic, inst, 1)) {
            break;
        }

        // Native M8 8-bit bitwise op when result stays in M8
        if (inst->type == IR_U8 && ic->byte_only && ic->byte_only[inst->result]) {
            if (try_emit_dual_folded_byte_alu(ic, mop, inst->ops[0], inst->ops[1], 0)) {
                emit_store_a_byte(ic, inst->result);
                break;
            }

            if (folded_byte_load_uses_x(ic, inst->ops[1]) &&
                !folded_byte_load_uses_x(ic, inst->ops[0])) {
                emit_load_byte_a8(ic, inst->ops[1]);
                emit_alu_byte_a8(ic, mop, inst->ops[0]);
            } else {
                emit_load_byte_a8(ic, inst->ops[0]);
                emit_alu_byte_a8(ic, mop, inst->ops[1]);
            }

            emit_store_a_byte(ic, inst->result);
            break;
        }

        if (ir_type_bytes(inst->type) == 2u && ic->folded) {
            IrValId u1 = unwrap_bitcast(ic, inst->ops[1]);
            IrValId u0 = unwrap_bitcast(ic, inst->ops[0]);
            int f1 = (ic->folded[u1] != 0 && !ic->ir->values[u1].is_param &&
                      ic->ir->values[u1].def_inst && ic->ir->values[u1].def_inst->op == IR_LOAD);
            int f0 = (!f1 && ic->folded[u0] != 0 && !ic->ir->values[u0].is_param &&
                      ic->ir->values[u0].def_inst && ic->ir->values[u0].def_inst->op == IR_LOAD);

            if (f1 || f0) {
                IrValId mem_v = f1 ? u1 : u0;
                IrValId reg_v = f1 ? inst->ops[0] : inst->ops[1];
                const IrInst *ld = ic->ir->values[mem_v].def_inst;
                AddrTile tile;

                if (ld && ld->op == IR_LOAD && match_load_address_tile(ic, ld, 2u, ic->cur_ir_inst, &tile)) {
                    emit_tile_setup_x(ic, &tile);
                    emit_load_word_a(ic, reg_v, 0);
                    emit_tile_mem_op(ic, mop, MW_A16, &tile, 0, 0);
                    emit_store_a_word(ic, inst->result, 0);
                    break;
                }
            }
        }

        for (w = 0; w < nw; ++w) {
            IrValId first = inst->ops[0];
            IrValId second = inst->ops[1];
            uint16_t constant;

            if (nw == 1u && !get_const_word(ic, second, w, &constant) && joined_here(ic, inst, second)) {
                const IrValue *first_value = &ic->ir->values[unwrap_bitcast(ic, first)];

                // A value from an earlier join can stay in X when it is the accumulator input
                if (!first_value->is_param && first_value->def_block != inst->block_id) {
                    first = inst->ops[1];
                    second = inst->ops[0];
                }
            }

            emit_bitwise_word(ic, mop, first, second, w, nw > 1u);

            if (w == 0 && inst->type == IR_U8) {
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
            } else if (w == 0 && inst->type == IR_I8) {
                emit_sign_extend_8_to_16(ic);
            }

            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_NEG: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;

        if (inst->type == IR_U8 && ic->byte_only && ic->byte_only[inst->result]) {
            emit_load_byte_a8(ic, inst->ops[0]);
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A8, mop_imm(0xFF));
            mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A8, mop_none());
            emit_store_a_byte(ic, inst->result);
            break;
        }

        if (nw == 1u) {
            emit_load_word_a(ic, inst->ops[0], 0u);
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xFFFF));
            mir_emit(ic->mf, ic->cur, M65_INC, AM_ACC, MW_A16, mop_none());
            emit_store_a_word(ic, inst->result, 0u);
            break;
        }

        mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());

        for (w = 0; w < nw; ++w) {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            emit_alu_word(ic, M65_SBC, inst->ops[0], w);
            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_NOT: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;

        if (ic->folded[inst->ops[0]] && emit_complemented_byte_table(ic, inst)) {
            break;
        }

        if (inst->type == IR_U8 && ic->byte_only && ic->byte_only[inst->result]) {
            emit_load_byte_a8(ic, inst->ops[0]);
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A8, mop_imm(0xFF));
            emit_store_a_byte(ic, inst->result);
            break;
        }

        for (w = 0; w < nw; ++w) {
            emit_load_word_a(ic, inst->ops[0], w);
            mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0xFFFF));
            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_POPCOUNT8:
        emit_byte_popcount(ic, inst);
        break;
    case IR_CRC8:
        emit_crc8(ic, inst);
        break;
    case IR_TABLE_LOOKUP:
        emit_table_lookup(ic, inst);
        break;
    case IR_FNEG: {
        uint32_t nw = type_word_count(inst->type);
        uint32_t w;

        for (w = 0; w < nw; ++w) {
            emit_load_word_a(ic, inst->ops[0], w);

            if (w + 1u == nw) {
                mir_emit(ic->mf, ic->cur, M65_EOR, AM_IMM, MW_A16, mop_imm(0x8000));
            }

            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_FADD:
        if (inst->type == IR_F64) {
            emit_binary_helper64(ic, inst, "__dadd");
        } else {
            emit_binary_helper32(ic, inst, "__fadd32");
        }

        break;
    case IR_FSUB:
        if (inst->type == IR_F64) {
            emit_binary_helper64(ic, inst, "__dsub");
        } else {
            emit_binary_helper32(ic, inst, "__fsub32");
        }

        break;
    case IR_FMUL:
        if (inst->type == IR_F64) {
            emit_binary_helper64(ic, inst, "__dmul");
        } else {
            emit_binary_helper32(ic, inst, "__fmul32");
        }

        break;
    case IR_FDIV:
        if (inst->type == IR_F64) {
            emit_binary_helper64(ic, inst, "__ddiv");
        } else {
            emit_binary_helper32(ic, inst, "__fdiv32");
        }

        break;
    case IR_PACK_MUL_COEFF:
        emit_packed_coefficient(ic, inst);
        break;
    case IR_PACKED_MUL:
        emit_packed_product(ic, inst, IR_VAL_NONE, inst->result);
        break;
    case IR_MUL:
        if (is_64bit(inst->type)) {
            int u16_0 = value_fits_u16_in_64(ic, inst->ops[0]);
            int u16_1 = value_fits_u16_in_64(ic, inst->ops[1]);
            IrValId s16_0 = signed_word_factor(ic, inst->ops[0]);
            IrValId s16_1 = signed_word_factor(ic, inst->ops[1]);
            IrValId s32_0 = IR_VAL_NONE;
            IrValId s32_1 = IR_VAL_NONE;

            if (!ic->mf->is_interrupt && u16_0 && u16_1) {
                emit_mul64_u16_u16(ic, inst);
            } else if (!ic->mf->is_interrupt && u16_0 && value_fits_u32_in_64(ic, inst->ops[1])) {
                emit_mul64_u16_u32(ic, inst, inst->ops[0], inst->ops[1]);
            } else if (!ic->mf->is_interrupt && u16_1 && value_fits_u32_in_64(ic, inst->ops[0])) {
                emit_mul64_u16_u32(ic, inst, inst->ops[1], inst->ops[0]);
            } else if (!ic->mf->is_interrupt && (u16_0 || u16_1 || s16_0 || s16_1)) {
                unsigned factor = u16_0 || s16_0 ? 0u : 1u;
                IrValId signed_source = factor ? s16_1 : s16_0;
                int use_signed = signed_source && !(factor ? u16_1 : u16_0);

                emit_load_dp_wide(ic, inst->ops[!factor], 0x02);
                emit_load_word_a(ic, use_signed ? signed_source : inst->ops[factor], 0);
                emit_helper_call(ic, use_signed ? "__smul64_word" : "__umul64_word");
                ic->cur->last->aux = 0x100u | MR_A;
                emit_store_dp_wide(ic, inst->result, 0x02);
            } else if (!ic->mf->is_interrupt &&
                       value_fits_i32_in_64(ic, inst->ops[0], &s32_0) &&
                       value_fits_i32_in_64(ic, inst->ops[1], &s32_1)) {
                uint32_t w;

                emit_load_dp_i32_from_64(ic, inst->ops[0], s32_0, 0x02);
                emit_load_dp_i32_from_64(ic, inst->ops[1], s32_1, 0x0A);
                emit_helper_call(ic, "__smul32wide");

                for (w = 0; w < 4u; ++w) {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16,
                             mop_dp((uint8_t)(0x02u + w * 2u)));
                    emit_store_a_word(ic, inst->result, w);
                }
            } else {
                emit_binary_helper64(ic, inst, "__mul64");
            }
        } else if (is_32bit(inst->type)) {
            int f0 = known_fits_16bit_in_32(ic, inst->ops[0]);
            int f1 = known_fits_16bit_in_32(ic, inst->ops[1]);

            if (emit_guarded_constant_product(ic, inst)) {
                break;
            }

            if (!ic->mf->is_interrupt && f0 && f1) {
                emit_binary_helper32(ic, inst, "__mul16wide");
            } else if (!ic->mf->is_interrupt && (f0 || f1)) {
                IrValId w16 = f0 ? inst->ops[0] : inst->ops[1];
                IrValId w32 = f0 ? inst->ops[1] : inst->ops[0];

                emit_word_product_input(ic, w16, 0x02, NULL);
                emit_load_dp_wide(ic, w32, 0x06);
                emit_helper_call(ic, "__mul16x32");
                emit_store_a_word(ic, inst->result, 0);
                mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
                emit_store_a_word(ic, inst->result, 1);
            } else {
                emit_binary_helper32(ic, inst, "__mul32");
            }
        } else {
            uint16_t cmul = 0;
            int factor = two_bit_factor(ic, inst);

            if ((!ic->parser || !ic->parser->no_strength_reduction) &&
                get_const_word(ic, inst->ops[1], 0, &cmul) &&
                is_const_mul16_inlineable(ic, cmul)) {
                emit_load_word_a(ic, inst->ops[0], 0);
                emit_mul16_a_by_const(ic, cmul, inst->ops[0]);
                emit_store_a_word(ic, inst->result, 0);
            } else if (factor >= 0) {
                emit_two_bit_product(ic, inst, factor);
            } else if (!ic->mf->is_interrupt && known_is_u8(ic, inst->ops[0]) &&
                       known_is_u8(ic, inst->ops[1])) {
                AddrTile tile;
                int direct = ic->folded[inst->ops[0]] && ic->folded[inst->ops[1]] &&
                             byte_product_load(ic, inst, inst->ops[0], &tile) &&
                             byte_product_load(ic, inst, inst->ops[1], &tile);

                // Both operands must be evaluated before writing the math registers
                if (((!ic->folded[unwrap_bitcast(ic, inst->ops[0])] &&
                      !ic->folded[unwrap_bitcast(ic, inst->ops[1])]) || direct) &&
                    (!ic->parser || !ic->parser->no_strength_reduction)) {
                    emit_inline_byte_product(ic, inst, inst, IR_VAL_NONE);
                } else {
                    emit_binary_helper16(ic, inst, "__mul8");
                }
            } else if (!ic->mf->is_interrupt && known_is_u8(ic, inst->ops[1])) {
                emit_binary_helper16(ic, inst, "__mul16x8");
            } else if (!ic->mf->is_interrupt && known_is_u8(ic, inst->ops[0])) {
                emit_binary_helper16(ic, inst, "__mul8x16");
            } else {
                emit_binary_helper16(ic, inst, "__mul16");
            }
        }

        break;
    case IR_UDIV:
        if (emit_divmod_pair(ic, inst, next_inst)) {
            break;
        }

        if (is_64bit(inst->type)) {
            emit_binary_helper64(ic, inst, "__uquot64");
        } else if (is_32bit(inst->type)) {
            emit_binary_helper32(ic, inst, "__uquot32");
        } else if (!ic->mf->is_interrupt && known_is_u8(ic, inst->ops[1])) {
            emit_binary_helper16(ic, inst, "__uquot8");
        } else {
            emit_binary_helper16(ic, inst, "__uquot16");
        }

        break;
    case IR_SDIV:
        if (emit_signed_const_divmod(ic, inst, next_inst)) {
            break;
        }

        if (emit_divmod_pair(ic, inst, next_inst)) {
            break;
        }

        if (is_64bit(inst->type)) {
            emit_binary_helper64(ic, inst, "__sdiv64");
        } else if (is_32bit(inst->type)) {
            emit_binary_helper32(ic, inst, "__sdiv32");
        } else {
            emit_binary_helper16(ic, inst, "__sdiv16");
        }

        break;
    case IR_UMOD:
        if (is_64bit(inst->type)) {
            emit_binary_helper64(ic, inst, "__umod64");
        } else if (is_32bit(inst->type)) {
            emit_binary_helper32(ic, inst, "__umod32");
        } else if (!ic->mf->is_interrupt && known_is_u8(ic, inst->ops[1])) {
            emit_binary_helper16(ic, inst, "__umod8");
        } else {
            emit_binary_helper16(ic, inst, "__umod16");
        }

        break;
    case IR_DIVMOD_REM:
        // Materialized alongside its immediately preceding paired IR_UDIV/IR_SDIV
        break;
    case IR_SMOD:
        if (emit_signed_const_divmod(ic, inst, NULL)) {
            break;
        }

        if (is_64bit(inst->type)) {
            emit_binary_helper64(ic, inst, "__smod64");
        } else if (is_32bit(inst->type)) {
            emit_binary_helper32(ic, inst, "__smod32");
        } else {
            emit_binary_helper16(ic, inst, "__smod16");
        }

        break;
    case IR_SHL:
        if (is_64bit(inst->type)) {
            uint16_t k = 0;

            if (!get_const_word(ic, inst->ops[1], 0, &k) ||
                !emit_shift64_word_aligned(ic, inst, 1, 0, k)) {
                emit_binary_helper64(ic, inst, "__shl64");
            }
        } else if (is_32bit(inst->type)) {
            uint16_t k = 0;

            if (get_const_word(ic, inst->ops[1], 0, &k)) {
                emit_shift32_const(ic, inst, k);
            } else {
                emit_binary_helper32(ic, inst, "__shl32");
            }
        } else {
            emit_shift16(ic, inst);
        }

        break;
    case IR_LSHR:
    case IR_ASHR: {
        int arithmetic = inst->op == IR_ASHR;

        if (is_native_byte_right_shift(ic, inst)) {
            emit_load_byte_a8(ic, inst->ops[0]);

            if (arithmetic) {
                mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A8, mop_imm(0x80));
            }

            mir_emit(ic->mf, ic->cur, arithmetic ? M65_ROR : M65_LSR, AM_ACC, MW_A8, mop_none());

            if (ic->byte_only[inst->result]) {
                emit_store_a_byte(ic, inst->result);
            } else {
                if (arithmetic) {
                    emit_sign_extend_8_to_16(ic);
                } else {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0xff));
                }

                emit_store_a_word(ic, inst->result, 0);
            }
        } else if (is_64bit(inst->type)) {
            uint16_t k = 0;

            if (!get_const_word(ic, inst->ops[1], 0, &k) ||
                !emit_shift64_word_aligned(ic, inst, 0, arithmetic, k)) {
                emit_binary_helper64(ic, inst, arithmetic ? "__sshr64" : "__ushr64");
            }
        } else if (is_32bit(inst->type)) {
            uint16_t k = 0;

            if (get_const_word(ic, inst->ops[1], 0, &k)) {
                emit_shift32_const(ic, inst, k);
            } else {
                emit_binary_helper32(ic, inst, arithmetic ? "__sshr32" : "__ushr32");
            }
        } else {
            emit_shift16(ic, inst);
        }

        break;
    }
    case IR_CMP:
        emit_cmp_inst(ic, inst);
        break;
    case IR_BOOL:
        emit_bool_normalize(ic, inst->ops[0], inst->result);
        break;
    case IR_NEAR_TO_FAR: {
        int known_nonnull = near_pointer_nonnull(ic, inst->ops[0], inst);

        emit_load_word_a(ic, inst->ops[0], 0);
        emit_store_a_word(ic, inst->result, 0);

        if (known_nonnull) {
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
            emit_store_a_word(ic, inst->result, 1);
            break;
        }

        {
            MirBlock *nonnull_bb = mir_func_add_block(ic->mf, "n2f_ok");
            MirBlock *done_bb = mir_func_add_block(ic->mf, "n2f_done");

            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(nonnull_bb->id));
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

            ic->cur = nonnull_bb;
            mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0x007E));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

            ic->cur = done_bb;
            emit_store_a_word(ic, inst->result, 1);
        }

        break;
    }
    case IR_FAR_TO_NEAR:
        emit_load_word_a(ic, inst->ops[0], 0);
        emit_store_a_word(ic, inst->result, 0);
        break;
    case IR_ZEXT:
    case IR_PTR_TO_INT:
    case IR_INT_TO_PTR: {
        IrType src_t = ic->ir->values[inst->ops[0]].type;
        uint32_t src_w = type_word_count(src_t);
        uint32_t dst_w = type_word_count(inst->type);
        uint32_t w;

        // Folded directly at use sites via get_const_word / get_const_far_addr
        if (get_const_def(ic, inst->ops[0]) != NULL) {
            break;
        }

        for (w = 0; w < dst_w; ++w) {
            if (w < src_w) {
                if (w == 0 && src_t == IR_U8 && emit_folded_byte_load_word(ic, inst->ops[0])) {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                    emit_store_a_word(ic, inst->result, w);
                    continue;
                }

                if (w == 0 && src_t == IR_U8 && ic->byte_only && ic->byte_only[inst->ops[0]]) {
                    emit_load_byte_a8(ic, inst->ops[0]);
                } else {
                    emit_load_word_a(ic, inst->ops[0], w);
                }

                if (w == 0 && ir_type_bytes(src_t) == 1u && src_t != IR_I1) {
                    int already_masked = src_t == IR_U8 && u8_word_is_masked(ic, inst->ops[0], 0u);

                    if (!already_masked) {
                        mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                    }
                }

                if (w == 1 && inst->type == IR_PTR24) {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                }
            } else {
                mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
            }

            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_SEXT: {
        IrType src_t = ic->ir->values[inst->ops[0]].type;
        const IrInst *source = ic->ir->values[inst->ops[0]].def_inst;
        uint32_t src_w = type_word_count(src_t);
        uint32_t dst_w = type_word_count(inst->type);
        uint32_t w;
        int byte_source = src_t == IR_I8 && ic->byte_only && ic->byte_only[inst->ops[0]];
        int signed_word = src_t == IR_I8 && source && !byte_source && !ic->folded[inst->ops[0]] &&
                          (source->op == IR_TRUNC || source->op == IR_LOAD ||
                           source->op == IR_SLOT_LOAD || source->op == IR_CONST);

        for (w = 0; w < src_w && w < dst_w; ++w) {
            if (byte_source) {
                emit_load_byte_a8(ic, inst->ops[0]);
            } else {
                emit_load_word_a(ic, inst->ops[0], w);
            }

            if (w == 0 && ir_type_bytes(src_t) == 1u && !signed_word) {
                emit_sign_extend_8_to_16(ic);
            }

            emit_store_a_word(ic, inst->result, w);
        }

        if (dst_w > src_w) {
            emit_load_word_a(ic, inst->result, src_w - 1u);
            emit_sign_fill_from_a(ic, inst->result, src_w, dst_w);
        }

        break;
    }
    case IR_TRUNC: {
        uint32_t dst_w = type_word_count(inst->type);
        const IrKnown *known = &ic->ir->values[inst->ops[0]].known;
        uint32_t w;

        if (ir_type_bytes(inst->type) == 1u &&
            ic->byte_only && ic->byte_only[inst->result]) {
            emit_load_byte_a8(ic, inst->ops[0]);
            emit_store_a_byte(ic, inst->result);
            break;
        }

        for (w = 0; w < dst_w; ++w) {
            emit_load_word_a(ic, inst->ops[0], w);

            if (w == 0) {
                if (inst->type == IR_U8 || inst->type == IR_I1) {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                } else if (inst->type == IR_I8) {
                    if (known->valid && (known->one_mask & 0x80u)) {
                        // A known negative byte can fill its high bits without a test
                        mir_emit(ic->mf, ic->cur, M65_ORA, AM_IMM, MW_A16, mop_imm(0xff00));
                    } else if (known->valid && (known->zero_mask & 0x80u)) {
                        if (ir_type_bytes(ic->ir->values[inst->ops[0]].type) < 2u ||
                            (known->zero_mask & 0xff00u) != 0xff00u) {
                            mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00ff));
                        }
                    } else {
                        emit_sign_extend_8_to_16(ic);
                    }
                }
            }

            emit_store_a_word(ic, inst->result, w);
        }

        break;
    }
    case IR_FTOI:
        emit_ftoi_inst(ic, inst);
        break;
    case IR_ITOF:
        emit_itof_inst(ic, inst);
        break;
    case IR_FEXT:
        emit_load_dp_wide(ic, inst->ops[0], 0x02);
        emit_helper_call(ic, "__fext32_64");
        emit_store_dp_wide(ic, inst->result, 0x02);
        break;
    case IR_FTRUNC:
        emit_load_dp_wide(ic, inst->ops[0], 0x02);
        emit_helper_call(ic, "__ftrunc64_32");
        emit_store_dp_wide(ic, inst->result, 0x02);
        break;
    case IR_SELECT: {
        BitCollectorChain chain;

        if (emit_adjacent_const_select(ic, inst)) {
            break;
        }


        if (match_bit_collector_chain(ic, inst, &chain)) {
            if (chain.count == 1u) {
                emit_carry_cond8(ic, &chain.cond[0]);

                if (ir_type_bytes(inst->type) == 1u && ic->byte_only &&
                    ic->byte_only[inst->result]) {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A8, mop_imm(0));
                    mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A8, mop_none());
                    emit_store_a_byte(ic, inst->result);
                } else {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_IMM, MW_A16, mop_imm(0));
                    mir_emit(ic->mf, ic->cur, M65_ROL, AM_ACC, MW_A16, mop_none());
                    emit_store_a_word(ic, inst->result, 0);
                }
            } else {
                uint32_t b;

                mir_emit(ic->mf, ic->cur, M65_STZ, AM_DP, MW_A16, mop_dp(0x06));

                for (b = chain.count; b-- > 0;) {
                    emit_carry_cond8(ic, &chain.cond[b]);
                    mir_emit(ic->mf, ic->cur, M65_ROL, AM_DP, MW_A8, mop_dp(0x06));
                }

                if (ir_type_bytes(inst->type) == 1u && ic->byte_only &&
                    ic->byte_only[inst->result]) {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A8, mop_dp(0x06));
                    emit_store_a_byte(ic, inst->result);
                } else {
                    mir_emit(ic->mf, ic->cur, M65_LDA, AM_DP, MW_A16, mop_dp(0x06));
                    emit_store_a_word(ic, inst->result, 0);
                }
            }

            break;
        }

        {
            MirBlock *false_bb = mir_func_add_block(ic->mf, "sel_f");
            MirBlock *done_bb = mir_func_add_block(ic->mf, "sel_done");
            uint32_t nw = type_word_count(inst->type);
            uint32_t w;

            emit_load_word_a(ic, inst->ops[0], 0);
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(false_bb->id));

            for (w = 0; w < nw; ++w) {
                emit_load_word_a(ic, inst->ops[1], w);
                emit_store_a_word(ic, inst->result, w);
            }

            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));

            ic->cur = false_bb;

            for (w = 0; w < nw; ++w) {
                emit_load_word_a(ic, inst->ops[2], w);
                emit_store_a_word(ic, inst->result, w);
            }

            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done_bb->id));
            ic->cur = done_bb;
        }

        break;
    }
    case IR_MEMSET: {
        uint32_t count = mir_func_add_vreg(ic->mf, RC_ANY, 2, 0);
        MirBlock *done = mir_func_add_block(ic->mf, "fill_done");
        MirInst *copy;

        done->loop_depth = ic->cur->loop_depth;
        emit_load_word_a(ic, inst->ops[2], 0);
        emit_store_a_vreg(ic, count);
        emit_load_word_x(ic, inst->ops[0]);
        emit_load_byte_a8(ic, inst->ops[1]);
        mir_emit(ic->mf, ic->cur, M65_STA, AM_ABS_X, MW_A8, mop_sym("$0000", 0, 0, 0));
        mir_emit_copy(ic->mf, ic->cur, mop_phys(REG_A), mop_vreg(count), MW_A16);
        mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
        mir_emit(ic->mf, ic->cur, M65_BEQ, AM_REL, MW_ANY, mop_label(done->id));
        mir_emit(ic->mf, ic->cur, M65_TXY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_INY, AM_IMP, MW_ANY, mop_none());
        mir_emit(ic->mf, ic->cur, M65_DEC, AM_ACC, MW_A16, mop_none());
        copy = mir_emit(ic->mf, ic->cur, MP_MVN, AM_IMP, MW_A16, mop_none());
        copy->text = "#$7E";
        copy->text2 = "#$7E";
        mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(done->id));
        ic->cur = done;
        break;
    }
    case IR_CALL:
        emit_call_inst(ic, inst);
        break;
    case IR_INLINE_ASM: {
        const char *p = inst->u.inline_asm.asm_text;

        while (p && *p) {
            while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') {
                ++p;
            }

            if (*p) {
                char line[16];
                MirInst *raw;

                snprintf(line, sizeof line, "    %.3s", p);
                raw = mir_emit(ic->mf, ic->cur, MP_RAW, AM_IMP, MW_ANY, mop_none());
                raw->text = ir_pool_strdup(&ic->mf->pool, line);
                p += 3;
            }
        }

        break;
    }
    case IR_INLINE_MARK: {
        MirInst *m = mir_emit(ic->mf, ic->cur, MP_INLINE_MARK, AM_IMP, MW_ANY, mop_none());

        m->text = inst->u.inline_mark.name
                      ? ir_pool_strdup(&ic->mf->pool, inst->u.inline_mark.name)
                      : "";
        m->aux = (ic->cb && ic->cb->alloc_inline_label)
                     ? ic->cb->alloc_inline_label(ic->cb_ctx)
                     : 0;
        break;
    }
    case IR_BR: {
        IrBlock *dst_ir = ic->ir->blocks[inst->u.br.target];

        emit_block_edge(ic, dst_ir, &inst->u.br.args);
        break;
    }
    case IR_SWITCH: {
        IrValId val = inst->ops[0];
        IrType vt = ic->ir->values[val].type;
        int is_signed = ir_type_is_signed(vt);
        uint32_t count = inst->u.sw.case_count;
        MirBlock *def_bb = ic->block_map[inst->u.sw.default_target];

        if (count == 0u) {
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(def_bb->id));
            break;
        }

        {
            int64_t min_v = inst->u.sw.cases[0].value;
            int64_t max_v = min_v;
            int64_t table_min;
            int64_t table_max;
            uint32_t span;
            int need_bounds = 1;
            const IrKnown *k = &ic->ir->values[val].known;
            MirBlock *targets[64];
            uint32_t tid;

            for (uint32_t ci = 1u; ci < count; ++ci) {
                int64_t cv = inst->u.sw.cases[ci].value;

                if (cv < min_v) {
                    min_v = cv;
                }

                if (cv > max_v) {
                    max_v = cv;
                }
            }

            table_min = min_v;
            table_max = max_v;

            // Expand table by 1-2 default slots when the known range then removes the bounds check
            if (k->valid && !is_signed && min_v >= 0 &&
                k->umin <= (uint64_t)min_v && k->umax >= (uint64_t)max_v) {
                uint64_t kspan = k->umax - k->umin + 1u;

                if (kspan <= 64u && kspan <= (uint64_t)(max_v - min_v + 3)) {
                    table_min = (int64_t)k->umin;
                    table_max = (int64_t)k->umax;
                    need_bounds = 0;
                }
            } else if (k->valid && !is_signed && min_v >= 0 &&
                       k->umin >= (uint64_t)min_v && k->umax <= (uint64_t)max_v) {
                need_bounds = 0;
            } else if (k->valid && is_signed && k->signed_valid &&
                       k->min >= min_v && k->max <= max_v) {
                need_bounds = 0;
            }

            span = (uint32_t)(table_max - table_min + 1);

            for (uint32_t ei = 0; ei < span; ++ei) {
                targets[ei] = def_bb;
            }

            for (uint32_t ci = 0; ci < count; ++ci) {
                int64_t idx = inst->u.sw.cases[ci].value - table_min;

                if (idx >= 0 && (uint64_t)idx < span) {
                    targets[idx] = ic->block_map[inst->u.sw.cases[ci].target];
                }
            }

            tid = mir_func_add_jump_table(ic->mf, targets, span);

            if (ir_type_bytes(vt) == 1u) {
                emit_load_byte_a8(ic, val);

                if (is_signed) {
                    emit_sign_extend_8_to_16(ic);
                } else {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                }
            } else {
                emit_load_word_a(ic, val, 0);
            }

            if (table_min != 0) {
                mir_emit(ic->mf, ic->cur, M65_SEC, AM_IMP, MW_ANY, mop_none());
                mir_emit(ic->mf, ic->cur, M65_SBC, AM_IMM, MW_A16, mop_imm((int32_t)(uint16_t)table_min));
            }

            if (need_bounds) {
                mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm((int32_t)span));
                mir_emit(ic->mf, ic->cur, M65_BCS, AM_REL, MW_ANY, mop_label(def_bb->id));
            }

            mir_emit(ic->mf, ic->cur, M65_ASL, AM_ACC, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_JMP, AM_IND_ABS_X, MW_ANY, mop_imm((int32_t)tid));
        }

        break;
    }
    case IR_COND_BR: {
        IrBlock *t_ir = ic->ir->blocks[inst->u.cond_br.true_target];
        IrBlock *f_ir = ic->ir->blocks[inst->u.cond_br.false_target];
        MirBlock *t_target = ic->block_map[t_ir->id];
        MirBlock *f_target = ic->block_map[f_ir->id];
        MirBlock *t_edge = NULL;
        MirBlock *f_edge = NULL;
        const IrValue *cval = &ic->ir->values[inst->ops[0]];

        if (inst->u.cond_br.true_args.count > 0) {
            t_edge = mir_func_add_block(ic->mf, "br_t");
            t_edge->loop_depth = t_target->loop_depth < ic->cur->loop_depth ?
                                 t_target->loop_depth : ic->cur->loop_depth;
            t_target = t_edge;
        }

        if (inst->u.cond_br.false_args.count > 0) {
            f_edge = mir_func_add_block(ic->mf, "br_f");
            f_edge->loop_depth = f_target->loop_depth < ic->cur->loop_depth ?
                                 f_target->loop_depth : ic->cur->loop_depth;
            f_target = f_edge;
        }

        {
        const IrInst *carry_mask = match_shift_carry_test(ic, inst);

        if (carry_mask) {
            const MirInst *save = ic->cur->last;
            const MirInst *shift = save ? save->prev : NULL;
            const IrInst *shift_ir = inst->prev;
            int left = shift_ir->op == IR_SHL;
            int wide = ir_type_bytes(shift_ir->type) == 4u;
            // The last step of the shift is what leaves the tested bit in carry
            MirOp last_step = wide ? (left ? M65_ROL : M65_ROR) : (left ? M65_ASL : M65_LSR);
            MirOp test = M65_BCS;

            // If instruction selection consumed the shift elsewhere, test the original value
            if (ic->folded[shift_ir->result] || !shift || shift->op != last_step ||
                shift->mode != AM_ACC || shift->width_req != MW_A16 || save->op != M65_STA) {
                emit_load_word_a(ic, carry_mask->ops[0], wide && left ? 1u : 0u);
                mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A16, mop_imm(left ? 0x8000 : 0x0001));
                test = M65_BNE;
            }

            mir_emit(ic->mf, ic->cur, test, AM_REL, MW_ANY, mop_label(t_target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
        } else if (cval->def_inst && cval->def_inst->op == IR_CMP && ic->folded[cval->id]) {
            emit_cmp_branch(ic, cval->def_inst, t_target, f_target);
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
        } else if (cval->def_inst && cval->def_inst->op == IR_BOOL && ic->folded[cval->id]) {
            IrValId bsrc = cval->def_inst->ops[0];
            IrType bst = ic->ir->values[bsrc].type;
            uint32_t nw = type_word_count(bst);
            const IrInst *source = ic->ir->values[bsrc].def_inst;
            const IrInst *wide_literal = ic->folded[bsrc] ? wide_boolean_mask(ic, cval->def_inst) : NULL;
            uint16_t mask;

            if (wide_literal) {
                emit_wide_mask_branch(ic, source, wide_literal, t_target);
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
                goto cond_br_edges;
            } else if (bst == IR_U8 && ic->folded[bsrc] && source && source->op == IR_AND &&
                get_const_word(ic, source->ops[1], 0, &mask)) {
                emit_load_byte_a8(ic, source->ops[0]);
                mir_emit(ic->mf, ic->cur, M65_BIT, AM_IMM, MW_A8, mop_imm(mask & 0xffu));
                mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(t_target->id));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
                goto cond_br_edges;
            } else if (bst == IR_F32) {
                emit_load_word_a(ic, bsrc, 1);
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x7FFF));
                emit_alu_word(ic, M65_ORA, bsrc, 0);
            } else if (bst == IR_F64) {
                emit_load_word_a(ic, bsrc, 3);
                mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x7FFF));
                emit_alu_word(ic, M65_ORA, bsrc, 2);
                emit_alu_word(ic, M65_ORA, bsrc, 1);
                emit_alu_word(ic, M65_ORA, bsrc, 0);
            } else if (ir_type_bytes(bst) == 1u &&
                       ((ic->byte_only && ic->byte_only[bsrc]) ||
                        (ic->folded && ic->folded[bsrc]))) {
                AddrTile tile;
                MirOp branch = M65_BNE;

                if (ic->folded[bsrc] && member_byte_test_tile(ic, cval->def_inst, &tile)) {
                    emit_tile_setup_x(ic, &tile);
                    emit_byte_as_word(ic, &tile, -1);
                    mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0x0100));
                    branch = M65_BCS;
                } else {
                    emit_load_byte_a8(ic, bsrc);
                }

                mir_emit(ic->mf, ic->cur, branch, AM_REL, MW_ANY, mop_label(t_target->id));
                mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
                goto cond_br_edges;
            } else {
                uint32_t w;

                emit_load_word_a(ic, bsrc, 0);

                if (ir_type_bytes(bst) == 1u && bst != IR_I1) {
                    mir_emit(ic->mf, ic->cur, M65_AND, AM_IMM, MW_A16, mop_imm(0x00FF));
                }

                for (w = 1; w < nw; ++w) {
                    emit_alu_word(ic, M65_ORA, bsrc, w);
                }
            }

            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(t_target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
        } else if (ir_type_bytes(cval->type) == 1u &&
                   ((ic->byte_only && ic->byte_only[inst->ops[0]]) ||
                    (ic->folded && ic->folded[inst->ops[0]]))) {
            emit_load_byte_a8(ic, inst->ops[0]);
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(t_target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
        } else {
            emit_load_word_a(ic, inst->ops[0], 0);
            mir_emit(ic->mf, ic->cur, M65_CMP, AM_IMM, MW_A16, mop_imm(0));
            mir_emit(ic->mf, ic->cur, M65_BNE, AM_REL, MW_ANY, mop_label(t_target->id));
            mir_emit(ic->mf, ic->cur, M65_BRA, AM_REL, MW_ANY, mop_label(f_target->id));
        }
        }

    cond_br_edges:

        if (t_edge) {
            ic->cur = t_edge;
            emit_block_edge(ic, t_ir, &inst->u.cond_br.true_args);
        }

        if (f_edge) {
            ic->cur = f_edge;
            emit_block_edge(ic, f_ir, &inst->u.cond_br.false_args);
        }

        break;
    }
    case IR_RET:
        emit_return(ic, inst->op_count ? inst->ops[0] : IR_VAL_NONE);
        break;
    case IR_UNREACHABLE:
        // A terminated error path has no register liveness into the following block
        mir_emit(ic->mf, ic->cur, MP_UNREACHABLE, AM_IMP, MW_ANY, mop_none());
        break;
    default:
        break;
    }
}

static int instruction_uses_result(const IrInst *use, const IrInst *def)
{
    unsigned i;

    for (i = 0; i < use->op_count; ++i) {
        if (use->ops[i] != IR_VAL_NONE && use->ops[i] == def->result) {
            return 1;
        }
    }

    return 0;
}

static IrInst *predicate_producer_start(const IrInst *predicate, const IrInst *address)
{
    IrInst *store = predicate->prev;
    IrInst *producer;
    IrInst *start;

    // A store of the compared value preserves N and Z
    if (!store || store->op != IR_STORE) {
        return NULL;
    }

    producer = store->prev;

    if (!producer || (producer->op != IR_ADD && producer->op != IR_SUB) ||
        store->ops[1] != producer->result || predicate->ops[0] != producer->result ||
        instruction_uses_result(address, producer)) {
        return NULL;
    }

    start = producer;

    // Keep the load and its address together for instruction selection
    while (start->prev && (start->prev->op == IR_LOAD || start->prev->op == IR_PTR_ADD) &&
           instruction_uses_result(start, start->prev) &&
           !instruction_uses_result(address, start->prev)) {
        start = start->prev;
    }

    return start;
}

static void schedule_branch_predicates(IrFunc *f)
{
    uint32_t bi;

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *branch = block->last;
        IrInst *predicate;
        IrInst *scan;
        int has_work = 0;

        if (!branch || branch->op != IR_COND_BR || f->values[branch->ops[0]].use_count != 1u) {
            continue;
        }

        predicate = f->values[branch->ops[0]].def_inst;

        if (!predicate || predicate->block_id != bi || predicate->next == branch ||
            (predicate->op != IR_CMP && predicate->op != IR_BOOL) ||
            ir_type_is_float(f->values[predicate->ops[0]].type)) {
            continue;
        }

        // Finish independent address and counter calculations before setting the branch flags
        for (scan = predicate->next; scan != branch; scan = scan->next) {
            if (scan->op == IR_PTR_ADD || scan->op == IR_SYM_ADDR || scan->op == IR_PTR_TO_INT ||
                scan->op == IR_ADD || scan->op == IR_SUB || scan->op == IR_ZEXT) {
                has_work = 1;
            } else if (scan->op != IR_CONST && scan->op != IR_NOP) {
                break;
            }
        }

        if (scan == branch && has_work) {
            IrInst *address = predicate->next;
            IrInst *start = address->next == branch ? predicate_producer_start(predicate, address) : NULL;

            if (start) {
                ir_block_remove(block, address);
                ir_block_insert_before(block, start, address);
                continue;
            }

            ir_block_remove(block, predicate);
            ir_block_insert_before(block, branch, predicate);
        }
    }
}

// A short chain of word stores can keep the fill value in A while X wraps normally
static const IrInst *emit_near_word_fill(IselCtx *ic, const IrInst *first)
{
    const IrFunc *f = ic->ir;
    const IrInst *last = first;
    const IrInst *initial;
    IrValId value, cursor, root, final_address = IR_VAL_NONE;
    AddrTile tile;
    int32_t start = 0, stride, offset;
    unsigned count;
    int use_displacements;
    int no_wrap = 1;
    int index_wrap = 0;

    if (first->op != IR_STORE || first->u.mem.access_bytes != 2u ||
        (first->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        (ic->parser && ic->parser->no_body_optimizations)) {
        return first;
    }

    value = first->ops[1];
    cursor = first->ops[0];

    if (!first->next || first->next->op != IR_PTR_ADD) {
        return first;
    }

    initial = f->values[cursor].def_inst;
    root = cursor;

    if (initial && initial->op == IR_PTR_ADD && initial->op_count == 1u &&
        initial->type == IR_PTR16 && initial->u.ptr_add.imm_offset == -2 &&
        first->next->ops[0] == initial->ops[0] && first->next->u.ptr_add.imm_offset == -4) {
        root = initial->ops[0];
        start = -2;
    }

    stride = first->next->u.ptr_add.imm_offset - start;

    if (stride != -2 && (stride < 2 || stride > 32)) {
        return first;
    }

    if (!ir_type_is_int(f->values[value].type) || ir_type_bytes(f->values[value].type) != 2u ||
        (ic->folded[value] && f->values[value].def_inst->op != IR_CONST &&
         f->values[value].def_inst->op != IR_PARAM) ||
        !match_address_tile(ic, cursor, 2u, &tile) || tile.kind != ADDR_TILE_NEAR_PTR ||
        tile.is_zp || tile.prefer_y || tile.offset != 0) {
        return first;
    }

    for (count = 0, offset = start + stride; count < 4u; offset += stride) {
        const IrInst *step = last->next;
        const IrInst *store = step ? step->next : NULL;

        if (!step || step->op != IR_PTR_ADD || step->type != IR_PTR16 ||
            step->op_count != 1u || step->ops[0] != root || step->u.ptr_add.imm_offset != offset ||
            (stride > 0 && f->values[step->result].use_count != 1u) ||
            !store || store->op != IR_STORE || store->ops[0] != step->result ||
            store->ops[1] != value || store->u.mem.access_bytes != 2u ||
            store->u.mem.flags != first->u.mem.flags) {
            break;
        }

        last = store;
        no_wrap &= (step->u.ptr_add.flags & IR_MEM_NOWRAP) != 0u;
        index_wrap |= (step->u.ptr_add.flags & IR_MEM_INDEX_WRAP) != 0u;
        ++count;

        if (f->values[step->result].use_count != 1u) {
            final_address = step->result;
            break;
        }
    }

    if (count < 2u) {
        return first;
    }

    // Absolute indexing may carry into the next bank, unlike a near pointer increment. When the
    // first store goes through the cursor itself, that store proves the later ones stay in its bank,
    // as it does for any other constant offset from a dereferenced near pointer
    use_displacements = stride > 0 &&
        (no_wrap || (start == 0 && !index_wrap) ||
         ((!ic->parser || !ic->parser->no_known_values) &&
          ir_unsigned_max_at(f, cursor, first->block_id) <= 65534u - (uint32_t)stride * count));
    emit_tile_setup_x(ic, &tile);
    emit_load_word_a(ic, value, 0);
    emit_tile_mem_op(ic, M65_STA, MW_A16, &tile, 0, 0);

    offset = stride;

    for (const IrInst *store = first; store != last; store = store->next->next) {
        // Later address selection must not reuse an intermediate address held only in X
        ic->folded[store->next->result] = store->next->result != final_address;

        if (!use_displacements && (stride == 2 || stride == -2)) {
            MirOp update = stride > 0 ? M65_INX : M65_DEX;

            mir_emit(ic->mf, ic->cur, update, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, update, AM_IMP, MW_ANY, mop_none());
        } else if (!use_displacements) {
            mir_emit(ic->mf, ic->cur, M65_TXA, AM_IMP, MW_A16, mop_none());
            mir_emit(ic->mf, ic->cur, M65_CLC, AM_IMP, MW_ANY, mop_none());
            mir_emit(ic->mf, ic->cur, M65_ADC, AM_IMM, MW_A16, mop_imm(stride));
            mir_emit(ic->mf, ic->cur, M65_TAX, AM_IMP, MW_A16, mop_none());
            emit_load_word_a(ic, value, 0);
        }

        emit_tile_mem_op(ic, M65_STA, MW_A16, &tile, use_displacements ? offset : 0, 0);
        offset += stride;
    }

    if (final_address) {
        mir_emit_copy(ic->mf, ic->cur, mop_vreg(vreg_w(ic, final_address, 0)), mop_phys(REG_X), MW_A16);
    }

    return last;
}

// A promoted parameter has no writes to its incoming stack slot
static int promoted_stack_parameter(const IselCtx *ic, uint32_t index)
{
    for (uint32_t sid = 0; sid < ic->ir->slot_count; ++sid) {
        const IrSlot *slot = &ic->ir->slots[sid];

        if (slot->is_param && slot->param_index == (int32_t)index && slot->promoted) {
            return 1;
        }
    }

    return 0;
}

// Load an unused far argument after the call that would make its two words spill
static void delay_far_parameter_loads(IselCtx *ic)
{
    IrBlock *entry = ic->ir->blocks[0];
    IrInst *next;

    for (IrInst *param = entry->first; param && param->op == IR_PARAM; param = next) {
        IrInst *use;
        uint32_t index = param->u.param.index;
        int crossed_call = 0;

        next = param->next;

        if (param->type != IR_PTR24 || index >= ic->param_count || ic->param_reg[index] >= 0 ||
            ic->folded[param->result] || ic->ir->values[param->result].use_count <= 2u ||
            !promoted_stack_parameter(ic, index)) {
            continue;
        }

        for (use = next; use && use->op != IR_INLINE_ASM; use = use->next) {
            if (ir_inst_uses_value(use, param->result)) {
                break;
            }

            crossed_call |= use->op == IR_CALL;
        }

        if (use && use->op != IR_INLINE_ASM && crossed_call) {
            ir_block_remove(entry, param);
            ir_block_insert_before(entry, use, param);
        }
    }
}

static IrBlock *later_parameter_block(const IrFunc *f, IrValId value)
{
    IrBlockId target = IR_BLOCK_NONE;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM) {
                return NULL;
            }

            if (!ir_inst_uses_value(inst, value)) {
                continue;
            }

            if (!bi || !block->reachable) {
                return NULL;
            }

            if (target == IR_BLOCK_NONE) {
                target = bi;
            }

            while (!ir_block_dominates(f, target, bi)) {
                target = f->blocks[target]->idom;
            }

            if (!target) {
                return NULL;
            }
        }
    }

    return target != IR_BLOCK_NONE && !f->blocks[target]->loop_depth ? f->blocks[target] : NULL;
}

// Leave the incoming value in A for the entry calculation before loading a later argument
static void delay_word_parameter_loads(IselCtx *ic, IrValId incoming_a)
{
    IrBlock *entry = ic->ir->blocks[0];
    const IrInst *first = entry->first;
    IrInst *next;

    while (first && (first->op == IR_PARAM || first->op == IR_CONST ||
                     first->op == IR_SYM_ADDR || first->op == IR_SLOT_ADDR)) {
        first = first->next;
    }

    if (incoming_a == IR_VAL_NONE || !first || !ir_inst_uses_value(first, incoming_a)) {
        return;
    }

    for (IrInst *param = entry->first; param && param->op == IR_PARAM; param = next) {
        uint32_t index = param->u.param.index;
        IrBlock *target;
        IrInst *use;

        next = param->next;

        if ((param->type != IR_I16 && param->type != IR_U16) || index >= ic->param_count ||
            ic->param_reg[index] >= 0 || ic->folded[param->result] ||
            !promoted_stack_parameter(ic, index)) {
            continue;
        }

        target = later_parameter_block(ic->ir, param->result);

        if (!target || !target->last) {
            continue;
        }

        for (use = target->first; use != target->last; use = use->next) {
            if (ir_inst_uses_value(use, param->result)) {
                break;
            }
        }

        ir_block_remove(entry, param);
        ir_block_insert_before(target, use, param);
        ic->ir->values[param->result].def_block = target->id;
    }
}

MirFunc *mir_isel(IrFunc *f, const Parser *p, const IrEmitCallbacks *cb, void *ctx)
{
    IselCtx ic;
    uint32_t i;
    int32_t stack_off = f->has_sret ? 2 : 0;
    IrValId reg0_val = IR_VAL_NONE;
    IrValId reg1_val = IR_VAL_NONE;

    select_near_string_calls(f, p);

    // Lowering already chooses zero for undefined values. Make them cheap to reload at each use
    for (i = 0; i < f->block_count; ++i) {
        for (IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_UNDEF) {
                inst->op = IR_CONST;
                inst->u.imm.u64 = 0u;
            }
        }
    }

    ir_func_recompute_uses(f);
    schedule_branch_predicates(f);

    if (!f->dom_valid) {
        ir_func_compute_doms(f);
    }

    memset(&ic, 0, sizeof ic);
    ic.ir = f;
    ic.guards = ir_guard_index_create(f); // only instruction moves follow, which keep it valid
    ic.parser = p;
    find_shared_cursor_loop(&ic);
    ic.cb = cb;
    ic.cb_ctx = ctx;
    ic.mf = mir_func_create(f->name, f->func_id);
    ic.mf->ir_func = f;
    ic.mf->is_interrupt = f->is_interrupt;
    ic.mf->interrupt_kind = f->interrupt_kind;
    ic.mf->is_internal = f->is_internal;
    ic.mf->is_long_return = f->is_long_return;
    ic.va_in_slot = UINT32_MAX;

    ic.val_words = calloc((size_t)f->value_count * 4u, sizeof *ic.val_words);
    ic.slot_map = calloc(f->slot_count ? f->slot_count : 1u, sizeof *ic.slot_map);
    ic.block_map = calloc(f->block_count, sizeof *ic.block_map);
    ic.far_cursors = calloc(f->value_count, sizeof *ic.far_cursors);
    ic.folded = calloc(f->value_count ? f->value_count : 1u, sizeof *ic.folded);
    ic.byte_only = calloc(f->value_count ? f->value_count : 1u, sizeof *ic.byte_only);
    ic.pushed_arg = calloc(f->value_count ? f->value_count : 1u, sizeof *ic.pushed_arg);
    ic.packed_sample_lane = calloc(f->value_count ? f->value_count : 1u, sizeof *ic.packed_sample_lane);

    if (f->has_sret) {
        ic.sret_in_slot = mir_func_add_slot(ic.mf, "$sret", 2, 2);
        ic.mf->slots[ic.sret_in_slot].is_param = 1;
        ic.mf->slots[ic.sret_in_slot].param_offset = 0;
    }

    ic.param_count = ir_abi_param_count(f);

    ic.param_slot = calloc(ic.param_count ? ic.param_count : 1u, sizeof *ic.param_slot);
    ic.param_reg = calloc(ic.param_count ? ic.param_count : 1u, sizeof *ic.param_reg);

    for (i = 0; i < ic.param_count; ++i) {
        const IrPrivateAbi *abi = f->ast_func ? &f->ast_func->private_abi : NULL;
        uint32_t source_index = abi && abi->active ? abi->source_index[i] : i;
        Type pt = f->ast_func ? ir_private_argument_type(f->ast_func, source_index)
                              : f->symbol->params[source_index];

        if (ast_register_parameter(p, i, pt)) {
            ic.param_reg[i] = (int32_t)i;
        } else {
            uint32_t aw = ast_structure_object(pt) ? ast_type_width(p, pt) : ast_reg_width(p, pt);
            uint32_t aligned = (aw + 1u) & ~1u;
            uint32_t mslot = mir_func_add_slot(ic.mf, f->symbol->param_names[source_index], aligned, 2);

            ic.mf->slots[mslot].is_param = 1;
            ic.mf->slots[mslot].param_offset = stack_off;
            ic.param_slot[i] = mslot;
            ic.param_reg[i] = -1;
            stack_off += (int32_t)aligned;
        }
    }

    // A removed local still has a ZIR slot id, but needs no space in the machine frame
    for (i = 0; i < f->block_count; ++i) {
        const IrInst *inst;

        for (inst = f->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM) {
                memset(ic.slot_map, 1, f->slot_count * sizeof *ic.slot_map);
            } else if (inst->op == IR_SLOT_ADDR || inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) {
                ic.slot_map[inst->u.slot.slot_id] = 1u;
            } else if (inst->op == IR_VA_START && ic.va_in_slot == UINT32_MAX) {
                ic.va_in_slot = mir_func_add_slot(ic.mf, "$va_args", 2, 2);
                ic.mf->slots[ic.va_in_slot].is_param = 1;
                ic.mf->slots[ic.va_in_slot].param_offset = (int32_t)inst->u.va.fixed_arg_bytes;
            }
        }
    }

    // Map unpromoted slots, reusing incoming stack storage where possible
    for (i = 0; i < f->slot_count; ++i) {
        const IrSlot *s = &f->slots[i];

        if (s->promoted || (!s->is_param && !ic.slot_map[i])) {
            continue;
        }

        if (s->is_param && s->param_index >= 0 && ic.param_reg[s->param_index] < 0 &&
            (s->is_aggregate || s->uses_incoming_stack)) {
            ic.slot_map[i] = ic.param_slot[s->param_index];
            ic.mf->slots[ic.slot_map[i]].addr_taken = s->addr_taken;
            continue;
        }

        {
            uint32_t sz = (s->size + 1u) & ~1u;
            uint32_t mslot = mir_func_add_slot(ic.mf, s->name, sz ? sz : 2u, s->align);

            ic.mf->slots[mslot].addr_taken = s->addr_taken;
            ic.slot_map[i] = mslot;
        }
    }

    for (i = 0; i < f->block_count; ++i) {
        ic.block_map[i] = mir_func_add_block(ic.mf, f->blocks[i]->name);
        ic.block_map[i]->loop_depth = f->blocks[i]->loop_depth;
        ic.block_map[i]->cold = f->blocks[i]->cold;
    }

    if (ic.mf->is_interrupt) {
        ic.interrupt_exit_bb = mir_func_add_block(ic.mf, "irq_exit");
    }

    {
        const IrInst *inst;

        for (inst = f->blocks[0]->first; inst; inst = inst->next) {
            if (inst->op == IR_PARAM && inst->u.param.index < ic.param_count) {
                int32_t reg = ic.param_reg[inst->u.param.index];

                if (reg == 0) {
                    reg0_val = inst->result;
                } else if (reg == 1) {
                    reg1_val = inst->result;
                }
            }
        }
    }

    ic.cur = ic.block_map[0];

    if (reg1_val != IR_VAL_NONE) {
        mir_emit_copy(ic.mf, ic.cur, mop_vreg(vreg_w(&ic, reg1_val, 0)),
                      mop_phys(REG_A), MW_A16);
    }

    if (reg0_val != IR_VAL_NONE) {
        mir_emit_copy(ic.mf, ic.cur, mop_vreg(vreg_w(&ic, reg0_val, 0)),
                      mop_phys(REG_X), MW_A16);
    }

    // Form the destination before loading a repeated store value from the stack
    if (!p || !p->no_body_optimizations) {
        IrBlock *entry = f->blocks[0];
        IrInst *store = entry->first;
        int address_first = 0;

        while (store && (store->op == IR_PARAM || store->op == IR_CONST ||
                         store->op == IR_SYM_ADDR || store->op == IR_PTR_ADD)) {
            address_first |= store->op == IR_PTR_ADD;
            store = store->next;
        }

        if (address_first && store && store->op == IR_STORE && store->u.mem.access_bytes == 2u) {
            const IrValue *value = &f->values[store->ops[1]];
            IrInst *param = value->def_inst;

            if (value->use_count > 2u && param && param->op == IR_PARAM &&
                param->block_id == entry->id && param->u.param.index < ic.param_count &&
                ic.param_reg[param->u.param.index] < 0) {
                IrInst *scan = param->next;

                while (scan != store && scan && !ir_inst_uses_value(scan, param->result)) {
                    scan = scan->next;
                }

                if (scan == store) {
                    ir_block_remove(entry, param);
                    ir_block_insert_before(entry, store, param);
                }
            }
        }
    }

    // Schedule entry pure compute on incoming A (reg1) before independent compute on X (reg0)
    if (reg0_val != IR_VAL_NONE && reg1_val != IR_VAL_NONE && f->block_count > 0) {
        IrBlock *b0 = f->blocks[0];
        IrInst *first_op = b0->first;

        while (first_op &&
               (first_op->op == IR_PARAM || first_op->op == IR_CONST ||
                first_op->op == IR_SYM_ADDR || first_op->op == IR_SLOT_ADDR)) {
            first_op = first_op->next;
        }

        if (first_op &&
            (first_op->op == IR_ADD || first_op->op == IR_SUB || first_op->op == IR_AND ||
             first_op->op == IR_OR || first_op->op == IR_XOR || first_op->op == IR_SHL ||
             first_op->op == IR_LSHR) &&
            ir_type_bytes(first_op->type) <= 2u &&
            first_op->op_count == 2u &&
            (first_op->ops[0] == reg0_val || first_op->ops[1] == reg0_val) &&
            first_op->ops[0] != reg1_val && first_op->ops[1] != reg1_val) {
            IrInst *second_op = first_op->next;

            while (second_op &&
                   (second_op->op == IR_CONST ||
                    ((second_op->op == IR_ZEXT || second_op->op == IR_SEXT ||
                      second_op->op == IR_TRUNC) &&
                     second_op->op_count == 1u &&
                     ir_type_bytes(second_op->type) ==
                         ir_type_bytes(f->values[second_op->ops[0]].type)))) {
                second_op = second_op->next;
            }

            if (second_op &&
                (second_op->op == IR_ADD || second_op->op == IR_SUB || second_op->op == IR_AND ||
                 second_op->op == IR_OR || second_op->op == IR_XOR || second_op->op == IR_SHL ||
                 second_op->op == IR_LSHR) &&
                ir_type_bytes(second_op->type) <= 2u &&
                second_op->op_count == 2u &&
                (second_op->ops[0] == reg1_val || second_op->ops[1] == reg1_val) &&
                second_op->ops[0] != first_op->result && second_op->ops[1] != first_op->result) {
                // Move second_op (and any IR_CONST it uses) before first_op
                IrInst *mv = first_op->next;

                while (mv) {
                    IrInst *mv_next = mv->next;

                    if (mv == second_op ||
                        (mv->op == IR_CONST &&
                         (mv->result == second_op->ops[0] || mv->result == second_op->ops[1]))) {
                        ir_block_remove(b0, mv);
                        ir_block_insert_before(b0, first_op, mv);
                    }

                    if (mv == second_op) {
                        break;
                    }

                    mv = mv_next;
                }
            }
        }
    }

    if (!p || (!p->no_register_loops && !p->no_body_optimizations)) {
        mark_far_cursors(&ic);
    }

    mark_folded_insts(&ic);

    if (!p || (!p->no_body_optimizations && !p->no_indexed_operands && !p->no_strength_reduction &&
               p->lut_synthesis_mode >= OPT_LUT_SMALL)) {
        mark_bit_pairs(&ic);
    }

    if (!p || !p->no_body_optimizations) {
        mark_pushed_call_arguments(&ic);
        delay_word_parameter_loads(&ic, reg1_val);
        delay_far_parameter_loads(&ic);
    }

    for (i = 0; i < f->block_count; ++i) {
        const IrBlock *b = f->blocks[i];
        const IrInst *inst;

        ic.cur = ic.block_map[i];

        for (inst = b->first; inst; inst = inst->next) {
            const IrInst *last;

            ic.cur_ir_inst = inst;
            last = emit_near_word_fill(&ic, inst);

            if (last == inst) {
                isel_inst(&ic, inst, inst->next);
            }

            inst = last;
        }
    }

    if (ic.interrupt_exit_bb) {
        mir_emit(ic.mf, ic.interrupt_exit_bb, M65_RTI, AM_IMP, MW_A16, mop_none());
    }

    free(ic.val_words);
    free(ic.slot_map);
    free(ic.param_slot);
    free(ic.param_reg);
    free(ic.block_map);
    free(ic.far_cursors);
    free(ic.folded);
    free(ic.byte_only);
    free(ic.pushed_arg);
    free(ic.packed_sample_lane);
    free(ic.in_cursor_loop);
    ir_guard_index_destroy(ic.guards);

    mir_func_rebuild_cfg(ic.mf);
    return ic.mf;
}
