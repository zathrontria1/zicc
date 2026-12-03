// Deterministic AST -> ZIR lowering for the full supported C and SNES target subset

#include "ir_backend.h"
#include "../headers/float_constants.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Statement *stmt;
    IrBlock *block;
} CaseBlockMap;

typedef struct {
    Parser *parser;
    Function *ast_func;
    IrFunc *ir;
    IrBlock *cur;
    int failed;
    int record_uses;
    char *reason;
    size_t reason_cap;

    // Growable arrays, released by lower_free
    Symbol **slot_syms;
    IrSlotId *slot_ids;
    uint32_t slot_map_count, slot_sym_capacity, slot_id_capacity;

    IrBlock **break_stack;
    uint32_t break_depth, break_capacity;
    IrBlock **continue_stack;
    uint32_t continue_depth, continue_capacity;

    IrBlock **goto_blocks; // indexed by jump_label (0..jump_label_count-1)
    uint32_t goto_count;

    CaseBlockMap *case_map;
    uint32_t case_map_count, case_map_capacity;
} LowerCtx;

// Grow a lowering array so it holds at least needed entries
static void *lower_grow(void *items, uint32_t *capacity, uint32_t needed, size_t entry_size)
{
    uint32_t grown = *capacity ? *capacity * 2u : 16u;
    void *bigger;

    if (needed <= *capacity) {
        return items;
    }

    while (grown < needed) {
        grown *= 2u;
    }

    bigger = realloc(items, grown * entry_size);

    if (!bigger) {
        fputs("zicc: out of memory lowering to ZIR\n", stderr);
        exit(EXIT_FAILURE);
    }

    *capacity = grown;
    return bigger;
}

static void lower_push_break(LowerCtx *lc, IrBlock *target)
{
    lc->break_stack = lower_grow(lc->break_stack, &lc->break_capacity, lc->break_depth + 1u,
                                 sizeof *lc->break_stack);
    lc->break_stack[lc->break_depth++] = target;
}

static void lower_push_continue(LowerCtx *lc, IrBlock *target)
{
    lc->continue_stack = lower_grow(lc->continue_stack, &lc->continue_capacity,
                                    lc->continue_depth + 1u, sizeof *lc->continue_stack);
    lc->continue_stack[lc->continue_depth++] = target;
}

static void lower_free(LowerCtx *lc)
{
    free(lc->goto_blocks);
    free(lc->slot_syms);
    free(lc->slot_ids);
    free(lc->break_stack);
    free(lc->continue_stack);
    free(lc->case_map);
    lc->goto_blocks = NULL;
    lc->slot_syms = NULL;
    lc->slot_ids = NULL;
    lc->break_stack = NULL;
    lc->continue_stack = NULL;
    lc->case_map = NULL;
}

static void lower_fail(LowerCtx *lc, const char *fmt, ...)
{
    va_list args;

    if (lc->failed) {
        return;
    }

    lc->failed = 1;

    if (lc->reason && lc->reason_cap > 0) {
        va_start(args, fmt);
        vsnprintf(lc->reason, lc->reason_cap, fmt, args);
        va_end(args);
    }
}

static int is_wide_c_type(const Parser *p, Type t)
{
    (void)p;

    if (t.pointers || t.array) {
        return 0;
    }

    return t.base == TY_LONGLONG || t.base == TY_DOUBLE;
}

static IrAddrSpace symbol_addr_space(const Symbol *s)
{
    if (!s) {
        return AS_NEAR;
    }

    if (s->owner && !s->storage) {
        return AS_STACK;
    }

    if (s->storage) {
        s = s->storage;
    }

    if (s->dpage) {
        return AS_DP;
    }

    if (s->loram) {
        return AS_LORAM;
    }

    if (s->wram == WRAM_HIRAM) {
        return AS_HIRAM;
    }

    if (s->wram == WRAM_XBANK) {
        return AS_XBANK;
    }

    if (s->wram >= WRAM_SRAM_FIRST) {
        return AS_SRAM;
    }

    if (s->runtime_ram) {
        return AS_FAR;
    }

    if (s->type.banked) {
        return AS_ROM;
    }

    return AS_NEAR;
}

static int is_far_addr_space(IrAddrSpace as)
{
    return as == AS_FAR || as == AS_ROM || as == AS_HIRAM ||
           as == AS_XBANK || as == AS_SRAM;
}

static int lower_type(LowerCtx *lc, Type t, IrType *out_type, IrAddrSpace *out_as)
{
    if (t.array) {
        if (t.banked) {
            *out_type = IR_PTR24;
            *out_as = AS_FAR;
        } else {
            *out_type = IR_PTR16;
            *out_as = AS_NEAR;
        }

        return 1;
    }

    if (ast_function_type(t)) {
        *out_type = IR_PTR24;
        *out_as = AS_ROM;
        return 1;
    }

    if (t.pointers) {
        if (ast_far_pointer(t)) {
            *out_type = IR_PTR24;
            *out_as = AS_FAR;
        } else {
            *out_type = IR_PTR16;
            *out_as = AS_NEAR;
        }

        return 1;
    }

    *out_as = AS_NONE;

    switch (t.base) {
    case TY_VOID:
        *out_type = IR_VOID;
        return 1;
    case TY_CHAR:
        if (t.is_bool) {
            *out_type = IR_I1;
        } else {
            *out_type = t.is_unsigned ? IR_U8 : IR_I8;
        }

        return 1;
    case TY_INT:
        *out_type = t.is_unsigned ? IR_U16 : IR_I16;
        return 1;
    case TY_LONG:
        *out_type = t.is_unsigned ? IR_U32 : IR_I32;
        return 1;
    case TY_LONGLONG:
        *out_type = t.is_unsigned ? IR_U64 : IR_I64;
        return 1;
    case TY_FLOAT:
        *out_type = IR_F32;
        return 1;
    case TY_DOUBLE:
        *out_type = lc->parser->binary64 ? IR_F64 : IR_F32;
        return 1;
    case TY_STRUCT:
        // Aggregate objects are passed around by address in ZIR
        *out_type = t.banked ? IR_PTR24 : IR_PTR16;
        *out_as = t.banked ? AS_FAR : AS_NEAR;
        return 1;
    default:
        lower_fail(lc, "unsupported type base %d", (int)t.base);
        return 0;
    }
}

static IrSlotId find_local_slot(const LowerCtx *lc, const Symbol *s)
{
    uint32_t i;

    for (i = 0; i < lc->slot_map_count; ++i) {
        if (lc->slot_syms[i] == s) {
            return lc->slot_ids[i];
        }
    }

    return IR_SLOT_NONE;
}

static IrBlock *find_case_block(const LowerCtx *lc, const Statement *s)
{
    uint32_t i;

    for (i = 0; i < lc->case_map_count; ++i) {
        if (lc->case_map[i].stmt == s) {
            return lc->case_map[i].block;
        }
    }

    return NULL;
}

static int block_terminated(const IrBlock *b)
{
    return b && b->last && ir_op_is_terminator(b->last->op);
}

static IrType common_arith_type(IrType a, IrType b)
{
    uint32_t ba;
    uint32_t bb;
    int ua;
    int ub;

    if (a == IR_F64 || b == IR_F64) {
        return IR_F64;
    }

    if (a == IR_F32 || b == IR_F32) {
        return IR_F32;
    }

    ba = ir_type_bytes(a);
    bb = ir_type_bytes(b);
    ua = !ir_type_is_signed(a);
    ub = !ir_type_is_signed(b);

    if (ba < 2u) {
        ba = 2u;
        ua = 0;
    }

    if (bb < 2u) {
        bb = 2u;
        ub = 0;
    }

    if (ba > bb) {
        return ba == 8u ? (ua ? IR_U64 : IR_I64) : (ua ? IR_U32 : IR_I32);
    }

    if (bb > ba) {
        return bb == 8u ? (ub ? IR_U64 : IR_I64) : (ub ? IR_U32 : IR_I32);
    }

    if (ba == 8u) {
        return (ua || ub) ? IR_U64 : IR_I64;
    }

    if (ba == 4u) {
        return (ua || ub) ? IR_U32 : IR_I32;
    }

    return (ua || ub) ? IR_U16 : IR_I16;
}

static IrValId lower_wide_float_literal(LowerCtx *lc, uint64_t raw, int is_unsigned)
{
    Binary32Endpoints ends = binary32_integer_endpoints(raw, is_unsigned);
    IrFunc *f = lc->ir;
    IrBlock *b = lc->cur;
    IrValId mode_addr, mode, mask, test, away, toward;
    IrInst *raise;

    if (ends.toward_zero == ends.away_from_zero) {
        return ir_build_const(f, b, IR_F32, ends.toward_zero)->result;
    }

    // Raising the sticky flag is observable even when the converted value goes unused
    raise = ir_inst_create(f, IR_CALL, IR_VOID, AS_NONE);
    raise->u.call.callee_name = "__fp_raise";
    raise->u.call.is_helper = 1;
    raise->u.call.fixed_param_count = 1;
    raise->u.call.arg_types = ir_pool_alloc(&f->pool, sizeof(IrType), 4);
    raise->u.call.arg_types[0] = IR_U16;
    ir_vallist_push(f, &raise->u.call.args, ir_build_const(f, b, IR_U16, 16)->result);
    ir_block_append(b, raise);

    if (lc->parser->rom_default_rounding) {
        uint32_t bits = ends.nearest_is_away ? ends.away_from_zero : ends.toward_zero;

        return ir_build_const(f, b, IR_F32, bits)->result;
    }

    mode_addr = ir_build_sym_addr(f, b, IR_PTR16, AS_NEAR, NULL, NULL, "__fp_round_mode", 0, -1)->result;
    mode = ir_build_load(f, b, IR_U16, AS_NONE, mode_addr, AS_NEAR, 0, 2)->result;

    // Modes are nearest, down, up, and toward zero in that order
    if (ends.nearest_is_away) {
        mask = ir_build_const(f, b, IR_U16, ends.negative ? 2 : 1)->result;
        mode = ir_build_binary(f, b, IR_AND, IR_U16, mode, mask)->result;
        mask = ir_build_const(f, b, IR_U16, 0)->result;
    } else {
        mask = ir_build_const(f, b, IR_U16, ends.negative ? 1 : 2)->result;
    }

    test = ir_build_cmp(f, b, IR_CMP_EQ, mode, mask)->result;
    away = ir_build_const(f, b, IR_F32, ends.away_from_zero)->result;
    toward = ir_build_const(f, b, IR_F32, ends.toward_zero)->result;
    return ir_build_select(f, b, IR_F32, AS_NONE, test, away, toward)->result;
}

static IrValId lower_convert(LowerCtx *lc, IrValId val, IrType dst_type, IrAddrSpace dst_as)
{
    IrType src_type;
    uint32_t src_bits;
    uint32_t dst_bits;

    if (lc->failed || val == IR_VAL_NONE) {
        return IR_VAL_NONE;
    }

    src_type = lc->ir->values[val].type;

    if (src_type == dst_type) {
        return val;
    }

    if (dst_type == IR_VOID) {
        return IR_VAL_NONE;
    }

    if (dst_type == IR_I1) {
        return ir_build_cast(lc->ir, lc->cur, IR_BOOL, IR_I1, AS_NONE, val)->result;
    }

    // Float <-> Float
    if (ir_type_is_float(src_type) && ir_type_is_float(dst_type)) {
        IrOp fop = (dst_type == IR_F64) ? IR_FEXT : IR_FTRUNC;

        return ir_build_cast(lc->ir, lc->cur, fop, dst_type, AS_NONE, val)->result;
    }

    // Float -> Int
    if (ir_type_is_float(src_type) && ir_type_is_int(dst_type)) {
        IrInst *def = lc->ir->values[val].def_inst;
        uint32_t bits;

        if (src_type == IR_F32 && ir_type_bytes(dst_type) <= 4 && def && def->op == IR_CONST &&
            binary32_truncate_integer((uint32_t)def->u.imm.u64, ir_type_bits(dst_type),
                                      !ir_type_is_signed(dst_type), &bits)) {
            return ir_build_const(lc->ir, lc->cur, dst_type, bits)->result;
        }

        return ir_build_cast(lc->ir, lc->cur, IR_FTOI, dst_type, AS_NONE, val)->result;
    }

    // Int -> Float
    if (ir_type_is_int(src_type) && ir_type_is_float(dst_type)) {
        IrInst *def = lc->ir->values[val].def_inst;

        if (dst_type == IR_F32 && def && def->op == IR_CONST) {
            unsigned width = ir_type_bits(src_type);
            int is_unsigned = !ir_type_is_signed(src_type);

            if (width <= 32u && !lc->parser->no_strength_reduction) {
                uint64_t mask = (UINT64_C(1) << width) - 1u;
                uint64_t raw = def->u.imm.u64 & mask;
                Binary32Endpoints ends;

                if (!is_unsigned && (raw & (UINT64_C(1) << (width - 1u)))) {
                    raw |= ~mask;
                }

                // Word and long conversions always round to nearest-even without raising flags
                ends = binary32_integer_endpoints(raw, is_unsigned);
                return ir_build_const(lc->ir, lc->cur, IR_F32,
                                      ends.nearest_is_away ? ends.away_from_zero : ends.toward_zero)->result;
            }

            if (width == 64u && !lc->ir->is_interrupt) {
                return lower_wide_float_literal(lc, def->u.imm.u64, is_unsigned);
            }
        }

        return ir_build_cast(lc->ir, lc->cur, IR_ITOF, dst_type, AS_NONE, val)->result;
    }

    // Pointer <-> Pointer
    if (src_type == IR_PTR16 && dst_type == IR_PTR24) {
        return ir_build_cast(lc->ir, lc->cur, IR_NEAR_TO_FAR, IR_PTR24,
                             dst_as != AS_NONE ? dst_as : AS_FAR, val)->result;
    }

    if (src_type == IR_PTR24 && dst_type == IR_PTR16) {
        return ir_build_cast(lc->ir, lc->cur, IR_FAR_TO_NEAR, IR_PTR16,
                             dst_as != AS_NONE ? dst_as : AS_NEAR, val)->result;
    }

    // Pointer -> Int
    if (ir_type_is_ptr(src_type) && ir_type_is_int(dst_type)) {
        IrType mid_t = (src_type == IR_PTR24) ? IR_U32 : IR_U16;
        IrValId as_int = ir_build_cast(lc->ir, lc->cur, IR_PTR_TO_INT, mid_t, AS_NONE, val)->result;

        return lower_convert(lc, as_int, dst_type, AS_NONE);
    }

    // Int -> Pointer
    if (ir_type_is_int(src_type) && ir_type_is_ptr(dst_type)) {
        if (dst_type == IR_PTR24) {
            IrType wide_t = ir_type_is_signed(src_type) ? IR_I32 : IR_U32;
            IrValId as32 = lower_convert(lc, val, wide_t, AS_NONE);

            return ir_build_cast(lc->ir, lc->cur, IR_INT_TO_PTR, IR_PTR24,
                                 dst_as != AS_NONE ? dst_as : AS_FAR, as32)->result;
        } else {
            IrValId as16 = lower_convert(lc, val, IR_U16, AS_NONE);

            return ir_build_cast(lc->ir, lc->cur, IR_INT_TO_PTR, IR_PTR16,
                                 dst_as != AS_NONE ? dst_as : AS_NEAR, as16)->result;
        }
    }

    // Integer <-> Integer
    src_bits = ir_type_bits(src_type);
    dst_bits = ir_type_bits(dst_type);

    if (dst_bits > src_bits) {
        IrOp cast_op = ir_type_is_signed(src_type) ? IR_SEXT : IR_ZEXT;

        return ir_build_cast(lc->ir, lc->cur, cast_op, dst_type, AS_NONE, val)->result;
    }

    if (dst_bits < src_bits) {
        return ir_build_cast(lc->ir, lc->cur, IR_TRUNC, dst_type, AS_NONE, val)->result;
    }

    // Same-width signedness change
    return ir_build_cast(lc->ir, lc->cur, IR_ZEXT, dst_type, AS_NONE, val)->result;
}

static IrValId lower_expr(LowerCtx *lc, Expr *e);
static IrValId lower_lvalue_addr(LowerCtx *lc, Expr *e, IrAddrSpace *out_as, uint32_t *out_flags);
static void lower_discarded_expr(LowerCtx *lc, Expr *e);
static void lower_stmt(LowerCtx *lc, Statement *s);

static IrValId lower_bool(LowerCtx *lc, Expr *e)
{
    IrValId v = lower_expr(lc, e);
    const IrValue *val;

    if (lc->failed || v == IR_VAL_NONE) {
        return IR_VAL_NONE;
    }

    val = &lc->ir->values[v];

    if (val->type == IR_I1) {
        return v;
    }

    // Unwrap integer promotion of an i1 comparison so IR_CMP can fuse with IR_COND_BR
    if (!val->is_param && val->def_inst &&
        (val->def_inst->op == IR_ZEXT || val->def_inst->op == IR_SEXT) &&
        val->def_inst->op_count == 1u &&
        lc->ir->values[val->def_inst->ops[0]].type == IR_I1) {
        return val->def_inst->ops[0];
    }

    return ir_build_cast(lc->ir, lc->cur, IR_BOOL, IR_I1, AS_NONE, v)->result;
}

static IrValId lower_symbol_addr(LowerCtx *lc, Symbol *s, IrAddrSpace *out_as)
{
    IrAddrSpace as;

    if (s->function) {
        IrInst *inst;

        if (lc->record_uses) {
            s->used = 1;
        }

        if (out_as) {
            *out_as = AS_ROM;
        }

        inst = ir_build_sym_addr(lc->ir, lc->cur, IR_PTR24, AS_ROM, s, NULL, s->asm_name, 0, -1);
        inst->u.sym.is_func_adapter = 1;
        inst->u.sym.is_wide_adapter = (uint8_t)is_wide_c_type(lc->parser, s->type);
        return inst->result;
    }

    if (s->storage) {
        s = s->storage;
    }

    as = symbol_addr_space(s);

    if (as == AS_STACK) {
        IrSlotId sid = find_local_slot(lc, s);

        if (sid == IR_SLOT_NONE) {
            lower_fail(lc, "missing local slot for '%s'", s->name);
            return IR_VAL_NONE;
        }

        lc->ir->slots[sid].addr_taken = 1;

        if (out_as) {
            *out_as = AS_STACK;
        }

        return ir_build_slot_addr(lc->ir, lc->cur, sid, 0)->result;
    }

    if (lc->record_uses) {
        s->used = 1;
    }

    if (out_as) {
        *out_as = as;
    }

    if (is_far_addr_space(as)) {
        return ir_build_sym_addr(lc->ir, lc->cur, IR_PTR24, as, s, NULL, s->asm_name, 0, -1)->result;
    }

    return ir_build_sym_addr(lc->ir, lc->cur, IR_PTR16, as, s, NULL, s->asm_name, 0, -1)->result;
}

static IrValId lower_lvalue_addr(LowerCtx *lc, Expr *e, IrAddrSpace *out_as, uint32_t *out_flags)
{
    uint32_t flags = IR_MEM_NONE;

    if (ast_object_volatile(e->type)) {
        flags |= IR_MEM_VOLATILE;
        lc->ir->has_volatile = 1;
    }

    if (out_flags) {
        *out_flags = flags;
    }

    if (e->kind == EX_OBJECT) {
        return lower_symbol_addr(lc, e->symbol, out_as);
    }

    if (e->kind == EX_DEREF) {
        IrValId ptr = lower_expr(lc, e->left);

        if (lc->failed || ptr == IR_VAL_NONE) {
            return IR_VAL_NONE;
        }

        if (out_as) {
            *out_as = lc->ir->values[ptr].addr_space;

            if (*out_as == AS_NONE) {
                *out_as = (lc->ir->values[ptr].type == IR_PTR24) ? AS_FAR : AS_NEAR;
            }
        }

        return ptr;
    }

    if (e->kind == EX_MEMBER) {
        IrAddrSpace base_as = AS_NEAR;
        IrValId base;
        IrType base_t;
        Type object_type;
        uint32_t member_flags = IR_MEM_NOWRAP;

        if (e->op == TOK_ARROW) {
            base = lower_expr(lc, e->left);

            if (lc->failed || base == IR_VAL_NONE) {
                return IR_VAL_NONE;
            }

            base_as = lc->ir->values[base].addr_space;

            if (base_as == AS_NONE) {
                base_as = (lc->ir->values[base].type == IR_PTR24) ? AS_FAR : AS_NEAR;
            }
        } else {
            base = lower_lvalue_addr(lc, e->left, &base_as, NULL);

            if (lc->failed || base == IR_VAL_NONE) {
                return IR_VAL_NONE;
            }
        }

        base_t = lc->ir->values[base].type;

        if (out_as) {
            *out_as = base_as;
        }

        if (e->value == 0) {
            return base;
        }

        object_type = e->op == TOK_ARROW ? ast_pointed_type(e->left->type) : e->left->type;

        if ((base_as == AS_NEAR || base_as == AS_LORAM) && ast_structure_object(object_type) &&
            !ast_volatile_type(object_type)) {
            member_flags |= IR_MEM_PREV_DATA;
        }

        return ir_build_ptr_add(lc->ir, lc->cur, base_t, base_as, base, IR_VAL_NONE,
                                (int32_t)e->value, 1, member_flags)->result;
    }

    if (e->kind == EX_CALL && ast_structure_object(e->type)) {
        IrValId res = lower_expr(lc, e);

        if (out_as && res != IR_VAL_NONE) {
            *out_as = lc->ir->values[res].addr_space;
        }

        return res;
    }

    if (e->kind == EX_ASSIGN && ast_structure_object(e->type)) {
        IrValId res = lower_expr(lc, e);

        if (out_as && res != IR_VAL_NONE) {
            *out_as = lc->ir->values[res].addr_space;
        }

        return res;
    }

    if (e->kind == EX_COMMA && ast_structure_object(e->type)) {
        lower_discarded_expr(lc, e->left);
        return lower_lvalue_addr(lc, e->right, out_as, out_flags);
    }

    if (e->kind == EX_STRING) {
        IrValId s = lower_expr(lc, e);

        if (out_as) {
            *out_as = AS_ROM;
        }

        return s;
    }

    lower_fail(lc, "unsupported lvalue kind %d", (int)e->kind);
    return IR_VAL_NONE;
}

static IrValId lower_bitfield_read(LowerCtx *lc, Expr *bf, IrValId *out_addr,
                                   IrAddrSpace *out_as, uint32_t *out_flags)
{
    IrAddrSpace as = AS_NEAR;
    uint32_t flags = IR_MEM_NONE;
    IrValId addr;
    IrType st;
    IrAddrSpace st_as;
    IrType res_t;
    IrAddrSpace res_as;
    IrInst *get_inst;

    if (!lower_type(lc, bf->left->type, &st, &st_as)) {
        return IR_VAL_NONE;
    }

    if (!lower_type(lc, bf->type, &res_t, &res_as)) {
        return IR_VAL_NONE;
    }

    addr = lower_lvalue_addr(lc, bf->left, &as, &flags);

    if (lc->failed) {
        return IR_VAL_NONE;
    }

    if (ast_object_volatile(bf->type) || ast_object_volatile(bf->left->type)) {
        flags |= IR_MEM_VOLATILE;
        lc->ir->has_volatile = 1;
    }

    if (out_addr) {
        *out_addr = addr;
    }

    if (out_as) {
        *out_as = as;
    }

    if (out_flags) {
        *out_flags = flags;
    }

    get_inst = ir_inst_create(lc->ir, IR_BITFIELD_GET, res_t, AS_NONE);
    get_inst->ops[0] = addr;
    get_inst->op_count = 1;
    get_inst->addr_space = as;
    get_inst->u.bitfield.bit_shift = (uint8_t)bf->value;
    get_inst->u.bitfield.bit_width = (uint8_t)bf->type.bit_field_width;
    get_inst->u.bitfield.is_signed = (uint8_t)(bf->op != 0);
    get_inst->u.bitfield.storage_type = st;
    get_inst->u.bitfield.mem_flags = flags;
    ir_block_append(lc->cur, get_inst);
    lc->ir->values[get_inst->result].def_block = lc->cur->id;
    return get_inst->result;
}

static IrValId lower_bitfield_write(LowerCtx *lc, Expr *bf, IrValId addr, IrAddrSpace as,
                                    uint32_t flags, IrValId raw_val)
{
    IrType st;
    IrAddrSpace st_as;
    IrType res_t;
    IrAddrSpace res_as;
    IrValId val;
    IrInst *set_inst;
    uint32_t bw = bf->type.bit_field_width;
    uint64_t mask = (bw >= 32u) ? 0xFFFFFFFFu : ((UINT64_C(1) << bw) - 1u);
    IrValId masked;

    if (!lower_type(lc, bf->left->type, &st, &st_as) ||
        !lower_type(lc, bf->type, &res_t, &res_as)) {
        return IR_VAL_NONE;
    }

    val = lower_convert(lc, raw_val, res_t, AS_NONE);
    set_inst = ir_inst_create(lc->ir, IR_BITFIELD_SET, IR_VOID, as);
    set_inst->ops[0] = addr;
    set_inst->ops[1] = val;
    set_inst->op_count = 2;
    set_inst->u.bitfield.bit_shift = (uint8_t)bf->value;
    set_inst->u.bitfield.bit_width = (uint8_t)bw;
    set_inst->u.bitfield.is_signed = (uint8_t)(bf->op != 0);
    set_inst->u.bitfield.storage_type = st;
    set_inst->u.bitfield.mem_flags = flags;
    ir_block_append(lc->cur, set_inst);

    // Return the truncated (and sign-extended if signed) bitfield value per C standard
    if (bw < ir_type_bits(res_t)) {
        IrType work_t = (ir_type_bytes(res_t) <= 2u) ? IR_U16 : IR_U32;
        IrValId wv = lower_convert(lc, val, work_t, AS_NONE);
        IrValId mc = ir_build_const(lc->ir, lc->cur, work_t, mask)->result;

        masked = ir_build_binary(lc->ir, lc->cur, IR_AND, work_t, wv, mc)->result;

        if (bf->op != 0) {
            uint64_t sb = UINT64_C(1) << (bw - 1u);
            IrValId sbc = ir_build_const(lc->ir, lc->cur, work_t, sb)->result;

            masked = ir_build_binary(lc->ir, lc->cur, IR_XOR, work_t, masked, sbc)->result;
            masked = ir_build_binary(lc->ir, lc->cur, IR_SUB, work_t, masked, sbc)->result;
        }

        return lower_convert(lc, masked, res_t, AS_NONE);
    }

    return val;
}

static IrValId lower_arith_op(LowerCtx *lc, int op, IrType op_type, IrValId a, IrValId b)
{
    IrOp ir_op = IR_NOP;

    if (ir_type_is_float(op_type)) {
        switch (op) {
        case '+':
            ir_op = IR_FADD;
            break;
        case '-':
            ir_op = IR_FSUB;
            break;
        case '*':
            ir_op = IR_FMUL;
            break;
        case '/':
            ir_op = IR_FDIV;
            break;
        default:
            lower_fail(lc, "unsupported float binary op %d", op);
            return IR_VAL_NONE;
        }

        return ir_build_binary(lc->ir, lc->cur, ir_op, op_type, a, b)->result;
    }

    switch (op) {
    case '+':
        ir_op = IR_ADD;
        break;
    case '-':
        ir_op = IR_SUB;
        break;
    case '*':
        ir_op = IR_MUL;
        break;
    case '/':
        ir_op = ir_type_is_signed(op_type) ? IR_SDIV : IR_UDIV;
        break;
    case '%':
        ir_op = ir_type_is_signed(op_type) ? IR_SMOD : IR_UMOD;
        break;
    case '&':
        ir_op = IR_AND;
        break;
    case '|':
        ir_op = IR_OR;
        break;
    case '^':
        ir_op = IR_XOR;
        break;
    case TOK_SHL:
        ir_op = IR_SHL;
        break;
    case TOK_SHR:
        ir_op = ir_type_is_signed(op_type) ? IR_ASHR : IR_LSHR;
        break;
    default:
        lower_fail(lc, "unsupported binary op %d", op);
        return IR_VAL_NONE;
    }

    return ir_build_binary(lc->ir, lc->cur, ir_op, op_type, a, b)->result;
}

static IrValId aggregate_byte_addr(LowerCtx *lc, IrValId base, IrValId index, int32_t offset)
{
    IrType type = lc->ir->values[base].type;
    IrAddrSpace as = lc->ir->values[base].addr_space;

    if (index == IR_VAL_NONE && offset == 0) {
        return base;
    }

    return ir_build_ptr_add(lc->ir, lc->cur, type, as, base, index, offset, 1, IR_MEM_NOWRAP)->result;
}

static void lower_volatile_byte(LowerCtx *lc, IrValId src, IrValId dst, IrValId index, int32_t offset)
{
    IrValId addr = aggregate_byte_addr(lc, src, index, offset);
    IrAddrSpace as = lc->ir->values[src].addr_space;
    IrValId byte = ir_build_load(lc->ir, lc->cur, IR_U8, AS_NONE, addr, as, IR_MEM_VOLATILE, 1)->result;

    if (dst != IR_VAL_NONE) {
        addr = aggregate_byte_addr(lc, dst, index, offset);
        ir_build_store(lc->ir, lc->cur, addr, byte, lc->ir->values[dst].addr_space, IR_MEM_VOLATILE, 1);
    }
}

static void lower_volatile_aggregate(LowerCtx *lc, IrValId src, IrValId dst, uint32_t size)
{
    IrType index_type = size > UINT16_MAX ? IR_U32 : IR_U16;
    IrBlock *body;
    IrBlock *done;
    IrValId zero, one, limit, index, next, more;

    lc->ir->has_volatile = 1;

    // Short fixed copies can use a direct address for each byte
    if (!size || (!lc->parser->no_copy_selection && size <= 12u)) {
        for (uint32_t offset = 0; offset < size; ++offset) {
            lower_volatile_byte(lc, src, dst, IR_VAL_NONE, (int32_t)offset);
        }

        return;
    }

    body = ir_func_add_block(lc->ir, "volatile_bytes");
    done = ir_func_add_block(lc->ir, "volatile_done");
    zero = ir_build_const(lc->ir, lc->cur, index_type, 0)->result;
    one = ir_build_const(lc->ir, lc->cur, index_type, 1)->result;
    limit = ir_build_const(lc->ir, lc->cur, index_type, size)->result;
    index = ir_block_add_param(lc->ir, body, index_type, AS_NONE);
    ir_build_br(lc->ir, lc->cur, body->id, &zero, 1);
    lc->cur = body;
    lower_volatile_byte(lc, src, dst, index, 0);
    next = ir_build_binary(lc->ir, lc->cur, IR_ADD, index_type, index, one)->result;
    more = ir_build_cmp(lc->ir, lc->cur, IR_CMP_ULT, next, limit)->result;
    ir_build_cond_br(lc->ir, lc->cur, more, body->id, &next, 1, done->id, NULL, 0);
    lc->cur = done;
}

static void lower_discarded_expr(LowerCtx *lc, Expr *e)
{
    if (e && !e->type.array && ast_structure_object(e->type) && ast_volatile_type(e->type) &&
        (e->kind == EX_OBJECT || e->kind == EX_MEMBER || e->kind == EX_DEREF)) {
        IrValId src = lower_lvalue_addr(lc, e, NULL, NULL);

        if (!lc->failed) {
            lower_volatile_aggregate(lc, src, IR_VAL_NONE, ast_type_width(lc->parser, e->type));
        }

        return;
    }

    if (e && e->kind == EX_COMMA) {
        lower_discarded_expr(lc, e->left);
        lower_discarded_expr(lc, e->right);
        return;
    }

    lower_expr(lc, e);
}

static int is_declared_array_deref(const Expr *lhs, const IrInst *def, uint32_t mflags)
{
    const Expr *address;

    if (mflags || !lhs || lhs->kind != EX_DEREF || !lhs->left) {
        return 0;
    }

    address = lhs->left;

    return address->kind == EX_BINARY && address->op == '+' &&
           address->left && address->left->kind == EX_OBJECT && address->left->type.array &&
           def && def->op == IR_PTR_ADD &&
           (def->addr_space == AS_NEAR || def->addr_space == AS_ROM);
}

static IrValId lower_assign(LowerCtx *lc, Expr *e)
{
    // Aggregate struct/union copy assignment
    if (!e->op && ast_structure_object(e->type) && !e->type.array) {
        IrAddrSpace dst_as = AS_NEAR;
        IrAddrSpace src_as = AS_NEAR;
        IrValId dst_addr = lower_lvalue_addr(lc, e->left, &dst_as, NULL);
        IrValId src_addr = lower_lvalue_addr(lc, e->right, &src_as, NULL);
        uint32_t sz = ast_type_width(lc->parser, e->type);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (ast_volatile_type(e->left->type) || ast_volatile_type(e->right->type)) {
            lower_volatile_aggregate(lc, src_addr, dst_addr, sz);
            return dst_addr;
        }

        ir_build_fixed_memcpy(lc->ir, lc->cur, dst_addr, src_addr, dst_as, src_as, sz);
        return dst_addr;
    }

    // Bitfield assignment / compound assignment
    if (e->left->kind == EX_BITFIELD) {
        IrValId addr = IR_VAL_NONE;
        IrAddrSpace as = AS_NEAR;
        uint32_t flags = IR_MEM_NONE;
        IrValId val;

        if (!e->op) {
            addr = lower_lvalue_addr(lc, e->left->left, &as, &flags);
            val = lower_expr(lc, e->right);

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            if (ast_object_volatile(e->left->type) || ast_object_volatile(e->left->left->type)) {
                flags |= IR_MEM_VOLATILE;
                lc->ir->has_volatile = 1;
            }

            return lower_bitfield_write(lc, e->left, addr, as, flags, val);
        } else {
            IrValId old_val = lower_bitfield_read(lc, e->left, &addr, &as, &flags);
            IrValId rhs_val = lower_expr(lc, e->right);
            IrType op_t;
            IrValId a;
            IrValId b;
            IrValId calc;

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            if (e->op == TOK_SHL || e->op == TOK_SHR) {
                op_t = ir_type_bytes(lc->ir->values[old_val].type) < 2u ? IR_I16
                                                                         : lc->ir->values[old_val].type;
            } else {
                op_t = common_arith_type(lc->ir->values[old_val].type,
                                         lc->ir->values[rhs_val].type);
            }

            a = lower_convert(lc, old_val, op_t, AS_NONE);
            b = lower_convert(lc, rhs_val, op_t, AS_NONE);
            calc = lower_arith_op(lc, e->op, op_t, a, b);
            return lower_bitfield_write(lc, e->left, addr, as, flags, calc);
        }
    }

    // Scalar assignment / compound assignment
    {
        IrType dst_type;
        IrAddrSpace dst_as;
        IrValId rhs_val = IR_VAL_NONE;
        IrValId result_val = IR_VAL_NONE;
        int is_local_slot = 0;
        IrSlotId sid = IR_SLOT_NONE;
        uint32_t mem_flags = IR_MEM_NONE;
        IrValId addr = IR_VAL_NONE;
        IrAddrSpace mem_as = AS_NEAR;

        if (!lower_type(lc, e->type, &dst_type, &dst_as)) {
            return IR_VAL_NONE;
        }

        if (ast_object_volatile(e->left->type)) {
            mem_flags |= IR_MEM_VOLATILE;
            lc->ir->has_volatile = 1;
        }

        if (e->left->kind == EX_OBJECT && e->left->symbol->owner && !e->left->symbol->storage) {
            sid = find_local_slot(lc, e->left->symbol);

            if (sid == IR_SLOT_NONE) {
                lower_fail(lc, "missing local slot for '%s'", e->left->symbol->name);
                return IR_VAL_NONE;
            }

            is_local_slot = 1;
        } else {
            addr = lower_lvalue_addr(lc, e->left, &mem_as, &mem_flags);

            if (lc->failed) {
                return IR_VAL_NONE;
            }
        }

        int declared_array = 0;

        if (is_local_slot) {
            // Already resolved to local slot
        } else {
            declared_array = is_declared_array_deref(e->left, lc->ir->values[addr].def_inst, mem_flags);
        }

        if (!e->op) {
            rhs_val = lower_expr(lc, e->right);

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            result_val = lower_convert(lc, rhs_val, dst_type, dst_as);
        } else {
            IrValId lhs_val;

            if (is_local_slot) {
                lhs_val = ir_build_slot_load(lc->ir, lc->cur, dst_type, dst_as,
                                             sid, 0, mem_flags)->result;
            } else {
                IrInst *load = ir_build_load(lc->ir, lc->cur, dst_type, dst_as, addr, mem_as, mem_flags,
                                             (uint8_t)ir_type_bytes(dst_type));

                if (declared_array) {
                    load->u.mem.declared_array_element = 1;
                }

                lhs_val = load->result;
            }

            rhs_val = lower_expr(lc, e->right);

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            if (ir_type_is_ptr(dst_type) && (e->op == '+' || e->op == '-')) {
                unsigned scale = ast_type_width(lc->parser, ast_pointed_type(e->left->type));
                IrType idx_t = (dst_type == IR_PTR24) ? IR_I32 : IR_I16;
                IrValId idx = lower_convert(lc, rhs_val, idx_t, AS_NONE);

                if (e->op == '-') {
                    idx = ir_build_unary(lc->ir, lc->cur, IR_NEG, idx_t, idx)->result;
                }

                result_val = ir_build_ptr_add(lc->ir, lc->cur, dst_type, dst_as,
                                              lhs_val, idx, 0, scale ? scale : 1u, 0)->result;
            } else {
                IrType op_type;
                IrValId a;
                IrValId b;

                if (e->op == TOK_SHL || e->op == TOK_SHR) {
                    op_type = ir_type_bytes(dst_type) < 2u ? IR_I16 : dst_type;
                } else {
                    op_type = common_arith_type(dst_type, lc->ir->values[rhs_val].type);
                }

                a = lower_convert(lc, lhs_val, op_type, AS_NONE);
                b = lower_convert(lc, rhs_val, op_type, AS_NONE);
                result_val = lower_arith_op(lc, e->op, op_type, a, b);
                result_val = lower_convert(lc, result_val, dst_type, dst_as);
            }
        }

        if (is_local_slot) {
            ir_build_slot_store(lc->ir, lc->cur, sid, 0, result_val, mem_flags);
        } else {
            IrInst *store = ir_build_store(lc->ir, lc->cur, addr, result_val, mem_as, mem_flags,
                                           (uint8_t)ir_type_bytes(dst_type));

            if (declared_array) {
                store->u.mem.declared_array_element = 1;
            }
        }

        return result_val;
    }
}

static IrValId lower_inc_dec(LowerCtx *lc, Expr *e, int is_post)
{
    int delta = (e->op == TOK_INC) ? 1 : -1;

    if (e->left->kind == EX_BITFIELD) {
        IrValId addr = IR_VAL_NONE;
        IrAddrSpace as = AS_NEAR;
        uint32_t flags = IR_MEM_NONE;
        IrValId old_val = lower_bitfield_read(lc, e->left, &addr, &as, &flags);
        IrType calc_t;
        IrValId a;
        IrValId one;
        IrValId step;
        IrValId new_val;

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        calc_t = ir_type_bytes(lc->ir->values[old_val].type) < 2u ? IR_I16
                                                                   : lc->ir->values[old_val].type;
        a = lower_convert(lc, old_val, calc_t, AS_NONE);
        one = ir_build_const(lc->ir, lc->cur, calc_t, 1)->result;
        step = ir_build_binary(lc->ir, lc->cur, delta > 0 ? IR_ADD : IR_SUB,
                               calc_t, a, one)->result;
        new_val = lower_bitfield_write(lc, e->left, addr, as, flags, step);
        return is_post ? old_val : new_val;
    }

    {
        IrType dst_type;
        IrAddrSpace dst_as;
        int is_local_slot = 0;
        IrSlotId sid = IR_SLOT_NONE;
        uint32_t mem_flags = IR_MEM_NONE;
        IrValId addr = IR_VAL_NONE;
        IrAddrSpace mem_as = AS_NEAR;
        IrValId old_val;
        IrValId new_val;

        if (!lower_type(lc, e->type, &dst_type, &dst_as)) {
            return IR_VAL_NONE;
        }

        if (ast_object_volatile(e->left->type)) {
            mem_flags |= IR_MEM_VOLATILE;
            lc->ir->has_volatile = 1;
        }

        if (e->left->kind == EX_OBJECT && e->left->symbol->owner && !e->left->symbol->storage) {
            sid = find_local_slot(lc, e->left->symbol);
            is_local_slot = 1;
            old_val = ir_build_slot_load(lc->ir, lc->cur, dst_type, dst_as,
                                         sid, 0, mem_flags)->result;
        } else {
            addr = lower_lvalue_addr(lc, e->left, &mem_as, &mem_flags);

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            old_val = ir_build_load(lc->ir, lc->cur, dst_type, dst_as, addr, mem_as, mem_flags,
                                    (uint8_t)ir_type_bytes(dst_type))->result;
        }

        if (ir_type_is_ptr(dst_type)) {
            int32_t scale = (int32_t)ast_type_width(lc->parser, ast_pointed_type(e->left->type));

            new_val = ir_build_ptr_add(lc->ir, lc->cur, dst_type, dst_as, old_val, IR_VAL_NONE,
                                       delta * (scale ? scale : 1), 1, 0)->result;
        } else if (ir_type_is_float(dst_type)) {
            uint64_t one_bits = (dst_type == IR_F64) ? UINT64_C(0x3FF0000000000000)
                                                     : UINT64_C(0x3F800000);
            IrValId one = ir_build_const(lc->ir, lc->cur, dst_type, one_bits)->result;

            new_val = ir_build_binary(lc->ir, lc->cur, delta > 0 ? IR_FADD : IR_FSUB,
                                      dst_type, old_val, one)->result;
        } else if (dst_type == IR_I1) {
            if (delta > 0) {
                new_val = ir_build_const(lc->ir, lc->cur, IR_I1, 1)->result;
            } else {
                IrValId wide = lower_convert(lc, old_val, IR_I16, AS_NONE);
                IrValId one = ir_build_const(lc->ir, lc->cur, IR_I16, 1)->result;
                IrValId dec = ir_build_binary(lc->ir, lc->cur, IR_SUB, IR_I16, wide, one)->result;

                new_val = lower_convert(lc, dec, IR_I1, AS_NONE);
            }
        } else {
            IrType calc_type = ir_type_bytes(dst_type) < 2u ? IR_I16 : dst_type;
            IrValId a = lower_convert(lc, old_val, calc_type, AS_NONE);
            IrValId one = ir_build_const(lc->ir, lc->cur, calc_type, 1)->result;
            IrValId step = ir_build_binary(lc->ir, lc->cur, delta > 0 ? IR_ADD : IR_SUB,
                                           calc_type, a, one)->result;

            new_val = lower_convert(lc, step, dst_type, dst_as);
        }

        if (is_local_slot) {
            ir_build_slot_store(lc->ir, lc->cur, sid, 0, new_val, mem_flags);
        } else {
            ir_build_store(lc->ir, lc->cur, addr, new_val, mem_as, mem_flags,
                           (uint8_t)ir_type_bytes(dst_type));
        }

        return is_post ? old_val : new_val;
    }
}

static IrValId lower_short_circuit(LowerCtx *lc, Expr *e)
{
    int is_and = (e->op == TOK_LAND);
    IrBlock *rhs_bb = ir_func_add_block(lc->ir, is_and ? "and_rhs" : "or_rhs");
    IrBlock *merge_bb = ir_func_add_block(lc->ir, is_and ? "and_end" : "or_end");
    IrValId result_param = ir_block_add_param(lc->ir, merge_bb, IR_I1, AS_NONE);
    IrValId lhs_bool = lower_bool(lc, e->left);
    IrValId short_val;
    IrValId rhs_bool;

    if (lc->failed) {
        return IR_VAL_NONE;
    }

    short_val = ir_build_const(lc->ir, lc->cur, IR_I1, is_and ? 0u : 1u)->result;

    if (is_and) {
        ir_build_cond_br(lc->ir, lc->cur, lhs_bool, rhs_bb->id, NULL, 0,
                         merge_bb->id, &short_val, 1);
    } else {
        ir_build_cond_br(lc->ir, lc->cur, lhs_bool, merge_bb->id, &short_val, 1,
                         rhs_bb->id, NULL, 0);
    }

    lc->cur = rhs_bb;
    rhs_bool = lower_bool(lc, e->right);

    if (lc->failed) {
        return IR_VAL_NONE;
    }

    ir_build_br(lc->ir, lc->cur, merge_bb->id, &rhs_bool, 1);
    lc->cur = merge_bb;
    return lower_convert(lc, result_param, IR_I16, AS_NONE);
}

// Compare both possible rounded values before deciding whether the mode matters
static IrValId lower_binary32_compare(LowerCtx *lc, int op, IrValId lhs, IrValId rhs)
{
    IrInst *left = lc->ir->values[lhs].def_inst;
    IrInst *right = lc->ir->values[rhs].def_inst;
    IrInst *first = left;
    IrInst *second = left;
    IrInst *bound = right;
    IrValId condition = IR_VAL_NONE;
    int swapped = right && right->op == IR_SELECT;
    uint32_t yes, no;
    float x, y, limit;

    if (swapped) {
        first = right;
        second = right;
        bound = left;
    }

    if (first && first->op == IR_SELECT) {
        condition = first->ops[0];
        second = lc->ir->values[first->ops[2]].def_inst;
        first = lc->ir->values[first->ops[1]].def_inst;
    }

    if (!first || !second || !bound || first->op != IR_CONST || second->op != IR_CONST ||
        bound->op != IR_CONST) {
        return IR_VAL_NONE;
    }

    x = binary32_from_bits((uint32_t)first->u.imm.u64);
    y = binary32_from_bits((uint32_t)second->u.imm.u64);
    limit = binary32_from_bits((uint32_t)bound->u.imm.u64);

    // Keep NaN comparisons on the target helper path
    if (x != x || y != y || limit != limit) {
        return IR_VAL_NONE;
    }

    if (!binary32_compare(op, swapped ? limit : x, swapped ? x : limit, &yes) ||
        !binary32_compare(op, swapped ? limit : y, swapped ? y : limit, &no)) {
        return IR_VAL_NONE;
    }

    if (yes == no) {
        return ir_build_const(lc->ir, lc->cur, IR_I1, yes)->result;
    }

    if (yes) {
        return condition;
    }

    return ir_build_binary(lc->ir, lc->cur, IR_XOR, IR_I1, condition,
                           ir_build_const(lc->ir, lc->cur, IR_I1, 1)->result)->result;
}

static IrValId lower_binary(LowerCtx *lc, Expr *e)
{
    IrType res_type;
    IrAddrSpace res_as;
    IrValId lhs;
    IrValId rhs;

    if (e->op == TOK_LAND || e->op == TOK_LOR) {
        return lower_short_circuit(lc, e);
    }

    if (!lower_type(lc, e->type, &res_type, &res_as)) {
        return IR_VAL_NONE;
    }

    lhs = lower_expr(lc, e->left);
    rhs = lower_expr(lc, e->right);

    if (lc->failed) {
        return IR_VAL_NONE;
    }

    // Pointer + int, int + pointer, pointer - int
    if (ir_type_is_ptr(res_type) && (e->op == '+' || e->op == '-')) {
        int lhs_is_ptr = ir_type_is_ptr(lc->ir->values[lhs].type);
        IrValId base = lhs_is_ptr ? lhs : rhs;
        IrValId idx = lhs_is_ptr ? rhs : lhs;
        Type ptr_c_type = lhs_is_ptr ? e->left->type : e->right->type;
        Type elem_type = ptr_c_type.array ? ast_array_element(ptr_c_type) : ast_pointed_type(ptr_c_type);
        unsigned scale = ast_type_width(lc->parser, elem_type);
        IrType idx_t = (res_type == IR_PTR24) ? IR_I32 : IR_I16;
        IrValId idx_val;

        base = lower_convert(lc, base, res_type, res_as);
        idx_val = lower_convert(lc, idx, idx_t, AS_NONE);

        if (e->op == '-') {
            idx_val = ir_build_unary(lc->ir, lc->cur, IR_NEG, idx_t, idx_val)->result;
        }

        return ir_build_ptr_add(lc->ir, lc->cur, res_type, lc->ir->values[base].addr_space,
                                base, idx_val, 0, scale ? scale : 1u, 0)->result;
    }

    // Pointer - pointer (parser already emitted outer division by element size)
    if (e->op == '-' && ir_type_is_ptr(lc->ir->values[lhs].type) &&
        ir_type_is_ptr(lc->ir->values[rhs].type)) {
        IrType ptr_t = (lc->ir->values[lhs].type == IR_PTR24 ||
                        lc->ir->values[rhs].type == IR_PTR24) ? IR_PTR24 : IR_PTR16;
        IrValId lp = lower_convert(lc, lhs, ptr_t, ptr_t == IR_PTR24 ? AS_FAR : AS_NEAR);
        IrValId rp = lower_convert(lc, rhs, ptr_t, ptr_t == IR_PTR24 ? AS_FAR : AS_NEAR);
        IrValId a, b;

        if (ptr_t == IR_PTR16) {
            return ir_build_binary(lc->ir, lc->cur, IR_PTR_DIFF, res_type, lp, rp)->result;
        }

        a = lower_convert(lc, lp, res_type, AS_NONE);
        b = lower_convert(lc, rp, res_type, AS_NONE);

        return ir_build_binary(lc->ir, lc->cur, IR_SUB, res_type, a, b)->result;
    }

    // Comparisons
    if (e->op == TOK_EQ || e->op == TOK_NE || e->op == '<' || e->op == '>' ||
        e->op == TOK_LE || e->op == TOK_GE) {
        IrType lt = lc->ir->values[lhs].type;
        IrType rt = lc->ir->values[rhs].type;
        IrType cmp_t;
        IrValId a;
        IrValId b;
        int is_signed = 0;
        IrCmpPred pred;
        IrValId bit;

        if (ir_type_is_ptr(lt) || ir_type_is_ptr(rt)) {
            if (lt == IR_PTR24 || rt == IR_PTR24) {
                IrValId lp = ir_type_is_ptr(lt) ? lower_convert(lc, lhs, IR_PTR24, AS_FAR)
                                                : lower_convert(lc, lhs, IR_PTR24, AS_FAR);
                IrValId rp = ir_type_is_ptr(rt) ? lower_convert(lc, rhs, IR_PTR24, AS_FAR)
                                                : lower_convert(lc, rhs, IR_PTR24, AS_FAR);

                cmp_t = IR_U32;
                a = lower_convert(lc, lp, IR_U32, AS_NONE);
                b = lower_convert(lc, rp, IR_U32, AS_NONE);
            } else {
                cmp_t = IR_U16;
                a = lower_convert(lc, lhs, IR_U16, AS_NONE);
                b = lower_convert(lc, rhs, IR_U16, AS_NONE);
            }

            is_signed = 0;
        } else {
            cmp_t = common_arith_type(lt, rt);
            a = lower_convert(lc, lhs, cmp_t, AS_NONE);
            b = lower_convert(lc, rhs, cmp_t, AS_NONE);
            is_signed = ir_type_is_signed(cmp_t) || ir_type_is_float(cmp_t);
        }

        if (cmp_t == IR_F32) {
            bit = lower_binary32_compare(lc, e->op, a, b);

            if (bit != IR_VAL_NONE) {
                return lower_convert(lc, bit, res_type, AS_NONE);
            }
        }

        switch (e->op) {
        case TOK_EQ:
            pred = IR_CMP_EQ;
            break;
        case TOK_NE:
            pred = IR_CMP_NE;
            break;
        case '<':
            pred = is_signed ? IR_CMP_SLT : IR_CMP_ULT;
            break;
        case TOK_LE:
            pred = is_signed ? IR_CMP_SLE : IR_CMP_ULE;
            break;
        case '>':
            pred = is_signed ? IR_CMP_SGT : IR_CMP_UGT;
            break;
        case TOK_GE:
            pred = is_signed ? IR_CMP_SGE : IR_CMP_UGE;
            break;
        default:
            pred = IR_CMP_EQ;
            break;
        }

        bit = ir_build_cmp(lc->ir, lc->cur, pred, a, b)->result;
        return lower_convert(lc, bit, res_type, AS_NONE);
    }

    // Arithmetic, bitwise, shifts, and floating point
    {
        IrType op_type = res_type;
        IrValId a;
        IrValId b;
        IrValId out;

        if (ir_type_is_int(op_type) && ir_type_bytes(op_type) < 2u) {
            op_type = IR_I16;
        }

        a = lower_convert(lc, lhs, op_type, AS_NONE);
        // The long shift helpers consume only the count's low word
        if (ir_type_bytes(op_type) == 4u && ir_type_bytes(lc->ir->values[rhs].type) == 2u &&
            (e->op == TOK_SHL || e->op == TOK_SHR)) {
            b = rhs;
        } else {
            b = lower_convert(lc, rhs, op_type, AS_NONE);
        }

        out = lower_arith_op(lc, e->op, op_type, a, b);
        return lower_convert(lc, out, res_type, res_as);
    }
}

static IrValId lower_call(LowerCtx *lc, Expr *e)
{
    IrType ret_type;
    IrAddrSpace ret_as;
    Symbol *callee = e->symbol;
    IrInst *call_inst;
    uint32_t i;
    int is_agg_ret = ast_structure_object(e->type) && !e->type.array;
    int is_indirect = (e->left != NULL);
    int is_variadic = 0;
    int fixed_params = 0;

    // Inline basic assembly ($basic_asm("..."))
    if (e->string) {
        IrInst *asm_inst = ir_inst_create(lc->ir, IR_INLINE_ASM, IR_VOID, AS_NONE);

        asm_inst->u.inline_asm.asm_text = ir_pool_strdup(&lc->ir->pool, (const char *)e->string->bytes);
        ir_block_append(lc->cur, asm_inst);
        return IR_VAL_NONE;
    }

    if (is_indirect) {
        FunctionType *sig = e->left->type.signature;

        if (sig) {
            is_variadic = sig->variadic != 0;
            fixed_params = sig->count > 0 ? sig->count : 0;
        }
    } else if (callee) {
        if (lc->record_uses && !e->inline_in_zir) {
            callee->used = 1;
        }
        is_variadic = callee->variadic != 0;
        fixed_params = callee->param_count > 0 ? callee->param_count : 0;
    }

    if (is_agg_ret) {
        ret_type = IR_VOID;
        ret_as = AS_NONE;
    } else if (!lower_type(lc, e->type, &ret_type, &ret_as)) {
        return IR_VAL_NONE;
    }

    // Lower short literal sprintf(dst, "text") without '%' directly to stores
    if (!is_indirect && callee && !lc->parser->no_copy_selection &&
        !strcmp(callee->asm_name, "sprintf") && !callee->defined && !callee->internal &&
        !callee->old_style && callee->variadic && callee->param_count == 2 &&
        e->arg_count == 2 && ret_type == IR_I16 && !is_agg_ret) {
        Expr *fmt_expr = e->args[1];
        Type dst_t = callee->params[0];
        IrType dst_ir_t;
        IrAddrSpace dst_ir_as;

        while (fmt_expr && (fmt_expr->kind == EX_CAST || fmt_expr->kind == EX_ADDRESS)) {
            fmt_expr = fmt_expr->left;
        }

        if (fmt_expr && fmt_expr->kind == EX_STRING && fmt_expr->string &&
            dst_t.base == TY_CHAR && dst_t.pointers == 1 && !dst_t.array &&
            !ast_volatile_type(dst_t) && lower_type(lc, dst_t, &dst_ir_t, &dst_ir_as) &&
            dst_ir_t == IR_PTR16 && dst_ir_as == AS_NEAR) {
            String *fmt = fmt_expr->string;
            uint32_t n = 0;

            while (n < fmt->size && n < 16u && fmt->bytes[n] && fmt->bytes[n] != '%') {
                ++n;
            }

            if (n < fmt->size && n < 16u && fmt->bytes[n] == 0) {
                IrValId dst_val = lower_expr(lc, e->args[0]);

                if (lc->failed) {
                    return IR_VAL_NONE;
                }

                dst_val = lower_convert(lc, dst_val, IR_PTR16, AS_NEAR);

                {
                    uint32_t k;

                    for (k = 0; k < n; k += 2u) {
                        uint16_t word = (uint16_t)(fmt->bytes[k] |
                                                   ((unsigned)fmt->bytes[k + 1u] << 8));
                        IrValId addr = k ? ir_build_ptr_add(lc->ir, lc->cur, IR_PTR16, AS_NEAR,
                                                            dst_val, IR_VAL_NONE, (int32_t)k, 1u,
                                                            0u)->result
                                         : dst_val;
                        IrValId val = ir_build_const(lc->ir, lc->cur, IR_U16, word)->result;

                        ir_build_store(lc->ir, lc->cur, addr, val, AS_NEAR, 2u, 0u);
                    }

                    if (k == n) {
                        IrValId addr = n ? ir_build_ptr_add(lc->ir, lc->cur, IR_PTR16, AS_NEAR,
                                                            dst_val, IR_VAL_NONE, (int32_t)n, 1u,
                                                            0u)->result
                                         : dst_val;
                        IrValId zero = ir_build_const(lc->ir, lc->cur, IR_U8, 0u)->result;

                        ir_build_store(lc->ir, lc->cur, addr, zero, AS_NEAR, 1u, 0u);
                    }

                    return ir_build_const(lc->ir, lc->cur, ret_type, n)->result;
                }
            }
        }
    }

    call_inst = ir_inst_create(lc->ir, IR_CALL, ret_type, ret_as);
    call_inst->u.call.callee = is_indirect ? NULL : callee;
    call_inst->u.call.source_call = e;
    call_inst->u.call.callee_name = (!is_indirect && callee)
                                        ? ir_pool_strdup(&lc->ir->pool, callee->asm_name)
                                        : NULL;
    call_inst->u.call.callee_val = IR_VAL_NONE;
    call_inst->u.call.fixed_param_count = (uint16_t)fixed_params;
    call_inst->u.call.is_variadic = (uint8_t)is_variadic;

    if (e->arg_count > 0) {
        call_inst->u.call.arg_types = ir_pool_alloc(&lc->ir->pool,
                                                    e->arg_count * sizeof(IrType), 4);
        call_inst->u.call.arg_sizes = ir_pool_alloc(&lc->ir->pool,
                                                    e->arg_count * sizeof(uint32_t), 4);
    }

    // Track printf/sprintf/snprintf float64/int64 formatter hooks
    if (is_variadic && (is_indirect || !strcmp(callee->name, "printf") ||
                        !strcmp(callee->name, "sprintf") || !strcmp(callee->name, "snprintf"))) {
        for (i = 0; i < e->arg_count; ++i) {
            Type at = e->args[i]->type;

            if (!at.pointers && !at.array && at.base == TY_DOUBLE) {
                call_inst->u.call.req_float_fmt = 1;
            }

            if (!at.pointers && !at.array && at.base == TY_LONGLONG) {
                call_inst->u.call.req_int64_fmt = 1;
            }
        }
    }

    // Evaluate call arguments right-to-left to match zicc's stack-push evaluation order
    if (e->arg_count > 0) {
        IrValId *arg_vals = calloc(e->arg_count, sizeof *arg_vals);

        if (!arg_vals) {
            fputs("zicc: out of memory in lower_call\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (i = e->arg_count; i-- > 0;) {
            Expr *ae = e->args[i];
            IrValId arg_val;

            if (ast_structure_object(ae->type) && !ae->type.array) {
                uint32_t size = ast_type_width(lc->parser, ae->type);

                arg_val = lower_lvalue_addr(lc, ae, NULL, NULL);

                if (lc->failed) {
                    free(arg_vals);
                    return IR_VAL_NONE;
                }

                // Snapshot volatile bytes before evaluating the next argument
                if (ast_volatile_type(ae->type)) {
                    uint32_t aligned = (size + 1u) & ~1u;
                    IrSlotId slot = ir_func_add_slot(lc->ir, "$volatile_arg", aligned, 2, IR_VOID, AS_NONE);
                    IrValId snapshot = ir_build_slot_addr(lc->ir, lc->cur, slot, 0)->result;

                    lc->ir->slots[slot].addr_taken = 1;
                    lc->ir->slots[slot].is_aggregate = 1;
                    lower_volatile_aggregate(lc, arg_val, snapshot, size);
                    arg_val = snapshot;
                }

                arg_vals[i] = arg_val;
                call_inst->u.call.arg_types[i] = lc->ir->values[arg_val].type;
                call_inst->u.call.arg_sizes[i] = size;
            } else {
                arg_val = lower_expr(lc, ae);

                if (lc->failed) {
                    free(arg_vals);
                    return IR_VAL_NONE;
                }

                arg_vals[i] = arg_val;
                call_inst->u.call.arg_types[i] = lc->ir->values[arg_val].type;
                call_inst->u.call.arg_sizes[i] = 0;
            }
        }

        for (i = 0; i < e->arg_count; ++i) {
            ir_vallist_push(lc->ir, &call_inst->u.call.args, arg_vals[i]);
        }

        free(arg_vals);
    }

    if (is_agg_ret && e->third) {
        IrAddrSpace sas = AS_NEAR;
        IrValId sret = lower_lvalue_addr(lc, e->third, &sas, NULL);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        call_inst->u.call.has_sret = 1;
        call_inst->u.call.sret_ptr = lower_convert(lc, sret, IR_PTR16, AS_STACK);
    }

    if (is_indirect) {
        IrValId fn_ptr = lower_expr(lc, e->left);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        call_inst->u.call.callee_val = lower_convert(lc, fn_ptr, IR_PTR24, AS_ROM);
    }

    ir_block_append(lc->cur, call_inst);

    if (call_inst->result != IR_VAL_NONE) {
        lc->ir->values[call_inst->result].def_block = lc->cur->id;
    }

    return is_agg_ret ? call_inst->u.call.sret_ptr : call_inst->result;
}

static IrValId lower_expr(LowerCtx *lc, Expr *e)
{
    IrType t;
    IrAddrSpace as;

    if (lc->failed || !e) {
        return IR_VAL_NONE;
    }

    switch (e->kind) {
    case EX_INT: {
        uint64_t val = ((uint64_t)e->value_high << 32) | e->value;

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        if (t == IR_PTR16) {
            IrValId c = ir_build_const(lc->ir, lc->cur, IR_U16, val & 0xFFFFu)->result;

            return ir_build_cast(lc->ir, lc->cur, IR_INT_TO_PTR, IR_PTR16, as, c)->result;
        }

        if (t == IR_PTR24) {
            IrValId c = ir_build_const(lc->ir, lc->cur, IR_U32, val & 0xFFFFFFu)->result;

            return ir_build_cast(lc->ir, lc->cur, IR_INT_TO_PTR, IR_PTR24, as, c)->result;
        }

        return ir_build_const(lc->ir, lc->cur, t, val)->result;
    }
    case EX_STRING: {
        char label[128];

        if (lc->record_uses) {
            e->string->used = 1;
        }
        snprintf(label, sizeof label, "__str_%s_%u", lc->parser->unit, e->string->id);
        return ir_build_sym_addr(lc->ir, lc->cur, IR_PTR24, AS_ROM, NULL, e->string,
                                 label, 0, -1)->result;
    }
    case EX_OBJECT: {
        Symbol *s = e->symbol;

        if (e->type.array || ast_function_type(e->type) || ast_structure_object(e->type)) {
            return lower_symbol_addr(lc, s, NULL);
        }

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        if (s->owner && !s->storage) {
            IrSlotId sid = find_local_slot(lc, s);
            uint32_t mflags = ast_object_volatile(e->type) ? IR_MEM_VOLATILE : IR_MEM_NONE;

            if (mflags & IR_MEM_VOLATILE) {
                lc->ir->has_volatile = 1;
            }

            if (sid == IR_SLOT_NONE) {
                lower_fail(lc, "missing local slot for '%s'", s->name);
                return IR_VAL_NONE;
            }

            return ir_build_slot_load(lc->ir, lc->cur, t, as, sid, 0, mflags)->result;
        }

        {
            IrAddrSpace sym_as = AS_NEAR;
            uint32_t mflags = ast_object_volatile(e->type) ? IR_MEM_VOLATILE : IR_MEM_NONE;
            IrValId addr = lower_symbol_addr(lc, s, &sym_as);

            if (mflags & IR_MEM_VOLATILE) {
                lc->ir->has_volatile = 1;
            }

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            return ir_build_load(lc->ir, lc->cur, t, as, addr, sym_as, mflags,
                                 (uint8_t)ir_type_bytes(t))->result;
        }
    }
    case EX_ADDRESS: {
        IrAddrSpace addr_as = AS_NEAR;
        IrValId addr = lower_lvalue_addr(lc, e->left, &addr_as, NULL);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        return lower_convert(lc, addr, t, addr_as);
    }
    case EX_DEREF: {
        IrValId ptr = lower_expr(lc, e->left);
        uint32_t mflags = ast_object_volatile(e->type) ? IR_MEM_VOLATILE : IR_MEM_NONE;
        IrInst *update = lc->cur->last;
        IrInst *load;
        const Expr *address = e->left;

        if (mflags & IR_MEM_VOLATILE) {
            lc->ir->has_volatile = 1;
        }

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (e->type.array || ast_function_type(e->type) || ast_structure_object(e->type)) {
            return ptr;
        }

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        load = ir_build_load(lc->ir, lc->cur, t, as, ptr, lc->ir->values[ptr].addr_space,
                             mflags, (uint8_t)ir_type_bytes(t));

        // Keep the array bounds proof on the read, even if another use shares its address
        if (!mflags && address->kind == EX_BINARY && address->op == '+' &&
            address->left->kind == EX_OBJECT && address->left->type.array &&
            update && update->op == IR_PTR_ADD && update->result == ptr &&
            (update->addr_space == AS_NEAR || update->addr_space == AS_ROM)) {
            load->u.mem.declared_array_element = 1;
        }

        // Read *p++ while p still holds the old address
        if (e->left->kind == EX_POST && lc->ir->values[ptr].type == IR_PTR16 &&
            !mflags && !ast_object_volatile(e->left->type) &&
            update && (update->op == IR_STORE || update->op == IR_SLOT_STORE) &&
            update->prev && update->prev->op == IR_PTR_ADD && update->prev->ops[0] == ptr) {
            ir_block_remove(lc->cur, load);
            ir_block_insert_before(lc->cur, update->prev, load);
        }

        return load->result;
    }
    case EX_MEMBER: {
        IrAddrSpace mem_as = AS_NEAR;
        uint32_t mflags = IR_MEM_NONE;
        IrValId addr = lower_lvalue_addr(lc, e, &mem_as, &mflags);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (e->type.array || ast_structure_object(e->type)) {
            return addr;
        }

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        return ir_build_load(lc->ir, lc->cur, t, as, addr, mem_as, mflags,
                             (uint8_t)ir_type_bytes(t))->result;
    }
    case EX_BITFIELD:
        return lower_bitfield_read(lc, e, NULL, NULL, NULL);
    case EX_CAST: {
        IrValId inner;

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        if (t == IR_VOID) {
            lower_discarded_expr(lc, e->left);
            return IR_VAL_NONE;
        }

        inner = lower_expr(lc, e->left);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        return lower_convert(lc, inner, t, as);
    }
    case EX_UNARY: {
        IrValId inner;

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        if (e->op == '!') {
            IrValId b = lower_bool(lc, e->left);
            IrValId one;
            IrValId inv;

            if (lc->failed) {
                return IR_VAL_NONE;
            }

            one = ir_build_const(lc->ir, lc->cur, IR_I1, 1)->result;
            inv = ir_build_binary(lc->ir, lc->cur, IR_XOR, IR_I1, b, one)->result;
            return lower_convert(lc, inv, t, as);
        }

        inner = lower_expr(lc, e->left);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        inner = lower_convert(lc, inner, t, as);

        if (e->op == '+') {
            return inner;
        }

        if (e->op == TOK_SRAM) {
            unsigned win = lc->parser->sram_window_size ? lc->parser->sram_window_size : 8192u;
            unsigned shift = 0;
            IrValId mask_v;
            IrValId low_v;
            IrValId bank_sh;
            IrValId bank_v;
            IrValId sh16;
            IrValId hi_v;

            while ((1u << shift) < win) {
                ++shift;
            }

            mask_v = ir_build_const(lc->ir, lc->cur, t, (uint64_t)(win - 1u))->result;
            low_v = ir_build_binary(lc->ir, lc->cur, IR_AND, t, inner, mask_v)->result;
            bank_sh = ir_build_const(lc->ir, lc->cur, t, (uint64_t)shift)->result;
            bank_v = ir_build_binary(lc->ir, lc->cur, IR_LSHR, t, inner, bank_sh)->result;
            sh16 = ir_build_const(lc->ir, lc->cur, t, 16u)->result;
            hi_v = ir_build_binary(lc->ir, lc->cur, IR_SHL, t, bank_v, sh16)->result;
            return ir_build_binary(lc->ir, lc->cur, IR_OR, t, hi_v, low_v)->result;
        }

        if (e->op == '-') {
            IrOp uop = ir_type_is_float(t) ? IR_FNEG : IR_NEG;
            IrInst *def = lc->ir->values[inner].def_inst;

            if (uop == IR_FNEG && def && def->op == IR_CONST) {
                uint64_t sign_bit = UINT64_C(1) << (ir_type_bits(t) - 1u);

                return ir_build_const(lc->ir, lc->cur, t, def->u.imm.u64 ^ sign_bit)->result;
            }

            return ir_build_unary(lc->ir, lc->cur, uop, t, inner)->result;
        }

        if (e->op == '~') {
            return ir_build_unary(lc->ir, lc->cur, IR_NOT, t, inner)->result;
        }

        lower_fail(lc, "unsupported unary op %d", e->op);
        return IR_VAL_NONE;
    }
    case EX_BINARY:
        return lower_binary(lc, e);
    case EX_ASSIGN:
        return lower_assign(lc, e);
    case EX_PRE:
        return lower_inc_dec(lc, e, 0);
    case EX_POST:
        return lower_inc_dec(lc, e, 1);
    case EX_COMMA:
        lower_discarded_expr(lc, e->left);
        return lower_expr(lc, e->right);
    case EX_CHOOSE: {
        IrBlock *true_bb;
        IrBlock *false_bb;
        IrBlock *merge_bb;
        IrValId cond;
        IrValId tv;
        IrValId fv;
        IrValId res = IR_VAL_NONE;

        if (!lower_type(lc, e->type, &t, &as)) {
            return IR_VAL_NONE;
        }

        true_bb = ir_func_add_block(lc->ir, "cond_t");
        false_bb = ir_func_add_block(lc->ir, "cond_f");
        merge_bb = ir_func_add_block(lc->ir, "cond_m");

        if (t != IR_VOID) {
            res = ir_block_add_param(lc->ir, merge_bb, t, as);
        }

        cond = lower_bool(lc, e->left);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        ir_build_cond_br(lc->ir, lc->cur, cond, true_bb->id, NULL, 0, false_bb->id, NULL, 0);

        lc->cur = true_bb;
        tv = lower_expr(lc, e->right);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (t != IR_VOID) {
            tv = lower_convert(lc, tv, t, as);
            ir_build_br(lc->ir, lc->cur, merge_bb->id, &tv, 1);
        } else {
            ir_build_br(lc->ir, lc->cur, merge_bb->id, NULL, 0);
        }

        lc->cur = false_bb;
        fv = lower_expr(lc, e->third);

        if (lc->failed) {
            return IR_VAL_NONE;
        }

        if (t != IR_VOID) {
            fv = lower_convert(lc, fv, t, as);
            ir_build_br(lc->ir, lc->cur, merge_bb->id, &fv, 1);
        } else {
            ir_build_br(lc->ir, lc->cur, merge_bb->id, NULL, 0);
        }

        lc->cur = merge_bb;
        return res;
    }
    case EX_CALL:
        return lower_call(lc, e);
    case EX_VA_START: {
        Symbol *fsym = lc->ast_func->symbol;
        uint32_t fixed_bytes = ast_structure_object(fsym->type) ? 2u : 0u;
        int i;
        IrInst *va;

        for (i = 0; i < fsym->param_count; ++i) {
            if (!ast_register_parameter(lc->parser, (unsigned)i, fsym->params[i])) {
                Type pt = fsym->params[i];
                uint32_t aw = ast_structure_object(pt) ? ast_type_width(lc->parser, pt)
                                                       : ast_reg_width(lc->parser, pt);

                fixed_bytes += (aw + 1u) & ~1u;
            }
        }

        va = ir_inst_create(lc->ir, IR_VA_START, IR_PTR16, AS_STACK);
        va->u.va.fixed_arg_bytes = fixed_bytes;
        ir_block_append(lc->cur, va);
        lc->ir->values[va->result].def_block = lc->cur->id;
        return va->result;
    }
    case EX_RESULT_ADDR: {
        IrInst *ra = ir_inst_create(lc->ir, IR_RESULT_ADDR, IR_PTR16, AS_NEAR);

        ir_block_append(lc->cur, ra);
        lc->ir->values[ra->result].def_block = lc->cur->id;
        return ra->result;
    }
    default:
        lower_fail(lc, "expression kind %d not yet lowered", (int)e->kind);
        return IR_VAL_NONE;
    }
}

static void lower_stmt_list(LowerCtx *lc, Statement *s)
{
    for (; s && !lc->failed; s = s->next) {
        // Labels and switch cases remain reachable even after a jump/return
        if (block_terminated(lc->cur) && s->kind != ST_LABEL && s->kind != ST_CASE &&
            s->kind != ST_BLOCK && s->kind != ST_IF && s->kind != ST_WHILE &&
            s->kind != ST_FOR && s->kind != ST_DO && s->kind != ST_SWITCH) {
            continue;
        }

        if (block_terminated(lc->cur) && (s->kind == ST_BLOCK || s->kind == ST_IF ||
                                          s->kind == ST_WHILE || s->kind == ST_FOR ||
                                          s->kind == ST_DO || s->kind == ST_SWITCH)) {
            // Create a dead block so any nested labels/cases inside compound statements are lowered
            lc->cur = ir_func_add_block(lc->ir, "dead");
        }

        lower_stmt(lc, s);
    }
}

static void lower_stmt(LowerCtx *lc, Statement *s)
{
    if (lc->failed || !s) {
        return;
    }

    switch (s->kind) {
    case ST_EMPTY:
        break;
    case ST_BLOCK:
        lower_stmt_list(lc, s->body);
        break;
    case ST_EXPR:
        lower_discarded_expr(lc, s->expression);
        break;
    case ST_RETURN: {
        IrValId ret_val = IR_VAL_NONE;

        if (s->expression) {
            ret_val = lower_expr(lc, s->expression);

            if (lc->failed) {
                return;
            }

            if (lc->ir->ret_type != IR_VOID) {
                ret_val = lower_convert(lc, ret_val, lc->ir->ret_type, lc->ir->ret_addr_space);
            } else {
                ret_val = IR_VAL_NONE;
            }
        } else if (lc->ir->ret_type != IR_VOID) {
            ret_val = ir_build_const(lc->ir, lc->cur, lc->ir->ret_type, 0)->result;
        }

        ir_build_ret(lc->ir, lc->cur, ret_val);
        break;
    }
    case ST_IF: {
        IrValId cond = lower_bool(lc, s->expression);
        IrBlock *then_bb = ir_func_add_block(lc->ir, "if_then");
        IrBlock *else_bb = s->alternate ? ir_func_add_block(lc->ir, "if_else") : NULL;
        IrBlock *merge_bb = ir_func_add_block(lc->ir, "if_end");

        if (lc->failed) {
            return;
        }

        ir_build_cond_br(lc->ir, lc->cur, cond, then_bb->id, NULL, 0,
                         else_bb ? else_bb->id : merge_bb->id, NULL, 0);

        lc->cur = then_bb;
        lower_stmt_list(lc, s->body);

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, merge_bb->id, NULL, 0);
        }

        if (else_bb) {
            lc->cur = else_bb;
            lower_stmt_list(lc, s->alternate);

            if (!lc->failed && !block_terminated(lc->cur)) {
                ir_build_br(lc->ir, lc->cur, merge_bb->id, NULL, 0);
            }
        }

        lc->cur = merge_bb;
        break;
    }
    case ST_WHILE: {
        IrBlock *head_bb = ir_func_add_block(lc->ir, "while_head");
        IrBlock *body_bb = ir_func_add_block(lc->ir, "while_body");
        IrBlock *exit_bb = ir_func_add_block(lc->ir, "while_exit");
        IrValId cond;

        ir_build_br(lc->ir, lc->cur, head_bb->id, NULL, 0);
        lc->cur = head_bb;
        cond = lower_bool(lc, s->expression);

        if (lc->failed) {
            return;
        }

        ir_build_cond_br(lc->ir, lc->cur, cond, body_bb->id, NULL, 0, exit_bb->id, NULL, 0);

        lower_push_break(lc, exit_bb);
        lower_push_continue(lc, head_bb);

        lc->cur = body_bb;
        lower_stmt_list(lc, s->body);

        --lc->break_depth;
        --lc->continue_depth;

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, head_bb->id, NULL, 0);
        }

        lc->cur = exit_bb;
        break;
    }
    case ST_FOR: {
        IrBlock *head_bb = ir_func_add_block(lc->ir, "for_head");
        IrBlock *body_bb = ir_func_add_block(lc->ir, "for_body");
        IrBlock *step_bb = ir_func_add_block(lc->ir, "for_step");
        IrBlock *exit_bb = ir_func_add_block(lc->ir, "for_exit");

        if (s->initial) {
            lower_stmt_list(lc, s->initial);

            if (lc->failed) {
                return;
            }
        }

        if (!block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, head_bb->id, NULL, 0);
        }

        lc->cur = head_bb;

        if (s->expression) {
            IrValId cond = lower_bool(lc, s->expression);

            if (lc->failed) {
                return;
            }

            ir_build_cond_br(lc->ir, lc->cur, cond, body_bb->id, NULL, 0, exit_bb->id, NULL, 0);
        } else {
            ir_build_br(lc->ir, lc->cur, body_bb->id, NULL, 0);
        }

        lower_push_break(lc, exit_bb);
        lower_push_continue(lc, step_bb);

        lc->cur = body_bb;
        lower_stmt_list(lc, s->body);

        --lc->break_depth;
        --lc->continue_depth;

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, step_bb->id, NULL, 0);
        }

        lc->cur = step_bb;

        if (s->step) {
            lower_discarded_expr(lc, s->step);
        }

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, head_bb->id, NULL, 0);
        }

        lc->cur = exit_bb;
        break;
    }
    case ST_DO: {
        IrBlock *body_bb = ir_func_add_block(lc->ir, "do_body");
        IrBlock *cond_bb = ir_func_add_block(lc->ir, "do_cond");
        IrBlock *exit_bb = ir_func_add_block(lc->ir, "do_exit");
        IrValId cond;

        ir_build_br(lc->ir, lc->cur, body_bb->id, NULL, 0);

        lower_push_break(lc, exit_bb);
        lower_push_continue(lc, cond_bb);

        lc->cur = body_bb;
        lower_stmt_list(lc, s->body);

        --lc->break_depth;
        --lc->continue_depth;

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, cond_bb->id, NULL, 0);
        }

        lc->cur = cond_bb;
        cond = lower_bool(lc, s->expression);

        if (lc->failed) {
            return;
        }

        ir_build_cond_br(lc->ir, lc->cur, cond, body_bb->id, NULL, 0, exit_bb->id, NULL, 0);
        lc->cur = exit_bb;
        break;
    }
    case ST_SWITCH: {
        IrValId val = lower_expr(lc, s->expression);
        IrBlock *exit_bb = ir_func_add_block(lc->ir, "sw_exit");
        IrBlock *def_bb = exit_bb;
        IrInst *sw_inst;
        Statement *item;
        uint32_t saved_case_count = lc->case_map_count;

        if (lc->failed) {
            return;
        }

        // Pre-allocate one IrBlock per case/default label attached to this switch
        for (item = s->cases; item; item = item->case_next) {
            IrBlock *cbb;

            lc->case_map = lower_grow(lc->case_map, &lc->case_map_capacity, lc->case_map_count + 1u,
                                      sizeof *lc->case_map);
            cbb = ir_func_add_block(lc->ir, item->is_default ? "sw_def" : "sw_case");
            lc->case_map[lc->case_map_count].stmt = item;
            lc->case_map[lc->case_map_count].block = cbb;
            ++lc->case_map_count;

            if (item->is_default) {
                def_bb = cbb;
            }
        }

        sw_inst = ir_build_switch(lc->ir, lc->cur, val, def_bb->id);

        for (item = s->cases; item; item = item->case_next) {
            if (!item->is_default) {
                IrBlock *cbb = find_case_block(lc, item);
                uint64_t raw = ((uint64_t)item->case_value_high << 32) | item->case_value;
                int64_t key;
                IrType vt = lc->ir->values[val].type;

                if (vt == IR_I16) {
                    key = (int64_t)(int16_t)(raw & 0xFFFFu);
                } else if (vt == IR_I32) {
                    key = (int64_t)(int32_t)(raw & 0xFFFFFFFFu);
                } else {
                    key = (int64_t)raw;
                }

                ir_switch_add_case(lc->ir, sw_inst, key, cbb->id);
            }
        }

        lower_push_break(lc, exit_bb);
        lc->cur = ir_func_add_block(lc->ir, "sw_body");
        lower_stmt_list(lc, s->body);
        --lc->break_depth;

        if (!lc->failed && !block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, exit_bb->id, NULL, 0);
        }

        lc->case_map_count = saved_case_count;
        lc->cur = exit_bb;
        break;
    }
    case ST_CASE: {
        IrBlock *cbb = find_case_block(lc, s);

        if (!cbb) {
            lower_fail(lc, "unregistered switch case label");
            return;
        }

        if (!block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, cbb->id, NULL, 0);
        }

        lc->cur = cbb;
        lower_stmt_list(lc, s->body);
        break;
    }
    case ST_GOTO: {
        if (s->jump_label >= lc->goto_count) {
            lower_fail(lc, "invalid goto label %u", s->jump_label);
            return;
        }

        ir_build_br(lc->ir, lc->cur, lc->goto_blocks[s->jump_label]->id, NULL, 0);
        break;
    }
    case ST_LABEL: {
        IrBlock *lbb;

        if (s->jump_label >= lc->goto_count) {
            lower_fail(lc, "invalid label %u", s->jump_label);
            return;
        }

        lbb = lc->goto_blocks[s->jump_label];

        if (!block_terminated(lc->cur)) {
            ir_build_br(lc->ir, lc->cur, lbb->id, NULL, 0);
        }

        lc->cur = lbb;
        lower_stmt_list(lc, s->body);
        break;
    }
    case ST_BREAK:
        if (lc->break_depth == 0) {
            lower_fail(lc, "break outside loop/switch");
            return;
        }

        ir_build_br(lc->ir, lc->cur, lc->break_stack[lc->break_depth - 1u]->id, NULL, 0);
        break;
    case ST_CONTINUE:
        if (lc->continue_depth == 0) {
            lower_fail(lc, "continue outside loop");
            return;
        }

        ir_build_br(lc->ir, lc->cur, lc->continue_stack[lc->continue_depth - 1u]->id, NULL, 0);
        break;
    default:
        lower_fail(lc, "statement kind %d not yet lowered", (int)s->kind);
        break;
    }
}

static IrFunc *lower_function(Parser *p, Function *f, char *reason, size_t reason_cap,
                              int record_uses)
{
    LowerCtx lc;
    IrType ret_type;
    IrAddrSpace ret_as;
    Symbol *fsym = f->symbol;
    IrBlock *entry;
    unsigned i;
    int is_agg_ret = ast_structure_object(fsym->type) && !fsym->type.array;

    memset(&lc, 0, sizeof lc);
    lc.parser = p;
    lc.record_uses = record_uses;
    lc.ast_func = f;
    lc.reason = reason;
    lc.reason_cap = reason_cap;

    if (is_agg_ret) {
        ret_type = IR_VOID;
        ret_as = AS_NONE;
    } else if (!lower_type(&lc, fsym->type, &ret_type, &ret_as)) {
        return NULL;
    }

    lc.ir = ir_func_create(fsym->asm_name, ret_type, ret_as);
    lc.ir->func_id = f->id;
    lc.ir->symbol = fsym;
    lc.ir->ast_func = f;
    lc.ir->parser = p;
    lc.ir->is_variadic = (uint8_t)fsym->variadic;
    lc.ir->is_interrupt = (uint8_t)(fsym->interrupt != 0);
    lc.ir->interrupt_kind = (uint8_t)fsym->interrupt;
    lc.ir->is_internal = (uint8_t)fsym->internal;
    lc.ir->is_long_return = (uint8_t)p->long_return;
    lc.ir->has_sret = (uint8_t)is_agg_ret;
    lc.ir->ret_size = is_agg_ret ? ast_type_width(p, fsym->type) : 0u;
    lc.ir->uses_varargs = (uint8_t)f->uses_varargs;
    lc.ir->uses_wide = (uint8_t)f->uses_wide;

    entry = ir_func_add_block(lc.ir, "entry");
    lc.cur = entry;

    // Pre-allocate goto target blocks (parser jump_label IDs are 1-based)
    if (f->jump_label_count > 0) {
        lc.goto_count = f->jump_label_count + 1u;
        lc.goto_blocks = calloc(lc.goto_count, sizeof *lc.goto_blocks);

        for (i = 0; i < lc.goto_count; ++i) {
            char lname[32];

            snprintf(lname, sizeof lname, "__lbl_%u", i);
            lc.goto_blocks[i] = ir_func_add_block(lc.ir, lname);
        }
    }

    // Register local stack slots for all locals and parameters owned by this function
    for (i = 0; i < p->symbol_count; ++i) {
        Symbol *s = &p->symbols[i];
        IrType stype = IR_VOID;
        IrAddrSpace sas = AS_NONE;
        uint32_t sz;
        uint32_t align;
        IrSlotId sid;
        int param_idx = -1;
        int pi;
        int is_agg;

        if (s->owner != f->id || s->storage || s->enumerator) {
            continue;
        }

        sz = ast_type_width(p, s->type);
        align = ast_type_alignment(s->type);
        is_agg = s->type.array || ast_structure_object(s->type);

        if (is_agg && align < 2u) {
            align = 2u;
        }

        if (!is_agg) {
            if (!lower_type(&lc, s->type, &stype, &sas)) {
                lower_free(&lc);
                ir_func_destroy(lc.ir);
                return NULL;
            }
        }

        sid = ir_func_add_slot(lc.ir, s->name, sz ? sz : 2u, align, stype, sas);
        lc.ir->slots[sid].symbol = s;
        lc.ir->slots[sid].addr_taken = (uint8_t)(s->address_taken || is_agg);
        lc.ir->slots[sid].is_volatile = (uint8_t)ast_object_volatile(s->type);
        lc.ir->slots[sid].is_copy_temp = (uint8_t)s->copy_temporary;
        lc.ir->slots[sid].is_aggregate = (uint8_t)is_agg;

        if (s->scope == 0) {
            for (pi = 0; pi < fsym->param_count; ++pi) {
                if (!strcmp(s->name, fsym->param_names[pi])) {
                    param_idx = pi;
                    break;
                }
            }
        }

        if (param_idx >= 0) {
            lc.ir->slots[sid].is_param = 1;
            lc.ir->slots[sid].param_index = param_idx;
        }

        lc.slot_syms = lower_grow(lc.slot_syms, &lc.slot_sym_capacity, lc.slot_map_count + 1u,
                                  sizeof *lc.slot_syms);
        lc.slot_ids = lower_grow(lc.slot_ids, &lc.slot_id_capacity, lc.slot_map_count + 1u,
                                 sizeof *lc.slot_ids);
        lc.slot_syms[lc.slot_map_count] = s;
        lc.slot_ids[lc.slot_map_count] = sid;
        ++lc.slot_map_count;
    }

    // Initialize scalar parameter slots that need a separate home
    for (i = 0; i < (unsigned)(fsym->param_count > 0 ? fsym->param_count : 0); ++i) {
        uint32_t j;
        IrSlotId sid = IR_SLOT_NONE;

        for (j = 0; j < lc.ir->slot_count; ++j) {
            if (lc.ir->slots[j].is_param && lc.ir->slots[j].param_index == (int32_t)i) {
                sid = j;
                break;
            }
        }

        if (sid == IR_SLOT_NONE) {
            lower_fail(&lc, "parameter %u slot not found", i);
            lower_free(&lc);
            ir_func_destroy(lc.ir);
            return NULL;
        }

        if (!lc.ir->slots[sid].is_aggregate) {
            IrSlot *slot = &lc.ir->slots[sid];
            IrType param_t = slot->scalar_type;
            IrAddrSpace param_as = slot->scalar_addr_space;
            IrInst *pinst;
            IrValId converted;

            // K&R functions receive promoted ABI parameter types (fsym->params[i])
            if (!lower_type(&lc, fsym->params[i], &param_t, &param_as)) {
                lower_free(&lc);
                ir_func_destroy(lc.ir);
                return NULL;
            }

            // The caller already pushed a private copy in the required representation
            if (slot->addr_taken && !slot->is_volatile &&
                !ast_register_parameter(p, i, fsym->params[i]) &&
                param_t == slot->scalar_type && param_as == slot->scalar_addr_space &&
                slot->size == ir_type_bytes(param_t)) {
                slot->uses_incoming_stack = 1;
                continue;
            }

            pinst = ir_build_param(lc.ir, entry, param_t, param_as, i);
            converted = lower_convert(&lc, pinst->result, slot->scalar_type,
                                      slot->scalar_addr_space);

            if (lc.failed) {
                lower_free(&lc);
                ir_func_destroy(lc.ir);
                return NULL;
            }

            ir_build_slot_store(lc.ir, entry, sid, 0, converted, IR_MEM_NONE);
        }
    }

    lower_stmt_list(&lc, f->body);
    lower_free(&lc);

    if (lc.failed) {
        ir_func_destroy(lc.ir);
        return NULL;
    }

    if (!block_terminated(lc.cur)) {
        if (lc.ir->ret_type == IR_VOID) {
            ir_build_ret(lc.ir, lc.cur, IR_VAL_NONE);
        } else {
            IrValId zero = ir_build_const(lc.ir, lc.cur, lc.ir->ret_type, 0)->result;

            ir_build_ret(lc.ir, lc.cur, zero);
        }
    }

    for (i = 0; i < lc.ir->block_count; ++i) {
        if (!block_terminated(lc.ir->blocks[i])) {
            ir_build_unreachable(lc.ir, lc.ir->blocks[i]);
        }
    }

    return lc.ir;
}

IrFunc *ir_lower_function(Parser *p, Function *f, char *reason, size_t reason_cap)
{
    return lower_function(p, f, reason, reason_cap, 1);
}

IrFunc *ir_preview_function(Parser *p, Function *f)
{
    return lower_function(p, f, NULL, 0, 0);
}
