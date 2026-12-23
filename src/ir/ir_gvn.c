// Dominator-tree GVN/CSE, load CSE, address/near_to_far folding, algebraic simplify, divmod pairing

#include "ir_backend.h"
#include "../headers/word_scale.h"
#include <stdlib.h>
#include <string.h>

static int is_const_val(const IrFunc *f, IrValId v, uint64_t *out)
{
    const IrValue *val;

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 0;
    }

    val = &f->values[v];

    if (!val->is_param && val->def_inst && val->def_inst->op == IR_CONST) {
        *out = val->def_inst->u.imm.u64;
        return 1;
    }

    return 0;
}

static uint64_t type_mask_u64(IrType t)
{
    uint32_t bits = ir_type_bits(t);

    if (bits >= 64u) {
        return ~0ULL;
    }

    if (bits == 0) {
        return 0ULL;
    }

    return (1ULL << bits) - 1ULL;
}

static int exact_log2_u64(uint64_t v, uint32_t *out_shift)
{
    uint32_t s = 0;

    if (v == 0ULL || (v & (v - 1ULL)) != 0ULL) {
        return 0;
    }

    while ((1ULL << s) < v) {
        ++s;
    }

    *out_shift = s;
    return 1;
}

static int is_commutative_inst(const IrInst *inst)
{
    if (inst->op == IR_ADD || inst->op == IR_MUL || inst->op == IR_AND ||
        inst->op == IR_OR || inst->op == IR_XOR) {
        return 1;
    }

    if (inst->op == IR_CMP &&
        (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)) {
        return 1;
    }

    return 0;
}

static IrInst *insert_const_before(IrFunc *f, IrBlock *b, IrInst *pos, IrType t, uint64_t val)
{
    IrInst *c = ir_inst_create(f, IR_CONST, t, AS_NONE);

    c->u.imm.u64 = val & type_mask_u64(t);
    ir_block_insert_before(b, pos, c);
    f->values[c->result].def_block = b->id;
    return c;
}

static int is_near_space(IrAddrSpace as)
{
    return as == AS_NEAR || as == AS_STACK || as == AS_LORAM || as == AS_DP;
}

// The pointer is a named object's address plus steps, so C only lets it point into that object
static int points_into_named_object(const IrFunc *f, IrValId pointer)
{
    for (uint32_t depth = 0; depth < 16u; ++depth) {
        const IrValue *value = &f->values[pointer];
        const IrInst *def = value->def_inst;

        if (value->is_param || !def) {
            return 0;
        }

        if (def->op == IR_SYM_ADDR) {
            return def->u.sym.sym && !def->u.sym.is_func_adapter;
        }

        if (def->op != IR_PTR_ADD) {
            return 0;
        }

        pointer = def->ops[0];
    }

    return 0;
}

// Every use reads or writes through the pointer, so it is never compared or kept as an end mark
static int only_addresses_memory(const IrFunc *f, IrValId pointer)
{
    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *block = f->blocks[i];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            int addressed = (inst->op == IR_LOAD || inst->op == IR_STORE) && inst->ops[0] == pointer;

            // Any other operand, branch argument or call argument escapes the address
            for (uint32_t k = addressed ? 1u : 0u; k < inst->op_count; ++k) {
                if (inst->ops[k] == pointer) {
                    return 0;
                }
            }

            if (ir_inst_uses_value(inst, pointer) && !addressed) {
                return 0;
            }
        }
    }

    return 1;
}

// Whether value is index itself or index widened with zero bits
static int is_index_or_widened(const IrFunc *f, IrValId value, IrValId index)
{
    const IrValue *v = &f->values[value];

    if (value == index) {
        return 1;
    }

    return !v->is_param && v->def_inst && v->def_inst->op == IR_ZEXT &&
           v->def_inst->op_count == 1u && v->def_inst->ops[0] == index;
}

// Whether both values are the address of the same symbol and field
static int same_symbol_address(const IrFunc *f, IrValId a, IrValId b)
{
    const IrInst *da = f->values[a].is_param ? NULL : f->values[a].def_inst;
    const IrInst *db = f->values[b].is_param ? NULL : f->values[b].def_inst;

    if (a == b) {
        return 1;
    }

    return da && db && da->op == IR_SYM_ADDR && db->op == IR_SYM_ADDR && da->u.sym.sym &&
           da->u.sym.sym == db->u.sym.sym && da->u.sym.offset == db->u.sym.offset &&
           da->type == db->type && da->addr_space == db->addr_space &&
           !da->u.sym.is_func_adapter && !db->u.sym.is_func_adapter;
}

// Bytes from a symbol address to the end of its object, or 0 when unknown
static uint32_t symbol_object_bytes(const IrFunc *f, const Parser *p, IrValId base)
{
    const IrInst *sym = f->values[base].is_param ? NULL : f->values[base].def_inst;
    const Symbol *s;
    uint32_t size;

    if (!p || !sym || sym->op != IR_SYM_ADDR || !sym->u.sym.sym || sym->u.sym.str ||
        sym->u.sym.is_func_adapter || sym->u.sym.offset < 0) {
        return 0u;
    }

    s = sym->u.sym.sym->storage ? sym->u.sym.sym->storage : sym->u.sym.sym;

    if (ast_function_type(s->type)) {
        return 0u;
    }

    size = ast_type_width(p, s->type);

    // A ROM object declared without its size still spans at most 64 KiB
    if (size == 0u && sym->addr_space == AS_ROM && !p->large_rom_objects) {
        size = 0x10000u;
    }

    if (size > 0x10000u || size <= (uint32_t)sym->u.sym.offset) {
        return 0u;
    }

    return size - (uint32_t)sym->u.sym.offset;
}

typedef struct {
    IrValId base; // Symbol address
    IrValId index; // Subscript the accesses share
    uint32_t scale;
    uint32_t object_bytes; // Bytes the object spans from base
    uint64_t max_offset; // Largest index * scale a found access leaves inside the object
} SubscriptBound;

// Whether inst reads or writes base[index] with no displacement. C keeps that access inside the
// object, so it bounds index * scale
static int bounds_subscript(const IrFunc *f, const IrInst *inst, SubscriptBound *bound)
{
    const IrValue *address;
    const IrInst *step;
    uint32_t bytes;

    if ((inst->op != IR_LOAD && inst->op != IR_STORE) || inst->op_count < 1u ||
        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    address = &f->values[inst->ops[0]];
    step = address->is_param ? NULL : address->def_inst;
    bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes : 1u;

    if (!step || step->op != IR_PTR_ADD || step->op_count != 2u || step->u.ptr_add.imm_offset != 0 ||
        step->u.ptr_add.scale != bound->scale || (step->u.ptr_add.flags & IR_MEM_INDEX_WRAP) ||
        !same_symbol_address(f, step->ops[0], bound->base) ||
        !is_index_or_widened(f, step->ops[1], bound->index) || bytes > bound->object_bytes) {
        return 0;
    }

    bound->max_offset = bound->object_bytes - bytes;
    return 1;
}

// Looks for a plain base[index] access that runs whenever at runs: earlier in its block, in a
// dominating block, or later on every path before anything could stop control or bring a new index
static int find_subscript_bound(IrFunc *f, const IrInst *at, SubscriptBound *bound)
{
    const IrBlock *block = f->blocks[at->block_id];
    const IrValue *index = &f->values[bound->index];
    IrBlockId index_block = index->is_param ? index->def_block :
                            (index->def_inst ? index->def_inst->block_id : IR_BLOCK_NONE);
    const IrBlock *walk = block;
    const IrInst *inst = at->next;
    int stopped = index_block == IR_BLOCK_NONE;

    for (const IrInst *before = block->first; before && before != at; before = before->next) {
        if (bounds_subscript(f, before, bound)) {
            return 1;
        }
    }

    for (unsigned steps = 0u; steps < 8u && !stopped; ++steps) {
        IrBlockId next;

        for (; inst; inst = inst->next) {
            if (ir_inst_may_stop_control(inst)) {
                stopped = 1;
                break;
            }

            if (bounds_subscript(f, inst, bound)) {
                return 1;
            }
        }

        if (stopped) {
            break;
        }

        next = ir_next_certain_block(f, walk);

        if (next == IR_BLOCK_NONE || next >= f->block_count || next == index_block || !f->blocks[next]) {
            break;
        }

        walk = f->blocks[next];
        inst = walk->first;
    }

    if (!f->dom_valid) {
        ir_func_compute_doms(f);
    }

    IrBlockId dom_id = block->idom;

    for (unsigned steps = 0u; steps < 8u && dom_id != IR_BLOCK_NONE && dom_id < f->block_count &&
         dom_id != block->id; ++steps) {
        const IrBlock *dom = f->blocks[dom_id];

        if (!dom) {
            break;
        }

        for (const IrInst *earlier = dom->first; earlier; earlier = earlier->next) {
            if (bounds_subscript(f, earlier, bound)) {
                return 1;
            }
        }

        if (dom->idom == dom_id) {
            break;
        }

        dom_id = dom->idom;
    }

    return 0;
}

static IrValId near_address_base(const IrFunc *f, IrValId id, uint16_t *offset)
{
    const IrInst *d = f->values[id].def_inst;

    if (d && d->op == IR_PTR_ADD && d->op_count == 1u) {
        *offset = (uint16_t)d->u.ptr_add.imm_offset;
        return d->ops[0];
    }

    *offset = 0u;
    return id;
}

static const IrInst *scaled_near_address(const IrFunc *f, IrValId value, uint16_t *offset)
{
    const IrInst *inst = f->values[value].def_inst;

    if (inst && inst->op == IR_PTR_TO_INT && ir_type_bytes(inst->type) == 2u) {
        value = inst->ops[0];
    }

    if (f->values[value].type != IR_PTR16) {
        return NULL;
    }

    value = near_address_base(f, value, offset);
    inst = f->values[value].def_inst;

    if (!inst || inst->op != IR_PTR_ADD || inst->op_count != 2u ||
        ir_type_bytes(f->values[inst->ops[1]].type) != 2u) {
        return NULL;
    }

    *offset += (uint16_t)inst->u.ptr_add.imm_offset;
    return inst;
}

static int fold_scaled_near_equality(IrFunc *f, IrBlock *block, IrInst *cmp)
{
    uint16_t lo, ro, scale, divisor, mask;
    const IrInst *left, *right;
    IrValId base_left, base_right;

    if (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) {
        return 0;
    }

    left = scaled_near_address(f, cmp->ops[0], &lo);
    right = scaled_near_address(f, cmp->ops[1], &ro);

    if (!left || !right || left->addr_space != right->addr_space ||
        left->u.ptr_add.scale != right->u.ptr_add.scale ||
        !(uint16_t)left->u.ptr_add.scale) {
        return 0;
    }

    base_left = left->ops[0];
    base_right = right->ops[0];

    if (base_left != base_right) {
        const IrInst *a = f->values[base_left].def_inst;
        const IrInst *b = f->values[base_right].def_inst;

        if (!a || !b || a->op != IR_SLOT_ADDR || b->op != IR_SLOT_ADDR ||
            a->u.slot.slot_id != b->u.slot.slot_id) {
            return 0;
        }

        lo += (uint16_t)a->u.slot.offset;
        ro += (uint16_t)b->u.slot.offset;
    }

    // The common power of two is the only part of the scale that can lose bits
    scale = (uint16_t)left->u.ptr_add.scale;
    divisor = (uint16_t)(scale & (0u - scale));

    if ((lo ^ ro) & (divisor - 1u)) {
        int unequal = cmp->u.cmp.pred == IR_CMP_NE;

        cmp->op = IR_CONST;
        cmp->op_count = 0u;
        cmp->u.imm.u64 = (uint64_t)unequal;
        return 1;
    }

    if (lo != ro) {
        return 0;
    }

    mask = (uint16_t)(65536u / divisor - 1u);
    cmp->ops[0] = left->ops[1];
    cmp->ops[1] = right->ops[1];

    for (unsigned i = 0; i < 2u; ++i) {
        IrValId index = cmp->ops[i];
        IrType type = f->values[index].type;

        if (mask != UINT16_MAX && (!f->values[index].known.valid || f->values[index].known.umax > mask)) {
            IrInst *bits = insert_const_before(f, block, cmp, type, mask);
            IrInst *keep = ir_inst_create(f, IR_AND, type, AS_NONE);

            keep->ops[0] = index;
            keep->ops[1] = bits->result;
            keep->op_count = 2u;
            ir_block_insert_before(block, cmp, keep);
            f->values[keep->result].def_block = block->id;
            cmp->ops[i] = keep->result;
        }
    }

    return 1;
}

static int fold_near_address_equality(const IrFunc *f, IrInst *cmp)
{
    IrValId lhs = cmp->ops[0];
    IrValId rhs = cmp->ops[1];
    uint16_t left_offset;
    uint16_t right_offset;
    int equal;

    if ((cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        f->values[lhs].type != IR_PTR16 || f->values[rhs].type != IR_PTR16 ||
        f->values[lhs].addr_space != f->values[rhs].addr_space) {
        return 0;
    }

    lhs = near_address_base(f, lhs, &left_offset);
    rhs = near_address_base(f, rhs, &right_offset);

    if (lhs != rhs) {
        const IrInst *a = f->values[lhs].def_inst;
        const IrInst *b = f->values[rhs].def_inst;

        if (!a || !b || a->op != IR_SYM_ADDR || b->op != IR_SYM_ADDR ||
            a->u.sym.str || b->u.sym.str || a->u.sym.is_func_adapter ||
            b->u.sym.is_func_adapter || !a->u.sym.name || !b->u.sym.name ||
            strcmp(a->u.sym.name, b->u.sym.name) != 0) {
            return 0;
        }

        left_offset += (uint16_t)a->u.sym.offset;
        right_offset += (uint16_t)b->u.sym.offset;
    }

    // The shared base cancels even when a near pointer crosses the end of the bank
    equal = left_offset == right_offset;
    cmp->u.imm.u64 = (uint64_t)(cmp->u.cmp.pred == IR_CMP_EQ ? equal : !equal);
    cmp->op = IR_CONST;
    cmp->op_count = 0u;
    return 1;
}

// Keep arithmetic in byte mode when only the low eight bits reach the consumer
static int byte_arithmetic(IrOp op)
{
    return op == IR_ADD || op == IR_SUB || op == IR_AND || op == IR_OR || op == IR_XOR;
}

static const IrInst *promoted_near_byte_load(const IrFunc *f, IrValId value)
{
    const IrInst *extension = f->values[value].def_inst;
    const IrInst *load;

    if (!extension || (extension->op != IR_SEXT && extension->op != IR_ZEXT)) {
        return NULL;
    }

    load = f->values[extension->ops[0]].def_inst;

    if (load && load->op == IR_LOAD &&
        load->type == (extension->op == IR_SEXT ? IR_I8 : IR_U8) &&
        f->values[load->ops[0]].addr_space == AS_NEAR) {
        return load;
    }

    return NULL;
}

static int extract_u8_operand(IrFunc *f, IrBlock *b, IrInst *pos, IrValId v, unsigned depth, IrValId *out)
{
    const IrValue *value = &f->values[v];
    const IrInst *def = value->def_inst;
    uint64_t bits;

    // Changing the signedness of a word leaves its low byte unchanged
    while (def && !value->is_param && value->use_count == 1u &&
           (def->op == IR_ZEXT || def->op == IR_SEXT || def->op == IR_TRUNC) &&
           ir_type_bytes(value->type) == 2u && ir_type_bytes(f->values[def->ops[0]].type) == 2u) {
        v = def->ops[0];
        value = &f->values[v];
        def = value->def_inst;
    }

    if (is_const_val(f, v, &bits)) {
        *out = insert_const_before(f, b, pos, IR_U8, bits & 255u)->result;
        return 1;
    }

    if (!def || value->is_param) {
        return 0;
    }

    if (def->op == IR_ZEXT && f->values[def->ops[0]].type == IR_U8) {
        *out = def->ops[0];
        return 1;
    }

    // Keep the original word read, call or shift and take its computed low byte
    if ((value->type == IR_U16 || value->type == IR_I16) &&
        (def->op == IR_LOAD || def->op == IR_CALL || def->op == IR_LSHR || def->op == IR_PARAM)) {
        IrInst *tr = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);

        tr->ops[0] = v;
        tr->op_count = 1u;
        ir_block_insert_before(b, pos, tr);
        f->values[tr->result].def_block = b->id;
        *out = tr->result;
        return 1;
    }

    if (ir_type_bits(value->type) != 16u || value->use_count > 1u) {
        return 0;
    }

    // Creating an instruction can move the value table. The producer itself stays in place
    if (def->op == IR_NOT) {
        IrInst *tr = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);
        IrInst *narrow = ir_inst_create(f, IR_NOT, IR_U8, AS_NONE);

        tr->ops[0] = def->ops[0];
        tr->op_count = 1u;
        ir_block_insert_before(b, pos, tr);
        f->values[tr->result].def_block = b->id;
        narrow->ops[0] = tr->result;
        narrow->op_count = 1u;
        ir_block_insert_before(b, pos, narrow);
        f->values[narrow->result].def_block = b->id;
        *out = narrow->result;
        return 1;
    }

    if (depth && byte_arithmetic(def->op)) {
        IrValId left;
        IrValId right;

        if (extract_u8_operand(f, b, pos, def->ops[0], depth - 1u, &left) &&
            extract_u8_operand(f, b, pos, def->ops[1], depth - 1u, &right)) {
            IrInst *narrow = ir_inst_create(f, def->op, IR_U8, AS_NONE);

            narrow->ops[0] = left;
            narrow->ops[1] = right;
            narrow->op_count = 2u;
            ir_block_insert_before(b, pos, narrow);
            f->values[narrow->result].def_block = b->id;
            *out = narrow->result;
            return 1;
        }
    }

    return 0;
}


static IrValId insert_binary_before(IrFunc *f, IrBlock *b, IrInst *pos, IrOp op,
                                    IrType type, IrValId left, IrValId right)
{
    IrInst *value = ir_inst_create(f, op, type, AS_NONE);

    value->ops[0] = left;
    value->ops[1] = right;
    value->op_count = 2;
    ir_block_insert_before(b, pos, value);
    f->values[value->result].def_block = b->id;
    return value->result;
}

static IrValId insert_trunc_before(IrFunc *f, IrBlock *b, IrInst *pos, IrType type, IrValId source)
{
    IrInst *value = ir_inst_create(f, IR_TRUNC, type, AS_NONE);

    value->ops[0] = source;
    value->op_count = 1;
    ir_block_insert_before(b, pos, value);
    f->values[value->result].def_block = b->id;
    return value->result;
}

// A byte taken from a wide value only needs the word that holds it, so
// trunc8(x >> 40) becomes trunc8(trunc16(x >> 32) >> 8) and skips a 64-bit shift
static int narrow_wide_byte_extract(IrFunc *f, IrBlock *b, IrInst *inst)
{
    const IrInst *def = f->values[inst->ops[0]].def_inst;
    const IrValue *source = &f->values[inst->ops[0]];
    uint32_t source_bits = ir_type_bits(source->type);
    uint64_t count;
    uint64_t word_shift;
    IrValId x;
    IrValId word;

    if ((inst->type != IR_U8 && inst->type != IR_I8) || source->is_param || !def ||
        (def->op != IR_LSHR && def->op != IR_ASHR) || source_bits < 32u ||
        !ir_type_is_int(source->type) || !is_const_val(f, def->ops[1], &count) ||
        count == 0u || (count & 7u) != 0u || count >= source_bits) {
        return 0;
    }

    // The wanted byte sits wholly inside the source, so the shift kind does not matter
    x = def->ops[0];
    word_shift = count & ~UINT64_C(15);

    if (word_shift != 0u) {
        IrValId amount = insert_const_before(f, b, inst, f->values[def->ops[1]].type, word_shift)->result;

        x = insert_binary_before(f, b, inst, IR_LSHR, source->type, x, amount);
    }

    word = insert_trunc_before(f, b, inst, IR_U16, x);

    if ((count & 15u) != 0u) {
        IrValId eight = insert_const_before(f, b, inst, IR_U16, 8u)->result;

        word = insert_binary_before(f, b, inst, IR_LSHR, IR_U16, word, eight);
    }

    inst->ops[0] = word;
    return 1;
}

// Signed division rounds toward zero, so only a negative dividend needs a bias
static int reduce_signed_power_of_two(IrFunc *f, IrBlock *b, IrInst *inst, uint64_t divisor)
{
    IrValId x = inst->ops[0];
    uint32_t bits = ir_type_bits(inst->type);
    uint64_t width_mask = type_mask_u64(inst->type);
    int negative = (divisor & (UINT64_C(1) << (bits - 1u))) != 0;
    uint64_t magnitude = (negative ? 0u - divisor : divisor) & width_mask;
    uint32_t shift;
    IrValId top_bit, sign, mask, bias, biased, count;

    if ((bits != 16u && bits != 32u) || !exact_log2_u64(magnitude, &shift) ||
        (inst->next && inst->next->op == IR_DIVMOD_REM && inst->next->ops[0] == inst->result)) {
        return 0;
    }

    if (shift == 0u) {
        if (inst->op == IR_SMOD) {
            inst->op = IR_CONST;
            inst->op_count = 0;
            inst->u.imm.u64 = 0;
        } else if (negative) {
            inst->op = IR_NEG;
            inst->op_count = 1;
        } else {
            ir_func_replace_all_uses(f, inst->result, x);
        }

        return 1;
    }

    // Only the minimum signed value reaches a quotient of one for this divisor
    if (shift == bits - 1u) {
        IrInst *equal = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);

        equal->ops[0] = x;
        equal->ops[1] = inst->ops[1];
        equal->op_count = 2;
        equal->u.cmp.pred = IR_CMP_EQ;
        ir_block_insert_before(b, inst, equal);
        f->values[equal->result].def_block = b->id;

        if (inst->op == IR_SMOD) {
            inst->op = IR_SELECT;
            inst->ops[0] = equal->result;
            inst->ops[1] = insert_const_before(f, b, inst, inst->type, 0)->result;
            inst->ops[2] = x;
            inst->op_count = 3;
        } else {
            inst->op = IR_ZEXT;
            inst->ops[0] = equal->result;
            inst->op_count = 1;
        }

        return 1;
    }

    // Keep word quotients and remainders intact for the shorter guarded MIR sequences
    if (bits == 16u || inst->op == IR_SMOD) {
        return 0;
    }

    top_bit = insert_const_before(f, b, inst, inst->type, bits - 1u)->result;
    mask = insert_const_before(f, b, inst, inst->type, magnitude - 1u)->result;

    if (shift == 1u) {
        bias = insert_binary_before(f, b, inst, IR_LSHR, inst->type, x, top_bit);
    } else {
        sign = insert_binary_before(f, b, inst, IR_ASHR, inst->type, x, top_bit);
        bias = insert_binary_before(f, b, inst, IR_AND, inst->type, sign, mask);
    }

    biased = insert_binary_before(f, b, inst, IR_ADD, inst->type, x, bias);

    count = insert_const_before(f, b, inst, inst->type, shift)->result;

    if (negative) {
        inst->ops[0] = insert_binary_before(f, b, inst, IR_ASHR, inst->type, biased, count);
        inst->op = IR_NEG;
        inst->op_count = 1;
    } else {
        inst->op = IR_ASHR;
        inst->ops[0] = biased;
        inst->ops[1] = count;
    }

    return 1;
}

typedef struct {
    IrValId base;
    uint16_t factor;
    uint16_t bias;
    unsigned cost;
} WordAffine;

// Follow constant arithmetic through single-use values and keep the result as factor * base + bias
static WordAffine word_affine(const IrFunc *f, IrValId v)
{
    WordAffine term = {v, 1, 0, 0};

    while (f->values[term.base].use_count == 1u) {
        const IrInst *op = f->values[term.base].def_inst;
        uint64_t c;
        unsigned side = 1;

        if (!op || (op->op != IR_ADD && op->op != IR_SUB && op->op != IR_MUL && op->op != IR_SHL)) {
            break;
        }

        if (!is_const_val(f, op->ops[side], &c)) {
            side = 0;

            if (!is_const_val(f, op->ops[side], &c) || op->op == IR_SHL) {
                break;
            }
        }

        if (op->op == IR_MUL || op->op == IR_SHL) {
            WordScale scale;

            if (op->op == IR_SHL) {
                if (c >= 16u) {
                    break;
                }

                c = 1ULL << c;
            }

            choose_word_scale((uint16_t)c, 0, 0, &scale);
            term.cost += scale.cost;
            term.factor = (uint16_t)((unsigned)term.factor * (uint16_t)c);
        } else {
            unsigned bias = (unsigned)term.factor * (uint16_t)c;

            term.cost += 4u;
            term.bias = (uint16_t)(op->op == IR_SUB && side ? term.bias - bias : term.bias + bias);

            if (op->op == IR_SUB && !side) {
                term.factor = (uint16_t)(0u - term.factor);
            }
        }

        term.base = op->ops[1u - side];
    }

    return term;
}

static int fold_word_affine(IrFunc *f, IrBlock *block, IrInst *inst)
{
    WordAffine a = word_affine(f, inst->ops[0]);
    WordAffine b = word_affine(f, inst->ops[1]);
    uint16_t factor, bias;
    WordScale scale;
    IrValId value = a.base;

    if (a.base != b.base || !a.cost || !b.cost) {
        return 0;
    }

    factor = (uint16_t)(inst->op == IR_ADD ? a.factor + b.factor : a.factor - b.factor);
    bias = (uint16_t)(inst->op == IR_ADD ? a.bias + b.bias : a.bias - b.bias);

    if (!choose_word_scale(factor, 0, 0, &scale) || scale.cost + (bias ? 4u : 0u) >= a.cost + b.cost + 4u) {
        return 0;
    }

    if (factor != 1u) {
        value = insert_const_before(f, block, inst, inst->type, factor)->result;

        if (factor) {
            value = insert_binary_before(f, block, inst, IR_MUL, inst->type, a.base, value);
        }
    }

    inst->op = IR_ADD;
    inst->ops[0] = value;
    inst->ops[1] = insert_const_before(f, block, inst, inst->type, bias)->result;
    return 1;
}

// Keep a byte that is tested here and added in the loop body in one word home
static int widen_tested_load(IrFunc *f, IrBlock *body, IrInst *extension)
{
    const IrValue *byte = &f->values[extension->ops[0]];
    IrInst *load = byte->def_inst;
    IrInst *test = load ? load->next : NULL;
    IrInst *branch = test ? test->next : NULL;
    IrBlock *header;

    if (extension->type != IR_U16 || byte->type != IR_U8 || byte->use_count != 2u ||
        !load || load->op != IR_LOAD || !test || test->op != IR_BOOL ||
        test->ops[0] != load->result || !branch || branch->op != IR_COND_BR ||
        branch->ops[0] != test->result || body->pred_count != 1u || body->preds[0] != load->block_id) {
        return 0;
    }

    header = f->blocks[load->block_id];

    if (header == body || header->pred_count < 2u) {
        return 0;
    }

    ir_block_remove(body, extension);
    ir_block_insert_before(header, test, extension);
    f->values[extension->result].def_block = header->id;
    test->ops[0] = extension->result;
    return 1;
}

static IrValId far_address_as_integer(const IrFunc *f, IrValId value)
{
    const IrInst *def = f->values[value].def_inst;

    while (def && (def->op == IR_ZEXT || def->op == IR_SEXT) &&
           ir_type_bits(def->type) == 32u && ir_type_bits(f->values[def->ops[0]].type) == 32u) {
        def = f->values[def->ops[0]].def_inst;
    }

    if (def && def->op == IR_PTR_TO_INT && f->values[def->ops[0]].type == IR_PTR24) {
        return def->ops[0];
    }

    return IR_VAL_NONE;
}

static IrValId far_distance_low_word(const IrFunc *f, const IrInst *inst)
{
    const IrInst *diff = f->values[inst->ops[0]].def_inst;
    IrValId left, right;
    const IrInst *address;

    if (ir_type_bits(inst->type) != 16u || !diff || diff->op != IR_SUB) {
        return IR_VAL_NONE;
    }

    left = far_address_as_integer(f, diff->ops[0]);
    right = far_address_as_integer(f, diff->ops[1]);
    address = left != IR_VAL_NONE ? f->values[left].def_inst : NULL;

    // A 24-bit address may wrap, but its low-word difference always preserves the low word of the offset
    if (address && address->op == IR_PTR_ADD && address->op_count == 2u && address->ops[0] == right &&
        address->u.ptr_add.scale == 1u && address->u.ptr_add.imm_offset == 0 &&
        ir_type_bits(f->values[address->ops[1]].type) >= 16u) {
        return address->ops[1];
    }

    return IR_VAL_NONE;
}

static IrValId high_byte_source(const IrFunc *f, IrValId value, int *shared)
{
    const IrInst *shift = f->values[value].def_inst;
    uint64_t count;

    *shared = f->values[value].use_count > 1u;

    if (shift && shift->op == IR_TRUNC && ir_type_bytes(shift->type) == 1u) {
        const IrValue *word = &f->values[shift->ops[0]];

        *shared |= word->use_count > 1u;
        shift = word->def_inst;
    }

    if (shift && shift->op == IR_LSHR && ir_type_bytes(shift->type) == 2u &&
        is_const_val(f, shift->ops[1], &count) && count == 8u) {
        return shift->ops[0];
    }

    return IR_VAL_NONE;
}

// Adding whole pages permutes the high byte, so equal adjustments cancel in equality tests
static IrValId page_adjustment_base(const IrFunc *f, IrValId value, uint16_t *adjustment)
{
    const IrInst *inst = f->values[value].def_inst;
    uint64_t constant;
    unsigned side = 1u;

    if (!inst || ir_type_bytes(inst->type) != 2u ||
        (inst->op != IR_ADD && inst->op != IR_SUB)) {
        return IR_VAL_NONE;
    }

    if (!is_const_val(f, inst->ops[side], &constant)) {
        side = 0u;

        if (inst->op != IR_ADD || !is_const_val(f, inst->ops[side], &constant)) {
            return IR_VAL_NONE;
        }
    }

    *adjustment = (uint16_t)(inst->op == IR_SUB ? 0u - constant : constant);

    if ((*adjustment & 0xffu) || f->values[inst->ops[1u - side]].type != inst->type) {
        return IR_VAL_NONE;
    }

    return inst->ops[1u - side];
}

// Move a constant adjustment to the other side of an equality at the same integer width
static int has_low_word_use(const IrInst *op)
{
    for (const IrInst *use = op->next; use; use = use->next) {
        if (use->op == IR_TRUNC && ir_type_bits(use->type) == 16u && use->ops[0] == op->result) {
            return 1;
        }
    }

    return 0;
}

static int fold_adjusted_equality(IrFunc *f, IrBlock *block, IrInst *cmp, uint64_t expected)
{
    const IrValue *value = &f->values[cmp->ops[0]];
    const IrInst *op = value->def_inst;
    IrValId base;
    uint64_t adjustment;
    unsigned side = 1;

    if ((cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !ir_type_is_int(value->type) || ir_type_bits(f->values[cmp->ops[1]].type) != ir_type_bits(value->type) ||
        !op || (op->op != IR_ADD && op->op != IR_SUB && op->op != IR_XOR)) {
        return 0;
    }

    if (!is_const_val(f, op->ops[side], &adjustment)) {
        side = 0;

        if (!is_const_val(f, op->ops[side], &adjustment)) {
            return 0;
        }
    }

    base = op->ops[1u - side];

    // A live counter step already sets the flags for its own zero test
    if (ir_type_bits(f->values[base].type) != ir_type_bits(value->type) ||
        (value->use_count > 1u &&
         (value->use_count != 2u || ir_type_bits(value->type) != 32u || op->op != IR_ADD ||
          !has_low_word_use(op)))) {
        return 0;
    }

    if (op->op == IR_XOR) {
        expected ^= adjustment;
    } else if (op->op == IR_ADD) {
        expected -= adjustment;
    } else {
        expected = side ? expected + adjustment : adjustment - expected;
    }

    cmp->ops[0] = base;
    cmp->ops[1] = insert_const_before(f, block, cmp, f->values[base].type, expected & type_mask_u64(value->type))->result;
    return 1;
}

// Comparing a value with its masked copy tests whether any removed bits are set
static int fold_masked_self_equality(IrFunc *f, IrBlock *block, IrInst *cmp)
{
    if (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) {
        return 0;
    }

    for (unsigned side = 0; side < 2u; ++side) {
        const IrInst *masked = f->values[cmp->ops[side]].def_inst;
        IrValId original = cmp->ops[1u - side];
        IrType type = f->values[original].type;
        IrValId mask;
        uint64_t kept_bits;

        if (!masked || masked->op != IR_AND || masked->type != type || !ir_type_is_int(type)) {
            continue;
        }

        mask = masked->ops[0] == original ? masked->ops[1] :
               masked->ops[1] == original ? masked->ops[0] : IR_VAL_NONE;

        if (mask != IR_VAL_NONE && is_const_val(f, mask, &kept_bits)) {
            IrValId removed = insert_const_before(f, block, cmp, type, ~kept_bits & type_mask_u64(type))->result;

            cmp->ops[0] = insert_binary_before(f, block, cmp, IR_AND, type, original, removed);
            cmp->ops[1] = insert_const_before(f, block, cmp, type, 0)->result;
            return 1;
        }
    }

    return 0;
}

// Equality only needs the original bits when both operands extend the same way
static int narrow_extended_equality(IrFunc *f, IrBlock *block, IrInst *cmp)
{
    const IrInst *left = f->values[cmp->ops[0]].def_inst;
    const IrInst *right = f->values[cmp->ops[1]].def_inst;
    IrType narrow;
    IrValId rhs;

    if ((cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !left || (left->op != IR_SEXT && left->op != IR_ZEXT) ||
        !right || left->type != right->type) {
        return 0;
    }

    narrow = f->values[left->ops[0]].type;

    if (ir_type_bytes(narrow) >= ir_type_bytes(left->type)) {
        return 0;
    }

    if (right->op == left->op && f->values[right->ops[0]].type == narrow) {
        rhs = right->ops[0];
    } else if (right->op == IR_CONST && left->op == IR_SEXT) {
        uint64_t mask = type_mask_u64(narrow);
        uint64_t wide = type_mask_u64(left->type);
        uint64_t literal = right->u.imm.u64 & wide;
        uint64_t sign = (mask >> 1) + 1u;
        uint64_t upper = literal & sign ? wide ^ mask : 0u;

        if ((literal & ~mask) != upper) {
            return 0;
        }

        rhs = insert_const_before(f, block, cmp, narrow, literal & mask)->result;
    } else {
        return 0;
    }

    cmp->ops[0] = left->ops[0];
    cmp->ops[1] = rhs;
    return 1;
}

// Equality of the high bytes is a test of the high bits that differ between two live words
static int compare_word_high_bytes(IrFunc *f, IrBlock *b, IrInst *cmp)
{
    IrValId left, right, diff, mask;
    IrType type;
    int shared_left, shared_right;
    uint16_t left_adjustment, right_adjustment;
    IrValId left_base, right_base;

    if ((cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        f->values[cmp->ops[0]].type != f->values[cmp->ops[1]].type) {
        return 0;
    }

    left = high_byte_source(f, cmp->ops[0], &shared_left);
    right = high_byte_source(f, cmp->ops[1], &shared_right);

    if (!left || !right || f->values[left].type != f->values[right].type) {
        return 0;
    }

    left_base = page_adjustment_base(f, left, &left_adjustment);
    right_base = page_adjustment_base(f, right, &right_adjustment);

    if (left_base && right_base && left_adjustment == right_adjustment) {
        left = left_base;
        right = right_base;
    } else if ((shared_left && shared_right) ||
               f->values[left].use_count <= 1u || f->values[right].use_count <= 1u) {
        return 0;
    }

    type = f->values[left].type;
    diff = insert_binary_before(f, b, cmp, IR_XOR, type, left, right);
    mask = insert_const_before(f, b, cmp, type, 0xff00u)->result;
    cmp->ops[0] = insert_binary_before(f, b, cmp, IR_AND, type, diff, mask);
    cmp->ops[1] = insert_const_before(f, b, cmp, type, 0u)->result;
    return 1;
}

static int zero_extended_byte(const IrFunc *f, const IrValue *value, int equality)
{
    const IrInst *cast = value->def_inst;
    IrType source;

    if (!cast || cast->op != IR_ZEXT) {
        return 0;
    }

    source = f->values[cast->ops[0]].type;
    return source == IR_U8 || (equality && source == IR_I8);
}

static int fold_word_quotient_test(IrFunc *f, IrBlock *block, IrInst *test)
{
    const IrInst *quotient = f->values[test->ops[0]].def_inst;
    IrValId input;
    IrCmpPred pred;
    uint64_t divisor;
    uint16_t bound;

    if (!quotient || (quotient->op != IR_UDIV && quotient->op != IR_SDIV) ||
        ir_type_bytes(quotient->type) != 2u ||
        f->values[quotient->result].use_count != 1u ||
        !is_const_val(f, quotient->ops[1], &divisor) || !(uint16_t)divisor) {
        return 0;
    }

    input = quotient->ops[0];
    bound = (uint16_t)divisor;
    pred = test->op == IR_BOOL ? IR_CMP_NE : test->u.cmp.pred;

    if (quotient->op == IR_SDIV) {
        uint16_t distance;

        if (bound >= 0x8000u) {
            bound = (uint16_t)(0u - bound);
        }

        if (bound == 1u) {
            return 0;
        }

        // Truncation toward zero gives a zero quotient for dividends in [1-d, d-1]
        distance = bound - 1u;
        input = insert_binary_before(f, block, test, IR_ADD, IR_U16, input,
                                     insert_const_before(f, block, test, IR_U16, distance)->result);
        bound = (uint16_t)(2u * distance + 1u);
    }

    test->op = IR_CMP;
    test->op_count = 2u;
    test->ops[0] = input;
    test->ops[1] = insert_const_before(f, block, test, f->values[input].type, bound)->result;
    test->u.cmp.pred = pred == IR_CMP_EQ ? IR_CMP_ULT : IR_CMP_UGE;
    return 1;
}

static int narrow_extended_sign_test(IrFunc *f, IrBlock *block, IrInst *cmp)
{
    const IrInst *cast = f->values[cmp->ops[0]].def_inst;
    IrCmpPred pred = cmp->u.cmp.pred;
    IrType source;

    if (pred < IR_CMP_SLT || !cast || (cast->op != IR_ZEXT && cast->op != IR_SEXT)) {
        return 0;
    }

    source = f->values[cast->ops[0]].type;

    if (!ir_type_is_int(source) || source == IR_I1 ||
        ir_type_bytes(source) >= ir_type_bytes(cast->type)) {
        return 0;
    }

    if (cast->op == IR_ZEXT) {
        if (pred == IR_CMP_SLT || pred == IR_CMP_SGE) {
            cmp->op = IR_CONST;
            cmp->op_count = 0;
            cmp->u.imm.u64 = pred == IR_CMP_SGE;
            return 1;
        }

        pred = pred == IR_CMP_SLE ? IR_CMP_EQ : IR_CMP_NE;
    }

    cmp->ops[0] = cast->ops[0];
    cmp->ops[1] = insert_const_before(f, block, cmp, source, 0)->result;
    cmp->u.cmp.pred = pred;
    return 1;
}

// Fold local arithmetic, address calculations and byte conversions
// A step x + k1 that an earlier block already made and still uses elsewhere stays live
// anyway, so stepping from it is cheaper than keeping x alive into this block too. A chain
// that cancels out to x itself still folds, since that leaves no step at all
static int keeps_shared_step(const IrValue *inner, const IrBlock *b, uint64_t combined)
{
    return combined != 0u && inner->use_count >= 2u && inner->def_block != b->id;
}

// XORing the same value twice leaves the other operand
static IrValId cancel_repeated_xor(const IrFunc *f, const IrInst *inst)
{
    for (unsigned side = 0; side < 2; ++side) {
        const IrInst *inner = f->values[inst->ops[side]].def_inst;
        IrValId repeated = inst->ops[1 - side];

        if (!inner || inner->op != IR_XOR || inner->type != inst->type) {
            continue;
        }

        for (unsigned i = 0; i < 2; ++i) {
            IrValId remaining = inner->ops[1 - i];

            if (inner->ops[i] == repeated && f->values[remaining].type == inst->type) {
                return remaining;
            }
        }
    }

    return IR_VAL_NONE;
}

// Rewrite every reference one instruction makes to old_val, matching ir_block_replace_uses,
// and return how many references ir_func_recompute_uses counted there
static uint32_t replace_inst_refs(IrInst *inst, IrValId old_val, IrValId new_val)
{
    uint32_t replaced = 0;
    uint32_t k;

    for (k = 0; k < inst->op_count; ++k) {
        if (inst->ops[k] == old_val) {
            inst->ops[k] = new_val;
            ++replaced;
        }
    }

    if (inst->op == IR_CALL) {
        if (inst->u.call.callee_val == old_val) {
            inst->u.call.callee_val = new_val;
            ++replaced;
        }

        if (inst->u.call.sret_ptr == old_val) {
            inst->u.call.sret_ptr = new_val;
            ++replaced;
        }

        for (k = 0; k < inst->u.call.args.count; ++k) {
            if (inst->u.call.args.items[k] == old_val) {
                inst->u.call.args.items[k] = new_val;
                ++replaced;
            }
        }
    } else if (inst->op == IR_BR) {
        for (k = 0; k < inst->u.br.args.count; ++k) {
            if (inst->u.br.args.items[k] == old_val) {
                inst->u.br.args.items[k] = new_val;
                ++replaced;
            }
        }
    } else if (inst->op == IR_COND_BR) {
        for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
            if (inst->u.cond_br.true_args.items[k] == old_val) {
                inst->u.cond_br.true_args.items[k] = new_val;
                ++replaced;
            }
        }

        for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
            if (inst->u.cond_br.false_args.items[k] == old_val) {
                inst->u.cond_br.false_args.items[k] = new_val;
                ++replaced;
            }
        }
    }

    return replaced;
}

// Same result as ir_func_replace_all_uses for the instruction being simplified. Its use
// count is still exact here, since uses were counted when the pass began and reverse
// post-order reaches a definition before anything that could read it. Readers usually
// follow the definition, so look there first and stop once every reference is rewritten
static void replace_current_uses(IrFunc *f, IrInst *def, IrValId new_val)
{
    IrValId old_val = def->result;
    uint32_t left = f->values[old_val].use_count;
    IrBlockId home = def->block_id;
    uint32_t bi;

    if (old_val == new_val) {
        return;
    }

    for (IrInst *inst = def->next; inst && left; inst = inst->next) {
        uint32_t replaced = replace_inst_refs(inst, old_val, new_val);

        left -= replaced < left ? replaced : left;
    }

    for (bi = 0; bi < f->block_count && left; ++bi) {
        IrInst *end = bi == home ? def->next : NULL; // the rest of the home block is done

        for (IrInst *inst = f->blocks[bi]->first; inst != end && left; inst = inst->next) {
            uint32_t replaced = replace_inst_refs(inst, old_val, new_val);

            left -= replaced < left ? replaced : left;
        }
    }
}

// Scaling a masked word index by two cancels one right shift. A shift of eight then costs just XBA
static int fold_word_index(IrFunc *f, IrBlock *b, IrInst *address)
{
    const IrInst *bits = f->values[address->ops[1]].def_inst;
    const IrInst *shift;
    uint64_t mask, distance;
    IrValId amount, high, scaled_mask;

    // Far subscripts widen before scaling. The masked high byte still fits in a word
    if (address->type == IR_PTR24) {
        if (!bits || bits->op != IR_ZEXT || f->values[bits->result].use_count != 1u) {
            return 0;
        }

        bits = f->values[bits->ops[0]].def_inst;
    }

    if (!bits || bits->op != IR_AND || bits->type != IR_U16 ||
        f->values[bits->result].use_count != 1u || !is_const_val(f, bits->ops[1], &mask)) {
        return 0;
    }

    shift = f->values[bits->ops[0]].def_inst;

    if (!shift || shift->op != IR_LSHR || shift->type != IR_U16 ||
        f->values[shift->result].use_count != 1u || !is_const_val(f, shift->ops[1], &distance) ||
        distance != 9u) {
        return 0;
    }

    amount = insert_const_before(f, b, address, IR_U16, distance - 1u)->result;
    high = insert_binary_before(f, b, address, IR_LSHR, IR_U16, shift->ops[0], amount);
    scaled_mask = insert_const_before(f, b, address, IR_U16, (mask << 1) & UINT16_MAX)->result;
    address->ops[1] = insert_binary_before(f, b, address, IR_AND, IR_U16, high, scaled_mask);
    address->u.ptr_add.scale = 1u;
    return 1;
}

static int simplify_algebraic(IrFunc *f, const Parser *parser, int reduce_strength)
{
    int changed = 0;
    uint32_t r;

    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    for (r = 0; r < f->rpo_count; ++r) {
        IrBlock *b = f->blocks[f->rpo_order[r]];
        IrInst *inst = b->first;

        while (inst) {
            IrInst *next = inst->next;
            uint64_t c0 = 0;
            uint64_t c1 = 0;
            int has_c0 = (inst->op_count >= 1u) ? is_const_val(f, inst->ops[0], &c0) : 0;
            int has_c1 = (inst->op_count >= 2u) ? is_const_val(f, inst->ops[1], &c1) : 0;
            uint64_t tmask = type_mask_u64(inst->type);

            if (inst->op == IR_CALL && inst->u.call.is_helper &&
                inst->u.call.callee_name && !strcmp(inst->u.call.callee_name, "__fp_raise")) {
                const IrInst *previous = inst->prev;
                uint64_t mask, prior;

                while (previous && (previous->op == IR_CONST || previous->op == IR_NOP)) {
                    previous = previous->prev;
                }

                // With no intervening instruction that can clear the sticky flag, one raise is enough
                if (previous && previous->op == IR_CALL && previous->u.call.is_helper &&
                    previous->u.call.callee_name && !strcmp(previous->u.call.callee_name, "__fp_raise") &&
                    is_const_val(f, previous->u.call.args.items[0], &prior) &&
                    is_const_val(f, inst->u.call.args.items[0], &mask) && (prior & mask) == mask) {
                    ir_block_remove(b, inst);
                    changed = 1;
                    inst = next;
                    continue;
                }
            }

            // Give constant shift counts the shifted type so equal shifts share one key
            if ((inst->op == IR_SHL || inst->op == IR_LSHR || inst->op == IR_ASHR) &&
                inst->op_count == 2u && has_c1 && ir_type_is_int(inst->type) &&
                f->values[inst->ops[1]].type != inst->type && c1 < ir_type_bits(inst->type)) {
                inst->ops[1] = insert_const_before(f, b, inst, inst->type, c1)->result;
                changed = 1;
            }

            // Put constant operand on the right for commutative ops
            if (is_commutative_inst(inst) && has_c0 && !has_c1) {
                IrValId tmp = inst->ops[0];

                inst->ops[0] = inst->ops[1];
                inst->ops[1] = tmp;
                c1 = c0;
                has_c1 = 1;
                has_c0 = 0;
                changed = 1;
            } else if (inst->op == IR_CMP && has_c0 && !has_c1) {
                IrValId tmp = inst->ops[0];
                IrCmpPred p = inst->u.cmp.pred;

                if (p == IR_CMP_ULT) {
                    p = IR_CMP_UGT;
                } else if (p == IR_CMP_UGT) {
                    p = IR_CMP_ULT;
                } else if (p == IR_CMP_ULE) {
                    p = IR_CMP_UGE;
                } else if (p == IR_CMP_UGE) {
                    p = IR_CMP_ULE;
                } else if (p == IR_CMP_SLT) {
                    p = IR_CMP_SGT;
                } else if (p == IR_CMP_SGT) {
                    p = IR_CMP_SLT;
                } else if (p == IR_CMP_SLE) {
                    p = IR_CMP_SGE;
                } else if (p == IR_CMP_SGE) {
                    p = IR_CMP_SLE;
                }

                inst->ops[0] = inst->ops[1];
                inst->ops[1] = tmp;
                inst->u.cmp.pred = p;
                c1 = c0;
                has_c1 = 1;
                has_c0 = 0;
                changed = 1;
            }

            if (inst->op == IR_CMP && has_c1 && c1 == 0 &&
                ir_type_is_int(f->values[inst->ops[0]].type)) {
                if (narrow_extended_sign_test(f, b, inst)) {
                    changed = 1;
                    inst = next;
                    continue;
                }

                // An unsigned value exceeds zero exactly when it is nonzero
                if (inst->u.cmp.pred == IR_CMP_UGT) {
                    inst->u.cmp.pred = IR_CMP_NE;
                    changed = 1;
                } else if (inst->u.cmp.pred == IR_CMP_ULE) {
                    inst->u.cmp.pred = IR_CMP_EQ;
                    changed = 1;
                }
            }

            if (reduce_strength && (inst->op == IR_BOOL ||
                (inst->op == IR_CMP && has_c1 && c1 == 0 &&
                 (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE))) &&
                fold_word_quotient_test(f, b, inst)) {
                changed = 1;
                inst = next;
                continue;
            }

            if (has_c1 && (inst->op == IR_OR || inst->op == IR_AND || inst->op == IR_XOR)) {
                const IrValue *input = &f->values[inst->ops[0]];
                const IrInst *inner = input->def_inst;
                uint64_t bits;

                if (input->use_count == 1u && inner && inner->op == inst->op &&
                    inner->type == inst->type && is_const_val(f, inner->ops[1], &bits)) {
                    if (inst->op == IR_OR) {
                        c1 |= bits;
                    } else if (inst->op == IR_AND) {
                        c1 &= bits;
                    } else {
                        c1 ^= bits;
                    }

                    inst->ops[0] = inner->ops[0];
                    inst->ops[1] = insert_const_before(f, b, inst, inst->type, c1)->result;
                    changed = 1;
                }
            }

            // A final mask can also clear the bits removed before a logical shift
            if (inst->op == IR_AND && has_c1 && ir_type_bits(inst->type) == 16u) {
                IrInst *shift = f->values[inst->ops[0]].def_inst;
                uint64_t count, bits;

                if (shift && (shift->op == IR_SHL || shift->op == IR_LSHR) &&
                    f->values[shift->result].use_count == 1u && is_const_val(f, shift->ops[1], &count) &&
                    count < 16u) {
                    const IrInst *mask = f->values[shift->ops[0]].def_inst;

                    if (mask && mask->op == IR_AND && is_const_val(f, mask->ops[1], &bits)) {
                        uint64_t kept = shift->op == IR_SHL ? bits << count : bits >> count;

                        shift->ops[0] = mask->ops[0];

                        if ((c1 & kept) != c1) {
                            c1 &= kept;
                            inst->ops[1] = insert_const_before(f, b, inst, inst->type, c1)->result;
                        }

                        changed = 1;
                    }
                }
            }

            if (reduce_strength && inst->op == IR_SHL && inst->type == IR_U32 &&
                has_c0 && c0 <= UINT16_MAX && !has_c1 &&
                ir_type_bytes(f->values[inst->ops[1]].type) == 2u) {
                if (!f->dom_valid) {
                    ir_func_compute_doms(f);
                }

                uint64_t count = ir_unsigned_max_at(f, inst->ops[1], b->id);

                if (count < 16u && c0 <= (UINT16_MAX >> count)) {
                    IrValId base = insert_const_before(f, b, inst, IR_U16, c0)->result;

                    // Every reachable shift fits before the result is widened again
                    inst->ops[0] = insert_binary_before(f, b, inst, IR_SHL, IR_U16,
                                                        base, inst->ops[1]);
                    inst->op = IR_ZEXT;
                    inst->op_count = 1u;
                    changed = 1;
                    inst = next;
                    continue;
                }
            }

            // Drop an input mask when the word shift discards every bit it would clear
            if (has_c1 && ir_type_bits(inst->type) == 16u && c1 > 0 && c1 < 16u &&
                (inst->op == IR_SHL || inst->op == IR_LSHR || inst->op == IR_ASHR)) {
                const IrInst *mask = f->values[inst->ops[0]].def_inst;
                uint64_t bits;
                uint64_t kept = inst->op == IR_SHL ? tmask >> c1 : (tmask << c1) & tmask;

                if (mask && mask->op == IR_AND && is_const_val(f, mask->ops[1], &bits) &&
                    (bits & kept) == kept) {
                    inst->ops[0] = mask->ops[0];
                    changed = 1;
                }
            }

            if (reduce_strength && (inst->type == IR_I16 || inst->type == IR_U16) &&
                (inst->op == IR_ADD || inst->op == IR_SUB) && !has_c0 && !has_c1 &&
                fold_word_affine(f, b, inst)) {
                changed = 1;
                inst = next;
                continue;
            }

            switch (inst->op) {
            case IR_ADD:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (has_c1 && ir_type_bits(inst->type) <= 32u) {
                    // Fold chained (x +/- k1) + k2 into one op
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t k1 = 0;

                    if (!lv->is_param && lv->def_inst &&
                        (lv->def_inst->op == IR_ADD || lv->def_inst->op == IR_SUB) &&
                        lv->def_inst->type == inst->type &&
                        is_const_val(f, lv->def_inst->ops[1], &k1)) {
                        IrInst *inner = lv->def_inst;
                        IrValId input = inner->ops[0];
                        uint64_t comb = (inner->op == IR_ADD)
                                            ? ((k1 + c1) & tmask)
                                            : ((c1 - k1) & tmask);

                        if (!keeps_shared_step(lv, b, comb)) {
                            IrInst *nc = insert_const_before(f, b, inst, inst->type, comb);

                            inst->ops[0] = input;
                            inst->ops[1] = nc->result;
                            changed = 1;
                        }
                    }
                }

                break;
            case IR_SUB: {
                const IrInst *left = f->values[inst->ops[0]].def_inst;
                uint64_t shift;

                if (has_c0 && (c0 & tmask) == tmask && ir_type_is_int(inst->type)) {
                    // Subtracting from an all-ones word complements every bit
                    inst->op = IR_NOT;
                    inst->ops[0] = inst->ops[1];
                    inst->op_count = 1u;
                    changed = 1;
                } else if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (inst->ops[0] == inst->ops[1]) {
                    IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                    ir_func_replace_all_uses(f, inst->result, z->result);
                    changed = 1;
                } else if (left && left->op == IR_SHL && ir_type_is_int(inst->type) &&
                           left->type == inst->type && left->ops[0] == inst->ops[1] &&
                           f->values[inst->ops[1]].type == inst->type &&
                           is_const_val(f, left->ops[1], &shift) && shift == 1u) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[1]);
                    changed = 1;
                } else if (has_c1 && ir_type_bits(inst->type) <= 32u) {
                    // Fold chained (x +/- k1) - k2 into one op
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t k1 = 0;

                    if (!lv->is_param && lv->def_inst &&
                        (lv->def_inst->op == IR_ADD || lv->def_inst->op == IR_SUB) &&
                        lv->def_inst->type == inst->type &&
                        is_const_val(f, lv->def_inst->ops[1], &k1)) {
                        IrInst *inner = lv->def_inst;
                        IrValId input = inner->ops[0];
                        uint64_t net = inner->op == IR_SUB ? ((k1 + c1) & tmask) : ((k1 - c1) & tmask);

                        if (keeps_shared_step(lv, b, net)) {
                            // The shared step stays, and this one steps from it
                        } else if (inner->op == IR_SUB) {
                            uint64_t comb = (k1 + c1) & tmask;
                            IrInst *nc = insert_const_before(f, b, inst, inst->type, comb);

                            inst->ops[0] = input;
                            inst->ops[1] = nc->result;
                            changed = 1;
                        } else {
                            uint64_t comb = (k1 - c1) & tmask;
                            IrInst *nc = insert_const_before(f, b, inst, inst->type, comb);

                            inst->op = IR_ADD;
                            inst->ops[0] = input;
                            inst->ops[1] = nc->result;
                            changed = 1;
                        }
                    }
                }

                break;
            }
            case IR_MUL:
                if (has_c1) {
                    uint64_t k = c1 & tmask;
                    uint32_t sh = 0;

                    if (k == 0ULL) {
                        IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                        ir_func_replace_all_uses(f, inst->result, z->result);
                        changed = 1;
                    } else if (k == 1ULL) {
                        ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                        changed = 1;
                    } else if (reduce_strength && ir_type_bits(inst->type) <= 32u &&
                               exact_log2_u64(k, &sh) &&
                               sh > 0 && sh < ir_type_bits(inst->type)) {
                        IrInst *shc = insert_const_before(f, b, inst, inst->type, (uint64_t)sh);

                        inst->op = IR_SHL;
                        inst->ops[1] = shc->result;
                        changed = 1;
                    }
                }

                // If only the low 8 bits of a 16-bit product are used, narrow operands to 8-bit so
                // SNES hardware 8x8 multiply ($4202/$4203/$4216) replaces __mul16
                if (!has_c1 && reduce_strength && ir_type_bits(inst->type) == 16u &&
                    f->values[inst->result].use_count == 1u) {
                    int low8_only = 0;

                    for (const IrInst *u = inst->next; u; u = u->next) {
                        uint64_t mk = 0;

                        if (u->op == IR_TRUNC && u->ops[0] == inst->result &&
                            ir_type_bits(u->type) == 8u) {
                            low8_only = 1;
                            break;
                        }

                        if (u->op == IR_AND &&
                            (u->ops[0] == inst->result || u->ops[1] == inst->result)) {
                            if (is_const_val(f, u->ops[1], &mk) && (mk & 0xFF00ULL) == 0ULL) {
                                low8_only = 1;
                                break;
                            }

                            if (f->values[u->result].use_count == 1u) {
                                const IrInst *un = u->next;

                                while (un && un->op == IR_CONST) {
                                    un = un->next;
                                }

                                if (un && un->op == IR_AND &&
                                    (un->ops[0] == u->result || un->ops[1] == u->result) &&
                                    is_const_val(f, un->ops[1], &mk) &&
                                    (mk & 0xFF00ULL) == 0ULL) {
                                    low8_only = 1;
                                    break;
                                }
                            }
                        }
                    }

                    if (low8_only) {
                        for (uint32_t side = 0; side < 2u; ++side) {
                            IrValId ov = inst->ops[side];
                            const IrValue *v = &f->values[ov];
                            uint64_t mk = 0;
                            int already_u8 = (!v->is_param && v->def_inst &&
                                              ((v->def_inst->op == IR_ZEXT &&
                                                ir_type_bits(f->values[v->def_inst->ops[0]].type) == 8u) ||
                                               (v->def_inst->op == IR_AND &&
                                                is_const_val(f, v->def_inst->ops[1], &mk) &&
                                                (mk & 0xFF00ULL) == 0ULL)));

                            if (!already_u8) {
                                IrInst *mc = insert_const_before(f, b, inst, inst->type, 0xFFULL);
                                IrInst *ma = ir_inst_create(f, IR_AND, inst->type, AS_NONE);

                                ma->op_count = 2u;
                                ma->ops[0] = ov;
                                ma->ops[1] = mc->result;
                                ir_block_insert_before(b, inst, ma);
                                f->values[ma->result].def_block = b->id;
                                inst->ops[side] = ma->result;
                                changed = 1;
                            }
                        }
                    }
                }

                break;
            case IR_UDIV:
                if (has_c1) {
                    uint64_t k = c1 & tmask;
                    uint32_t sh = 0;
                    IrInst *paired_rem =
                        (inst->next && inst->next->op == IR_DIVMOD_REM &&
                         inst->next->ops[0] == inst->result)
                            ? inst->next
                            : NULL;

                    if (k == 1ULL) {
                        if (paired_rem) {
                            IrInst *z = insert_const_before(f, b, paired_rem, paired_rem->type, 0ULL);

                            ir_func_replace_all_uses(f, paired_rem->result, z->result);
                        }

                        ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                        changed = 1;
                    } else if (reduce_strength && ir_type_bits(inst->type) <= 32u &&
                               exact_log2_u64(k, &sh) &&
                               sh > 0 && sh < ir_type_bits(inst->type)) {
                        IrInst *shc = insert_const_before(f, b, inst, inst->type, (uint64_t)sh);

                        if (paired_rem) {
                            IrInst *mc = insert_const_before(f, b, paired_rem, paired_rem->type,
                                                             k - 1ULL);

                            paired_rem->op = IR_AND;
                            paired_rem->op_count = 2u;
                            paired_rem->ops[0] = inst->ops[0];
                            paired_rem->ops[1] = mc->result;
                        }

                        inst->op = IR_LSHR;
                        inst->ops[1] = shc->result;
                        changed = 1;
                    }
                }

                break;
            case IR_SDIV:
                if (has_c1 && reduce_strength &&
                    reduce_signed_power_of_two(f, b, inst, c1)) {
                    changed = 1;
                    break;
                }

                if (has_c1 && (c1 & tmask) == 1ULL) {
                    if (inst->next && inst->next->op == IR_DIVMOD_REM &&
                        inst->next->ops[0] == inst->result) {
                        IrInst *z = insert_const_before(f, b, inst->next, inst->next->type, 0ULL);

                        ir_func_replace_all_uses(f, inst->next->result, z->result);
                    }

                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                }

                break;
            case IR_UMOD:
                if (has_c1) {
                    uint64_t k = c1 & tmask;
                    uint32_t sh = 0;
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t inner_c = 0;

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_UMOD &&
                        is_const_val(f, lv->def_inst->ops[1], &inner_c) &&
                        (inner_c & tmask) == k) {
                        ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                        changed = 1;
                        break;
                    }

                    if (k == 1ULL) {
                        IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                        ir_func_replace_all_uses(f, inst->result, z->result);
                        changed = 1;
                    } else if (reduce_strength && ir_type_bits(inst->type) <= 32u &&
                               exact_log2_u64(k, &sh) &&
                               sh > 0 && sh < ir_type_bits(inst->type)) {
                        IrInst *mc = insert_const_before(f, b, inst, inst->type, k - 1ULL);

                        inst->op = IR_AND;
                        inst->ops[1] = mc->result;
                        changed = 1;
                    }
                }

                break;
            case IR_SMOD:
                if (has_c1) {
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t inner_c = 0;

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_SMOD &&
                        is_const_val(f, lv->def_inst->ops[1], &inner_c) &&
                        (inner_c & tmask) == (c1 & tmask)) {
                        ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                        changed = 1;
                        break;
                    }
                }

                if (has_c1 && reduce_strength &&
                    reduce_signed_power_of_two(f, b, inst, c1)) {
                    changed = 1;
                    break;
                }

                if (has_c1 && (c1 & tmask) == 1ULL) {
                    IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                    ir_func_replace_all_uses(f, inst->result, z->result);
                    changed = 1;
                }

                break;
            case IR_AND:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                    ir_func_replace_all_uses(f, inst->result, z->result);
                    changed = 1;
                } else if (has_c1 && (c1 & tmask) == tmask) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (inst->ops[0] == inst->ops[1]) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (reduce_strength && has_c1 && c1 <= 0xffu &&
                           ir_type_bits(inst->type) == 16u &&
                           f->values[inst->ops[0]].def_inst &&
                           f->values[inst->ops[0]].def_inst->op == IR_SEXT &&
                           promoted_near_byte_load(f, inst->ops[0])) {
                    IrValId input = promoted_near_byte_load(f, inst->ops[0])->result;
                    IrInst *low = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);
                    IrValId mask;

                    // The mask discards every bit supplied by sign extension
                    low->ops[0] = input;
                    low->op_count = 1u;
                    ir_block_insert_before(b, inst, low);
                    f->values[low->result].def_block = b->id;
                    mask = insert_const_before(f, b, inst, IR_U8, c1)->result;
                    inst->ops[0] = insert_binary_before(f, b, inst, IR_AND, IR_U8, low->result, mask);
                    inst->op = IR_ZEXT;
                    inst->op_count = 1u;
                    changed = 1;
                } else if (ir_type_bits(inst->type) == 16u) {
                    // Narrow 16-bit and(zext(u8), load16_or_zext) to native u8 and
                    int side;

                    for (side = 0; side < 2; ++side) {
                        IrValId zv = inst->ops[side];
                        IrValId ov = inst->ops[1 - side];
                        const IrValue *zval = &f->values[zv];
                        const IrValue *oval = &f->values[ov];

                        if (!zval->is_param && zval->def_inst && zval->def_inst->op == IR_ZEXT &&
                            zval->def_inst->op_count == 1u &&
                            f->values[zval->def_inst->ops[0]].type == IR_U8) {
                            IrValId a8 = zval->def_inst->ops[0];
                            IrValId b8 = IR_VAL_NONE;

                            if (!oval->is_param && oval->def_inst &&
                                oval->def_inst->op == IR_ZEXT &&
                                oval->def_inst->op_count == 1u &&
                                f->values[oval->def_inst->ops[0]].type == IR_U8) {
                                b8 = oval->def_inst->ops[0];
                            } else if (!oval->is_param && oval->def_inst &&
                                       oval->def_inst->op == IR_LOAD &&
                                       oval->use_count == 1u && oval->def_block == b->id &&
                                       (oval->def_inst->u.mem.flags &
                                        (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0 &&
                                       ir_type_bytes(oval->type) == 2u) {
                                // An earlier rewrite can add a word consumer before this pass ends
                                ir_func_recompute_uses(f);

                                if (oval->use_count == 1u) {
                                    oval->def_inst->type = IR_U8;
                                    oval->def_inst->u.mem.access_bytes = 1u;
                                    f->values[ov].type = IR_U8;
                                    b8 = ov;
                                }
                            }

                            if (b8 != IR_VAL_NONE) {
                                IrInst *and8 = ir_inst_create(f, IR_AND, IR_U8, AS_NONE);

                                and8->ops[0] = a8;
                                and8->ops[1] = b8;
                                and8->op_count = 2u;
                                ir_block_insert_before(b, inst, and8);
                                f->values[and8->result].def_block = b->id;
                                inst->op = IR_ZEXT;
                                inst->ops[0] = and8->result;
                                inst->op_count = 1u;
                                changed = 1;
                                break;
                            }
                        }
                    }
                }

                break;
            case IR_OR:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (inst->ops[0] == inst->ops[1]) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                }

                break;
            case IR_XOR:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (inst->ops[0] == inst->ops[1]) {
                    IrInst *z = insert_const_before(f, b, inst, inst->type, 0ULL);

                    ir_func_replace_all_uses(f, inst->result, z->result);
                    changed = 1;
                } else if (has_c1) {
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t lc = 0;

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_XOR &&
                        is_const_val(f, lv->def_inst->ops[1], &lc)) {
                        uint64_t comb = (lc ^ c1) & tmask;

                        if (comb == 0ULL) {
                            ir_func_replace_all_uses(f, inst->result, lv->def_inst->ops[0]);
                        } else {
                            IrInst *kc = insert_const_before(f, b, inst, inst->type, comb);

                            inst->ops[0] = lv->def_inst->ops[0];
                            inst->ops[1] = kc->result;
                        }

                        changed = 1;
                    }
                } else if (reduce_strength) {
                    IrValId remaining = cancel_repeated_xor(f, inst);

                    if (remaining != IR_VAL_NONE) {
                        ir_func_replace_all_uses(f, inst->result, remaining);
                        changed = 1;
                    }
                }

                break;
            case IR_SHL:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (has_c1 && ir_type_bits(inst->type) == 16u && c1 > 0ULL && c1 < 16ULL) {
                    // Fold (x >> k1) << k2 into a single masked shift
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t k1 = 0;

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_LSHR &&
                        lv->type == inst->type && is_const_val(f, lv->def_inst->ops[1], &k1) &&
                        k1 > 0ULL && k1 < 16ULL) {
                        uint64_t k2 = c1;
                        IrValId x = lv->def_inst->ops[0];

                        if (k1 == k2) {
                            uint64_t mask = (0xFFFFULL << k2) & 0xFFFFULL;
                            IrInst *mc = insert_const_before(f, b, inst, inst->type, mask);

                            inst->op = IR_AND;
                            inst->ops[0] = x;
                            inst->ops[1] = mc->result;
                            changed = 1;
                        } else if (k2 > k1) {
                            uint64_t mask = (0xFFFFULL << k2) & 0xFFFFULL;
                            IrInst *shc = insert_const_before(f, b, inst, inst->type, k2 - k1);
                            IrInst *sh = ir_inst_create(f, IR_SHL, inst->type, AS_NONE);
                            IrInst *mc;

                            sh->ops[0] = x;
                            sh->ops[1] = shc->result;
                            sh->op_count = 2u;
                            ir_block_insert_before(b, inst, sh);
                            f->values[sh->result].def_block = b->id;
                            mc = insert_const_before(f, b, inst, inst->type, mask);
                            inst->op = IR_AND;
                            inst->ops[0] = sh->result;
                            inst->ops[1] = mc->result;
                            changed = 1;
                        } else if (k1 - k2 <= 4ULL) {
                            uint64_t mask = (0xFFFFULL << k1) & 0xFFFFULL;
                            IrInst *mc = insert_const_before(f, b, inst, inst->type, mask);
                            IrInst *am = ir_inst_create(f, IR_AND, inst->type, AS_NONE);
                            IrInst *shc;

                            am->ops[0] = x;
                            am->ops[1] = mc->result;
                            am->op_count = 2u;
                            ir_block_insert_before(b, inst, am);
                            f->values[am->result].def_block = b->id;
                            shc = insert_const_before(f, b, inst, inst->type, k1 - k2);
                            inst->op = IR_LSHR;
                            inst->ops[0] = am->result;
                            inst->ops[1] = shc->result;
                            changed = 1;
                        }
                    }
                }

                break;
            case IR_LSHR:
            case IR_ASHR:
                if (has_c1 && (c1 & tmask) == 0ULL) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (inst->op == IR_LSHR && ir_type_bytes(inst->type) == 2u &&
                           has_c1 && (c1 & tmask) == 8ULL) {
                    const IrValue *lv = &f->values[inst->ops[0]];

                    // Fold single-use (load16(near_ptr) >> 8) into direct M8 high-byte load at ptr+1
                    // Skip AS_DP scalars so ir_early_exit and lda z:dp; xba stay fast
                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_LOAD &&
                        lv->def_block == b->id && lv->use_count == 1u &&
                        ir_type_bytes(lv->type) == 2u &&
                        (lv->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0 &&
                        f->values[lv->def_inst->ops[0]].type == IR_PTR16 &&
                        f->values[lv->def_inst->ops[0]].addr_space != AS_DP) {
                        IrInst *ld = lv->def_inst;
                        IrInst *p1 = ir_inst_create(f, IR_PTR_ADD, IR_PTR16,
                                                    f->values[ld->ops[0]].addr_space);
                        IrInst *b8;
                        IrInst *zx;

                        p1->ops[0] = ld->ops[0];
                        p1->op_count = 1u;
                        p1->u.ptr_add.imm_offset = 1;
                        p1->u.ptr_add.scale = 1u;
                        p1->u.ptr_add.flags = IR_MEM_NOWRAP;
                        ir_block_insert_before(b, ld, p1);
                        f->values[p1->result].def_block = b->id;

                        b8 = ir_inst_create(f, IR_LOAD, IR_U8, AS_NONE);
                        b8->ops[0] = p1->result;
                        b8->op_count = 1u;
                        b8->u.mem.access_bytes = 1u;
                        b8->u.mem.flags = ld->u.mem.flags;
                        ir_block_insert_before(b, ld, b8);
                        f->values[b8->result].def_block = b->id;

                        zx = ir_inst_create(f, IR_ZEXT, inst->type, AS_NONE);
                        zx->ops[0] = b8->result;
                        zx->op_count = 1u;
                        ir_block_insert_before(b, ld, zx);
                        f->values[zx->result].def_block = b->id;

                        ir_func_replace_all_uses(f, inst->result, zx->result);
                        changed = 1;
                    }
                }

                break;
            case IR_BOOL: {
                const IrValue *sv = &f->values[inst->ops[0]];

                if (sv->type == IR_I1) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_SEXT &&
                           ir_type_is_int(f->values[sv->def_inst->ops[0]].type)) {
                    // Extending the sign cannot change whether an integer is zero
                    inst->ops[0] = sv->def_inst->ops[0];
                    changed = 1;
                } else if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_ZEXT &&
                           (sv->use_count == 1u || sv->def_inst != inst->prev) && sv->def_inst->op_count == 1u &&
                           ir_type_is_int(f->values[sv->def_inst->ops[0]].type)) {
                    // bool(zext(x)) -> bool(x) (or x directly if x is i1), unless x is trunc(i16->u8)
                    IrValId inner = sv->def_inst->ops[0];
                    const IrValue *iv = &f->values[inner];

                    if (iv->type == IR_I1) {
                        ir_func_replace_all_uses(f, inst->result, inner);
                        changed = 1;
                    } else if (!(!iv->is_param && iv->def_inst && iv->def_inst->op == IR_TRUNC &&
                                 ir_type_bits(iv->type) == 8u &&
                                 ir_type_bits(f->values[iv->def_inst->ops[0]].type) == 16u)) {
                        inst->ops[0] = inner;
                        changed = 1;
                    }
                } else if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_TRUNC &&
                           sv->def_inst->op_count == 1u && ir_type_bits(sv->type) == 8u &&
                           ir_type_bits(f->values[sv->def_inst->ops[0]].type) == 16u) {
                    // bool(trunc(x16 -> u8)) -> bool(and(x16, 0x00FF)) so GVN merges with zext(trunc)
                    IrValId x16 = sv->def_inst->ops[0];
                    IrType xt = f->values[x16].type;
                    IrInst *mask_c = ir_inst_create(f, IR_CONST, xt, AS_NONE);
                    IrInst *and_i = ir_inst_create(f, IR_AND, xt, AS_NONE);

                    mask_c->u.imm.u64 = 0xFFULL;
                    ir_block_insert_before(b, inst, mask_c);
                    f->values[mask_c->result].def_block = b->id;
                    and_i->op_count = 2u;
                    and_i->ops[0] = x16;
                    and_i->ops[1] = mask_c->result;
                    ir_block_insert_before(b, inst, and_i);
                    f->values[and_i->result].def_block = b->id;
                    inst->ops[0] = and_i->result;
                    changed = 1;
                }

                break;
            }
            case IR_ZEXT: {
                const IrValue *sv = &f->values[inst->ops[0]];

                if (widen_tested_load(f, b, inst)) {
                    changed = 1;
                } else if (sv->type == inst->type) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_TRUNC &&
                           sv->def_inst->op_count == 1u && ir_type_bits(sv->type) == 8u &&
                           ir_type_bits(inst->type) == 16u &&
                           f->values[sv->def_inst->ops[0]].type == inst->type) {
                    // zext(trunc(x16 -> u8) -> i16/u16) -> and(x16, 0x00FF) to avoid M8/M16 switches
                    IrValId input = sv->def_inst->ops[0];
                    IrInst *mask_c = ir_inst_create(f, IR_CONST, inst->type, AS_NONE);

                    mask_c->u.imm.u64 = 0xFFULL;
                    ir_block_insert_before(b, inst, mask_c);
                    f->values[mask_c->result].def_block = b->id;
                    inst->op = IR_AND;
                    inst->op_count = 2u;
                    inst->ops[0] = input;
                    inst->ops[1] = mask_c->result;
                    changed = 1;
                } else if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_ZEXT &&
                           sv->def_inst->op_count == 1u &&
                           ir_type_bits(f->values[sv->def_inst->ops[0]].type) <=
                               ir_type_bits(sv->type) &&
                           ir_type_bits(sv->type) <= ir_type_bits(inst->type)) {
                    // zext(zext(x)) -> zext(x)
                    inst->ops[0] = sv->def_inst->ops[0];
                    changed = 1;
                }

                break;
            }
            case IR_TRUNC: {
                const IrValue *sv = &f->values[inst->ops[0]];
                const IrInst *add = sv->def_inst;
                uint64_t delta;

                IrValId offset = far_distance_low_word(f, inst);
                uint64_t mask;

                if (offset != IR_VAL_NONE) {
                    inst->ops[0] = offset;

                    if (ir_type_bits(f->values[offset].type) == 16u) {
                        inst->op = IR_ZEXT;
                    }

                    changed = 1;
                } else if (sv->type == inst->type) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    changed = 1;
                } else if (!sv->is_param && add && add->op == IR_AND && ir_type_is_int(inst->type) &&
                           is_const_val(f, add->ops[1], &mask) &&
                           (mask & type_mask_u64(inst->type)) == type_mask_u64(inst->type)) {
                    // A mask that keeps every bit the trunc keeps does nothing
                    inst->ops[0] = add->ops[0];
                    changed = 1;
                } else if (narrow_wide_byte_extract(f, b, inst)) {
                    changed = 1;
                } else if (!sv->is_param && sv->def_inst &&
                           (sv->def_inst->op == IR_ZEXT || sv->def_inst->op == IR_SEXT) &&
                           ir_type_is_int(f->values[sv->def_inst->ops[0]].type) &&
                           ir_type_bits(f->values[sv->def_inst->ops[0]].type) >=
                               ir_type_bits(inst->type)) {
                    if (f->values[sv->def_inst->ops[0]].type == inst->type) {
                        ir_func_replace_all_uses(f, inst->result, sv->def_inst->ops[0]);
                    } else {
                        inst->ops[0] = sv->def_inst->ops[0];
                    }

                    changed = 1;
                } else if (ir_type_bits(inst->type) == 16u && ir_type_bits(sv->type) == 32u &&
                           ir_type_is_int(inst->type) && sv->use_count == 1u &&
                           add && add->op == IR_ADD && is_const_val(f, add->ops[1], &delta)) {
                    IrInst *low = ir_inst_create(f, IR_TRUNC, inst->type, AS_NONE);

                    low->ops[0] = add->ops[0];
                    low->op_count = 1u;
                    ir_block_insert_before(b, inst, low);
                    f->values[low->result].def_block = b->id;
                    inst->ops[0] = low->result;
                    inst->ops[1] = insert_const_before(f, b, inst, inst->type, delta & 0xFFFFu)->result;
                    inst->op = IR_ADD;
                    inst->op_count = 2u;
                    changed = 1;
                } else if (reduce_strength && sv->def_inst &&
                           ((inst->type == IR_I8 && sv->def_inst->op == IR_ASHR) ||
                            (inst->type == IR_U8 && sv->def_inst->op == IR_LSHR)) &&
                           f->values[inst->result].use_count == 1u &&
                           next && next->op == IR_STORE && next->u.mem.access_bytes == 1u &&
                           next->ops[1] == inst->result) {
                    const IrInst *shift = sv->def_inst;
                    const IrInst *load = promoted_near_byte_load(f, shift->ops[0]);
                    uint64_t count;

                    if (load && load->type == inst->type && load->ops[0] == next->ops[0] &&
                        is_const_val(f, shift->ops[1], &count) && count == 1u) {
                        // The incoming bit is the same before and after promotion
                        inst->op = shift->op;
                        inst->op_count = 2u;
                        inst->ops[0] = load->result;
                        inst->ops[1] = shift->ops[1];
                        changed = 1;
                    }
                } else if (inst->type == IR_U8 && sv->def_inst && byte_arithmetic(sv->def_inst->op)) {
                    IrValId result;

                    if (extract_u8_operand(f, b, inst, inst->ops[0], 2u, &result)) {
                        ir_func_replace_all_uses(f, inst->result, result);
                        changed = 1;
                    }
                }

                break;
            }
            case IR_LOAD: {
                // Strip near_to_far wrapper directly inside loads of known near pointers
                const IrValue *pv = &f->values[inst->ops[0]];

                if (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_NEAR_TO_FAR &&
                    pv->def_inst->op_count == 1u) {
                    IrValId near_p = pv->def_inst->ops[0];
                    IrAddrSpace nas = f->values[near_p].addr_space;

                    if (f->values[near_p].type == IR_PTR16 && is_near_space(nas)) {
                        inst->ops[0] = near_p;
                        changed = 1;
                    }
                }

                break;
            }
            case IR_STORE: {
                // Strip near_to_far wrapper directly inside stores to known near pointers
                const IrValue *pv = &f->values[inst->ops[0]];
                const IrInst *load = f->values[inst->ops[1]].def_inst;

                if (reduce_strength && load && load->op == IR_LOAD &&
                    load->ops[0] == inst->ops[0] && load->u.mem.access_bytes != 0u &&
                    load->u.mem.access_bytes == inst->u.mem.access_bytes &&
                    !((load->u.mem.flags | inst->u.mem.flags) & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    const IrInst *scan = inst->prev;

                    while (scan && (scan->op == IR_CONST || scan->op == IR_NOP)) {
                        scan = scan->prev;
                    }

                    if (scan == load) {
                        ir_block_remove(b, inst);
                        changed = 1;
                        break;
                    }
                }

                if (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_NEAR_TO_FAR &&
                    pv->def_inst->op_count == 1u) {
                    IrValId near_p = pv->def_inst->ops[0];
                    IrAddrSpace nas = f->values[near_p].addr_space;

                    if (f->values[near_p].type == IR_PTR16 && is_near_space(nas)) {
                        inst->ops[0] = near_p;
                        changed = 1;
                    }
                }

                break;
            }
            case IR_PTR_ADD: {
                // Fold constant index into imm_offset
                if (inst->op_count == 2u && has_c1) {
                    IrType idx_t = f->values[inst->ops[1]].type;
                    int64_t idx_s = (ir_type_is_signed(idx_t) && ir_type_bits(idx_t) == 16u)
                                        ? (int64_t)(int16_t)(c1 & 0xFFFFu)
                                        : (int64_t)(c1 & type_mask_u64(idx_t));
                    int64_t delta = idx_s * (int64_t)inst->u.ptr_add.scale;
                    int64_t total = (int64_t)inst->u.ptr_add.imm_offset + delta;

                    if (total >= -32768 && total <= 65535) {
                        inst->op_count = 1u;
                        inst->u.ptr_add.imm_offset = (int32_t)total;
                        inst->u.ptr_add.scale = 1u;
                        changed = 1;
                    }
                }

                // Fold a bounded unsigned subscript bias into a ROM operand
                if (inst->op_count == 2u && inst->type == IR_PTR24 && inst->addr_space == AS_ROM &&
                    inst->u.ptr_add.scale && !(inst->u.ptr_add.flags & IR_MEM_INDEX_WRAP)) {
                    const IrInst *base = f->values[inst->ops[0]].def_inst;
                    const IrInst *extend = f->values[inst->ops[1]].def_inst;
                    const IrInst *add = extend && extend->op == IR_ZEXT && extend->op_count == 1u
                        ? f->values[extend->ops[0]].def_inst : NULL;
                    uint64_t bias;

                    if (base && base->op == IR_SYM_ADDR && base->u.sym.sym && base->u.sym.sym->type.array &&
                        add && add->op == IR_ADD && add->type == IR_U16 && add->op_count == 2u &&
                        is_const_val(f, add->ops[1], &bias) && bias > 0 && bias <= UINT16_MAX) {
                        const IrValue *index = &f->values[add->ops[0]];
                        uint32_t scale = inst->u.ptr_add.scale;
                        int64_t offset = (int64_t)inst->u.ptr_add.imm_offset + (int64_t)bias * scale;
                        uint64_t index_max = index->known.valid ? index->known.umax : UINT16_MAX;

                        // A plain base[index] that always runs alongside keeps index inside the object
                        if (index->type == IR_U16 && offset >= 0 && offset <= INT16_MAX &&
                            (index_max + bias > UINT16_MAX || index_max * scale > UINT16_MAX)) {
                            SubscriptBound bound = { inst->ops[0], add->ops[0], scale,
                                                     symbol_object_bytes(f, parser, inst->ops[0]), 0u };

                            if (bound.object_bytes && find_subscript_bound(f, inst, &bound) &&
                                bound.max_offset / scale < index_max) {
                                index_max = bound.max_offset / scale;
                            }
                        }

                        if (index->type == IR_U16 &&
                            index_max + bias <= UINT16_MAX &&
                            index_max * scale <= UINT16_MAX &&
                            offset >= 0 && offset <= INT16_MAX) {
                            inst->ops[1] = add->ops[0];
                            inst->u.ptr_add.imm_offset = (int32_t)offset;
                            changed = 1;
                        }
                    }
                }

                if (reduce_strength && (!parser || !parser->no_indexed_operands) &&
                    inst->op_count == 2u && (inst->type == IR_PTR16 || inst->addr_space == AS_ROM) &&
                    inst->u.ptr_add.scale == 2u && !(inst->u.ptr_add.flags & IR_MEM_INDEX_WRAP) &&
                    fold_word_index(f, b, inst)) {
                    changed = 1;
                }

                // Fold near 16-bit index casts, add/sub constants, and shift/mul scales into ptr_add
                if (inst->op_count == 2u && inst->type == IR_PTR16) {
                    int fold_step;

                    for (fold_step = 0; fold_step < 4; ++fold_step) {
                        IrValId cur_idx = inst->ops[1];
                        const IrValue *iv = &f->values[cur_idx];
                        int step_changed = 0;

                        // Peel same-width 16-bit integer zext/sext/trunc casts (e.g. u16 -> i16)
                        if (!iv->is_param && iv->def_inst &&
                            (iv->def_inst->op == IR_ZEXT || iv->def_inst->op == IR_SEXT ||
                             iv->def_inst->op == IR_TRUNC) &&
                            iv->def_inst->op_count == 1u &&
                            ir_type_bytes(iv->type) == 2u &&
                            ir_type_bytes(f->values[iv->def_inst->ops[0]].type) == 2u) {
                            inst->ops[1] = iv->def_inst->ops[0];
                            changed = 1;
                            continue;
                        }

                        if (!iv->is_param && iv->def_inst && ir_type_bytes(iv->type) == 2u) {
                            const IrInst *id = iv->def_inst;
                            uint64_t ic0 = 0;
                            uint64_t ic1 = 0;

                            if ((id->op == IR_ADD || id->op == IR_SUB) && id->op_count == 2u) {
                                IrValId index = id->ops[0];
                                int32_t delta;
                                int64_t total;
                                const IrKnown *range;
                                uint32_t scale = inst->u.ptr_add.scale;
                                const IrInst *base = f->values[inst->ops[0]].def_inst;
                                int nowrap;
                                int wrapped_symbol;

                                if (is_const_val(f, id->ops[1], &ic1)) {
                                    delta = (int16_t)ic1;

                                    if (id->op == IR_SUB) {
                                        delta = -delta;
                                    }
                                } else if (id->op == IR_ADD && is_const_val(f, id->ops[0], &ic0)) {
                                    index = id->ops[1];
                                    delta = (int16_t)ic0;
                                } else {
                                    break;
                                }

                                // Preserve subscript wrap before an indexed access can carry into the next bank
                                range = &f->values[index].known;
                                total = (int64_t)inst->u.ptr_add.imm_offset + (int64_t)delta * scale;

                                nowrap = range->valid && (int64_t)range->umin + delta >= 0 &&
                                    ((int64_t)range->umax + delta) * scale <= UINT16_MAX &&
                                    (uint64_t)range->umax * scale <= UINT16_MAX;
                                wrapped_symbol = iv->use_count == 1u && base && base->op == IR_SYM_ADDR &&
                                    base->addr_space == AS_NEAR && !base->u.sym.is_func_adapter;

                                if ((nowrap || wrapped_symbol) && total >= INT16_MIN && total <= INT16_MAX) {
                                    if (!nowrap) {
                                        inst->u.ptr_add.flags &= ~IR_MEM_NOWRAP;
                                        inst->u.ptr_add.flags |= IR_MEM_INDEX_WRAP;
                                    }

                                    inst->ops[1] = index;
                                    inst->u.ptr_add.imm_offset = (int32_t)total;
                                    changed = 1;
                                    step_changed = 1;
                                }
                            } else if (id->op == IR_SHL && id->op_count == 2u &&
                                       is_const_val(f, id->ops[1], &ic1) &&
                                       ic1 >= 1u && ic1 <= 8u) {
                                uint64_t ns = (uint64_t)inst->u.ptr_add.scale << ic1;

                                if (ns <= 256u) {
                                    inst->ops[1] = id->ops[0];
                                    inst->u.ptr_add.scale = (uint32_t)ns;
                                    changed = 1;
                                    step_changed = 1;
                                }
                            } else if (id->op == IR_MUL && id->op_count == 2u &&
                                       is_const_val(f, id->ops[1], &ic1) &&
                                       ic1 >= 2u && ic1 <= 256u) {
                                uint64_t ns = (uint64_t)inst->u.ptr_add.scale * ic1;

                                if (ns <= 256u) {
                                    inst->ops[1] = id->ops[0];
                                    inst->u.ptr_add.scale = (uint32_t)ns;
                                    changed = 1;
                                    step_changed = 1;
                                }
                            }
                        }

                        if (!step_changed) {
                            break;
                        }
                    }
                }

                // A plain base[i] that always runs alongside base[i + k] leaves i * scale inside the
                // object, so the displacement cannot carry past the bank of an access that lands there
                if (inst->op_count == 2u && inst->type == IR_PTR16 &&
                    (inst->u.ptr_add.flags & IR_MEM_INDEX_WRAP) && inst->u.ptr_add.imm_offset > 0 &&
                    ir_type_bytes(f->values[inst->ops[1]].type) <= 2u) {
                    const IrInst *base = f->values[inst->ops[0]].def_inst;
                    SubscriptBound bound = { inst->ops[0], inst->ops[1], inst->u.ptr_add.scale,
                                             symbol_object_bytes(f, parser, inst->ops[0]), 0u };

                    if (base && base->op == IR_SYM_ADDR && base->addr_space == AS_NEAR &&
                        base->u.sym.offset == 0 && bound.object_bytes &&
                        find_subscript_bound(f, inst, &bound) &&
                        bound.max_offset + (uint64_t)inst->u.ptr_add.imm_offset <= UINT16_MAX &&
                        only_addresses_memory(f, inst->result)) {
                        inst->u.ptr_add.flags &= ~IR_MEM_INDEX_WRAP;
                        changed = 1;
                    }
                }

                if (inst->op_count == 1u) {
                    const IrValue *bv = &f->values[inst->ops[0]];

                    if (inst->u.ptr_add.imm_offset == 0 && bv->type == inst->type) {
                        replace_current_uses(f, inst, inst->ops[0]);
                        changed = 1;
                    } else if (inst->type == IR_PTR16 && bv->def_inst &&
                               bv->def_inst->op == IR_PTR_ADD && bv->def_inst->op_count == 2u &&
                               bv->use_count == 1u && !(inst->u.ptr_add.flags & IR_MEM_NOWRAP)) {
                        const IrInst *indexed = bv->def_inst;
                        const IrInst *base = f->values[indexed->ops[0]].def_inst;

                        // Fold the field into the linker's low word, keeping the runtime addition 16-bit
                        if (base && base->op == IR_SYM_ADDR && !base->u.sym.is_func_adapter) {
                            uint32_t delta = (uint32_t)inst->u.ptr_add.imm_offset +
                                             (uint32_t)indexed->u.ptr_add.imm_offset;

                            inst->op_count = 2u;
                            inst->ops[0] = indexed->ops[0];
                            inst->ops[1] = indexed->ops[1];
                            inst->u.ptr_add.scale = indexed->u.ptr_add.scale;
                            inst->u.ptr_add.imm_offset = (int16_t)(uint16_t)delta;
                            // Either side's wrapping index sum still wraps the merged address
                            inst->u.ptr_add.flags = (inst->u.ptr_add.flags & indexed->u.ptr_add.flags) |
                                                    ((inst->u.ptr_add.flags | indexed->u.ptr_add.flags) &
                                                     IR_MEM_INDEX_WRAP);
                            changed = 1;
                        }
                    } else if (!bv->is_param && bv->def_inst &&
                               bv->def_inst->op == IR_PTR_ADD &&
                               bv->def_inst->op_count == 1u &&
                               bv->def_inst->type == inst->type &&
                               !(inst->type == IR_PTR16 &&
                                 inst->u.ptr_add.imm_offset > 0 &&
                                 (inst->u.ptr_add.flags & IR_MEM_NOWRAP) &&
                                 !(bv->def_inst->u.ptr_add.flags & IR_MEM_NOWRAP) &&
                                 bv->use_count > 1u && bv->def_block != b->id) &&
                               !(bv->def_inst->u.ptr_add.imm_offset < 0 &&
                                 inst->u.ptr_add.imm_offset >= 0 && bv->use_count >= 2u)) {
                        int64_t total = (int64_t)bv->def_inst->u.ptr_add.imm_offset +
                                        (int64_t)inst->u.ptr_add.imm_offset;

                        if (total >= -32768 && total <= 32767) {
                            inst->ops[0] = bv->def_inst->ops[0];
                            inst->u.ptr_add.imm_offset = (int32_t)total;
                            inst->u.ptr_add.flags = (inst->u.ptr_add.flags & bv->def_inst->u.ptr_add.flags) |
                                                    ((inst->u.ptr_add.flags | bv->def_inst->u.ptr_add.flags) &
                                                     IR_MEM_INDEX_WRAP);
                            changed = 1;
                        }
                    } else if (!bv->is_param && bv->def_inst &&
                               bv->def_inst->op == IR_NEAR_TO_FAR &&
                               inst->type == IR_PTR24 &&
                               inst->u.ptr_add.imm_offset >= -32768 &&
                               inst->u.ptr_add.imm_offset <= 32767) {
                        // Widen after the addition only if both addresses stay in the same bank
                        IrValId near_p = bv->def_inst->ops[0];
                        IrAddrSpace nas = f->values[near_p].addr_space;
                        const IrKnown *range = &f->values[near_p].known;
                        int32_t offset = inst->u.ptr_add.imm_offset;

                        int in_bank = range->valid && range->umin > 0 &&
                                      (int64_t)range->umin + offset > 0 &&
                                      (int64_t)range->umax + offset <= UINT16_MAX;

                        // A pointer into a named near object stays inside it when dereferenced,
                        // so the step cannot cross into another bank
                        if (!in_bank && points_into_named_object(f, near_p) &&
                            only_addresses_memory(f, inst->result)) {
                            in_bank = 1;
                        }

                        // A member of a near object lies inside that object, so it cannot leave
                        // bank $7E either
                        if (!in_bank && offset >= 0 && (inst->u.ptr_add.flags & IR_MEM_NOWRAP) &&
                            only_addresses_memory(f, inst->result)) {
                            in_bank = 1;
                        }

                        if (f->values[near_p].type == IR_PTR16 && is_near_space(nas) && in_bank) {
                            IrInst *np = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, nas);

                            np->ops[0] = near_p;
                            np->op_count = 1u;
                            np->u.ptr_add.imm_offset = inst->u.ptr_add.imm_offset;
                            np->u.ptr_add.scale = 1u;
                            np->u.ptr_add.flags = inst->u.ptr_add.flags;
                            ir_block_insert_before(b, inst, np);
                            f->values[np->result].def_block = b->id;

                            inst->op = IR_NEAR_TO_FAR;
                            inst->ops[0] = np->result;
                            inst->op_count = 1u;
                            changed = 1;
                        }
                    } else if (!bv->is_param && bv->def_inst &&
                               bv->def_inst->op == IR_SYM_ADDR &&
                               !bv->def_inst->u.sym.is_func_adapter &&
                               bv->def_inst->type == inst->type) {
                        // Fold ptr_add(sym_addr @x+o1, +o2) -> sym_addr @x+(o1+o2)
                        int64_t total = (int64_t)bv->def_inst->u.sym.offset +
                                        (int64_t)inst->u.ptr_add.imm_offset;

                        if (total >= 0 && total <= 32767) {
                            inst->op = IR_SYM_ADDR;
                            inst->op_count = 0;
                            inst->addr_space = bv->def_inst->addr_space;
                            inst->u.sym = bv->def_inst->u.sym;
                            inst->u.sym.offset = (int32_t)total;
                            f->values[inst->result].addr_space = inst->addr_space;
                            changed = 1;
                        }
                    } else if (!bv->is_param && bv->def_inst &&
                               bv->def_inst->op == IR_SLOT_ADDR &&
                               inst->type == IR_PTR16) {
                        // Fold ptr_add(slot_addr $s+o1, +o2) -> slot_addr $s+(o1+o2)
                        int64_t total = (int64_t)bv->def_inst->u.slot.offset +
                                        (int64_t)inst->u.ptr_add.imm_offset;

                        if (total >= 0 && total <= 32767) {
                            inst->op = IR_SLOT_ADDR;
                            inst->op_count = 0;
                            inst->addr_space = AS_STACK;
                            inst->u.slot = bv->def_inst->u.slot;
                            inst->u.slot.offset = (int32_t)total;
                            f->values[inst->result].addr_space = AS_STACK;
                            changed = 1;
                        }
                    }
                }

                break;
            }
            case IR_CMP: {
                IrType type = f->values[inst->ops[0]].type;
                int cmp_done = 0;
                int ordered_constant = has_c0 &&
                    ((type == IR_F32 && (c0 & 0x7FFFFFFFULL) <= 0x7F800000ULL) ||
                     (type == IR_F64 && (c0 & 0x7FFFFFFFFFFFFFFFULL) <= 0x7FF0000000000000ULL));

                // Test the whole word when its low byte is also needed
                if (has_c1 && c1 == 0 && (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)) {
                    const IrInst *shift = f->values[inst->ops[0]].def_inst;
                    uint64_t amount;

                    if (shift && shift->op == IR_LSHR && ir_type_bytes(shift->type) == 2u &&
                        is_const_val(f, shift->ops[1], &amount) && amount == 8u &&
                        f->values[shift->ops[0]].use_count > 1u) {
                        IrValId word = shift->ops[0];
                        IrInst *limit = insert_const_before(f, b, inst, f->values[word].type, 256u);

                        inst->ops[0] = word;
                        inst->ops[1] = limit->result;
                        inst->u.cmp.pred = inst->u.cmp.pred == IR_CMP_EQ ? IR_CMP_ULT : IR_CMP_UGE;
                        changed = 1;
                        break;
                    }
                }

                if (fold_near_address_equality(f, inst) || fold_scaled_near_equality(f, b, inst) ||
                    narrow_extended_equality(f, b, inst) || fold_masked_self_equality(f, b, inst) ||
                    compare_word_high_bytes(f, b, inst) ||
                    (has_c1 && fold_adjusted_equality(f, b, inst, c1))) {
                    changed = 1;
                    break;
                }

                if (inst->ops[0] == inst->ops[1] &&
                    (ir_type_is_int(type) || ordered_constant)) {
                    int is_true = (inst->u.cmp.pred == IR_CMP_EQ ||
                                   inst->u.cmp.pred == IR_CMP_ULE ||
                                   inst->u.cmp.pred == IR_CMP_UGE ||
                                   inst->u.cmp.pred == IR_CMP_SLE ||
                                   inst->u.cmp.pred == IR_CMP_SGE);
                    IrInst *c = insert_const_before(f, b, inst, IR_I1, is_true ? 1ULL : 0ULL);

                    ir_func_replace_all_uses(f, inst->result, c->result);
                    changed = 1;
                    cmp_done = 1;
                }

                if (!cmp_done && has_c1 &&
                    (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)) {
                    // Single-bit test: (x & bit) == bit -> (x & bit) != 0 (enables BIT #bit)
                    const IrValue *lv = &f->values[inst->ops[0]];
                    uint64_t mask = 0;

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_AND &&
                        is_const_val(f, lv->def_inst->ops[1], &mask)) {
                        uint64_t m = mask & type_mask_u64(lv->type);
                        uint64_t k = c1 & type_mask_u64(lv->type);

                        if (m != 0ULL && (m & (m - 1ULL)) == 0ULL && k == m) {
                            IrInst *z = insert_const_before(f, b, inst, lv->type, 0ULL);

                            inst->ops[1] = z->result;
                            inst->u.cmp.pred = (inst->u.cmp.pred == IR_CMP_EQ)
                                                   ? IR_CMP_NE
                                                   : IR_CMP_EQ;
                            changed = 1;
                            cmp_done = 1;
                        }
                    }
                }

                if (!cmp_done && has_c1 &&
                    (c1 & type_mask_u64(f->values[inst->ops[0]].type)) == 0ULL &&
                    (inst->u.cmp.pred == IR_CMP_NE || inst->u.cmp.pred == IR_CMP_EQ)) {
                    // Simplify cmp.ne/eq (zext u8/i1), 0 -> bool(inner) / xor(bool(inner), 1)
                    const IrValue *lv = &f->values[inst->ops[0]];

                    if (!lv->is_param && lv->def_inst && lv->def_inst->op == IR_ZEXT &&
                        lv->def_inst->op_count == 1u) {
                        IrValId inner = lv->def_inst->ops[0];
                        IrType it = f->values[inner].type;

                        if (it == IR_U8 || it == IR_I1) {
                            IrValId bv;

                            if (it == IR_I1) {
                                bv = inner;
                            } else {
                                IrInst *bi = ir_inst_create(f, IR_BOOL, IR_I1, AS_NONE);

                                bi->ops[0] = inner;
                                bi->op_count = 1u;
                                ir_block_insert_before(b, inst, bi);
                                f->values[bi->result].def_block = b->id;
                                bv = bi->result;
                            }

                            if (inst->u.cmp.pred == IR_CMP_NE) {
                                ir_func_replace_all_uses(f, inst->result, bv);
                            } else {
                                IrInst *one = insert_const_before(f, b, inst, IR_I1, 1ULL);

                                inst->op = IR_XOR;
                                inst->ops[0] = bv;
                                inst->ops[1] = one->result;
                                inst->op_count = 2u;
                            }

                            changed = 1;
                            cmp_done = 1;
                        }
                    }
                }

                // Narrow cmp(u8-range, u8-range) where operands are zext(u8), lshr(u16, 8), or 0..255
                if (!cmp_done && ir_type_bytes(f->values[inst->ops[0]].type) >= 2u) {
                    const IrValue *lv = &f->values[inst->ops[0]];
                    const IrValue *rv = &f->values[inst->ops[1]];
                    uint64_t sh_c = 0;
                    int equality = inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE;
                    int l_zext = zero_extended_byte(f, lv, equality);
                    int r_zext = zero_extended_byte(f, rv, equality);
                    int l_lshr8 = (!l_zext && ir_type_bytes(lv->type) == 2u &&
                                   !lv->is_param && lv->def_inst && lv->def_inst->op == IR_LSHR &&
                                   lv->def_inst->op_count == 2u &&
                                   is_const_val(f, lv->def_inst->ops[1], &sh_c) &&
                                   (sh_c & 0xFFFFULL) == 8ULL);
                    int r_lshr8 = (!r_zext && ir_type_bytes(rv->type) == 2u &&
                                   !rv->is_param && rv->def_inst && rv->def_inst->op == IR_LSHR &&
                                   rv->def_inst->op_count == 2u &&
                                   is_const_val(f, rv->def_inst->ops[1], &sh_c) &&
                                   (sh_c & 0xFFFFULL) == 8ULL);

                    // Shared word results already contain the zero-extended high byte
                    int both_words = l_lshr8 && lv->use_count > 1u && r_lshr8 && rv->use_count > 1u;

                    if (!both_words && (l_zext || l_lshr8) && (r_zext || r_lshr8 || has_c1)) {
                        IrCmpPred up = inst->u.cmp.pred;
                        int can_narrow = 0;
                        IrValId a8 = IR_VAL_NONE;
                        IrValId b8 = IR_VAL_NONE;

                        if (up == IR_CMP_SLT) {
                            up = IR_CMP_ULT;
                        } else if (up == IR_CMP_SLE) {
                            up = IR_CMP_ULE;
                        } else if (up == IR_CMP_SGT) {
                            up = IR_CMP_UGT;
                        } else if (up == IR_CMP_SGE) {
                            up = IR_CMP_UGE;
                        }

                        if (r_zext || r_lshr8) {
                            can_narrow = 1;
                        } else if (l_zext && has_c1 && (c1 & type_mask_u64(lv->type)) <= 255ULL) {
                            can_narrow = 1;
                        }

                        if (can_narrow) {
                            if (l_zext) {
                                a8 = lv->def_inst->ops[0];
                            } else {
                                IrInst *tr = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);

                                tr->ops[0] = inst->ops[0];
                                tr->op_count = 1u;
                                ir_block_insert_before(b, inst, tr);
                                f->values[tr->result].def_block = b->id;
                                a8 = tr->result;
                            }

                            if (r_zext) {
                                // Inserting a left truncation can grow the value table
                                b8 = f->values[inst->ops[1]].def_inst->ops[0];
                            } else if (r_lshr8) {
                                IrInst *tr = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);

                                tr->ops[0] = inst->ops[1];
                                tr->op_count = 1u;
                                ir_block_insert_before(b, inst, tr);
                                f->values[tr->result].def_block = b->id;
                                b8 = tr->result;
                            } else {
                                IrInst *c8 = insert_const_before(f, b, inst, IR_U8,
                                                                 c1 & type_mask_u64(lv->type));

                                b8 = c8->result;
                            }

                            inst->ops[0] = a8;
                            inst->ops[1] = b8;
                            inst->u.cmp.pred = up;
                            changed = 1;
                            cmp_done = 1;
                        }
                    }

                    if (!cmp_done && !lv->is_param && lv->def_inst && lv->def_inst->op == IR_AND &&
                        has_c1) {
                        uint64_t amask = 0;

                        if (is_const_val(f, lv->def_inst->ops[1], &amask) &&
                            (amask & type_mask_u64(lv->type)) == 0xFFULL) {
                            uint64_t masked = c1 & type_mask_u64(lv->type);

                            if (masked <= 255ULL &&
                                (lv->use_count == 1u ||
                                 !(masked == 0ULL &&
                                   (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE)))) {
                                IrCmpPred up = inst->u.cmp.pred;
                                IrInst *tr = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);
                                IrInst *c8;

                                if (up == IR_CMP_SLT) {
                                    up = IR_CMP_ULT;
                                } else if (up == IR_CMP_SLE) {
                                    up = IR_CMP_ULE;
                                } else if (up == IR_CMP_SGT) {
                                    up = IR_CMP_UGT;
                                } else if (up == IR_CMP_SGE) {
                                    up = IR_CMP_UGE;
                                }

                                tr->ops[0] = lv->def_inst->ops[0];
                                tr->op_count = 1u;
                                ir_block_insert_before(b, inst, tr);
                                f->values[tr->result].def_block = b->id;
                                c8 = insert_const_before(f, b, inst, IR_U8, masked);
                                inst->ops[0] = tr->result;
                                inst->ops[1] = c8->result;
                                inst->u.cmp.pred = up;
                                changed = 1;
                            }
                        }
                    }
                }

                break;
            }
            case IR_COND_BR: {
                const IrValue *cv = &f->values[inst->ops[0]];
                uint64_t xc = 0;

                // cond_br (xor x, 1), T, F -> cond_br x, F, T for i1 booleans
                if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_XOR &&
                    cv->type == IR_I1 && is_const_val(f, cv->def_inst->ops[1], &xc) &&
                    (xc & 1ULL) == 1ULL &&
                    f->values[cv->def_inst->ops[0]].type == IR_I1) {
                    IrBlockId tmp_t = inst->u.cond_br.true_target;
                    IrValList tmp_a = inst->u.cond_br.true_args;

                    inst->ops[0] = cv->def_inst->ops[0];
                    inst->u.cond_br.true_target = inst->u.cond_br.false_target;
                    inst->u.cond_br.true_args = inst->u.cond_br.false_args;
                    inst->u.cond_br.false_target = tmp_t;
                    inst->u.cond_br.false_args = tmp_a;
                    changed = 1;
                }

                break;
            }
            default:
                break;
            }

            inst = next;
        }
    }

    return changed;
}

static void copy_vallist(IrFunc *f, IrValList *dst, const IrValList *src)
{
    uint32_t k;

    dst->items = NULL;
    dst->count = 0;
    dst->capacity = 0;

    for (k = 0; k < src->count; ++k) {
        ir_vallist_push(f, dst, src->items[k]);
    }
}

static int vallist_safe_outside_block(const IrFunc *f, const IrValList *list, IrBlockId bid)
{
    uint32_t k;

    for (k = 0; k < list->count; ++k) {
        const IrValue *v = &f->values[list->items[k]];

        if (v->def_block == bid) {
            return 0;
        }
    }

    return 1;
}

static int block_uses_other_j_param(const IrBlock *b, const IrBlock *j, uint32_t skip_idx)
{
    const IrInst *inst;
    uint32_t k;
    uint32_t pi;

    for (inst = b->first; inst; inst = inst->next) {
        for (k = 0; k < inst->op_count; ++k) {
            for (pi = 0; pi < j->param_count; ++pi) {
                if (pi != skip_idx && inst->ops[k] == j->params[pi]) {
                    return 1;
                }
            }
        }

        if (inst->op == IR_CALL) {
            for (k = 0; k < inst->u.call.args.count; ++k) {
                for (pi = 0; pi < j->param_count; ++pi) {
                    if (pi != skip_idx && inst->u.call.args.items[k] == j->params[pi]) {
                        return 1;
                    }
                }
            }

            for (pi = 0; pi < j->param_count; ++pi) {
                if (pi != skip_idx &&
                    (inst->u.call.callee_val == j->params[pi] ||
                     (inst->u.call.has_sret && inst->u.call.sret_ptr == j->params[pi]))) {
                    return 1;
                }
            }
        } else if (inst->op == IR_BR) {
            for (k = 0; k < inst->u.br.args.count; ++k) {
                for (pi = 0; pi < j->param_count; ++pi) {
                    if (pi != skip_idx && inst->u.br.args.items[k] == j->params[pi]) {
                        return 1;
                    }
                }
            }
        } else if (inst->op == IR_COND_BR) {
            for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                for (pi = 0; pi < j->param_count; ++pi) {
                    if (pi != skip_idx && inst->u.cond_br.true_args.items[k] == j->params[pi]) {
                        return 1;
                    }
                }
            }

            for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                for (pi = 0; pi < j->param_count; ++pi) {
                    if (pi != skip_idx && inst->u.cond_br.false_args.items[k] == j->params[pi]) {
                        return 1;
                    }
                }
            }
        }
    }

    return 0;
}

// Return 1 if no block reachable from start_id uses any param of J except skip_idx
static int target_independent_of_other_params(const IrFunc *f, IrBlockId start_id,
                                              const IrBlock *j, uint32_t skip_idx)
{
    uint32_t nb = f->block_count;
    uint8_t *vis = calloc(nb ? nb : 1u, sizeof *vis);
    IrBlockId *q = malloc((nb ? nb : 1u) * sizeof *q);
    uint32_t head = 0;
    uint32_t tail = 0;
    int ok = 1;

    if (!vis || !q) {
        free(vis);
        free(q);
        return 0;
    }

    if (start_id < nb) {
        vis[start_id] = 1;
        q[tail++] = start_id;
    }

    while (head < tail) {
        IrBlockId bid = q[head++];
        const IrBlock *b = f->blocks[bid];
        const IrInst *term;

        if (!b) {
            continue;
        }

        if (block_uses_other_j_param(b, j, skip_idx)) {
            ok = 0;
            break;
        }

        term = b->last;

        if (!term) {
            continue;
        }

        if (term->op == IR_BR) {
            IrBlockId t = term->u.br.target;

            if (t < nb && !vis[t]) {
                vis[t] = 1;
                q[tail++] = t;
            }
        } else if (term->op == IR_COND_BR) {
            IrBlockId t0 = term->u.cond_br.true_target;
            IrBlockId t1 = term->u.cond_br.false_target;

            if (t0 < nb && !vis[t0]) {
                vis[t0] = 1;
                q[tail++] = t0;
            }

            if (t1 < nb && !vis[t1]) {
                vis[t1] = 1;
                q[tail++] = t1;
            }
        } else if (term->op == IR_SWITCH) {
            uint32_t ci;
            IrBlockId dt = term->u.sw.default_target;

            if (dt < nb && !vis[dt]) {
                vis[dt] = 1;
                q[tail++] = dt;
            }

            for (ci = 0; ci < term->u.sw.case_count; ++ci) {
                IrBlockId ct = term->u.sw.cases[ci].target;

                if (ct < nb && !vis[ct]) {
                    vis[ct] = 1;
                    q[tail++] = ct;
                }
            }
        }
    }

    free(vis);
    free(q);
    return ok;
}

// Collapse block parameters on blocks that have exactly one incoming edge
static int collapse_single_pred_params(IrFunc *f)
{
    uint32_t nb = f->block_count;
    uint32_t *edge_cnt = calloc(nb ? nb : 1u, sizeof *edge_cnt);
    IrBlockId *sole_pred = calloc(nb ? nb : 1u, sizeof *sole_pred);
    uint32_t bi;
    int changed = 0;

    if (!edge_cnt || !sole_pred) {
        free(edge_cnt);
        free(sole_pred);
        return 0;
    }

    for (bi = 0; bi < nb; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *term;

        if (!b || !b->last) {
            continue;
        }

        term = b->last;

        if (term->op == IR_BR) {
            IrBlockId t = term->u.br.target;

            if (t < nb) {
                ++edge_cnt[t];
                sole_pred[t] = b->id;
            }
        } else if (term->op == IR_COND_BR) {
            IrBlockId t0 = term->u.cond_br.true_target;
            IrBlockId t1 = term->u.cond_br.false_target;

            if (t0 < nb) {
                ++edge_cnt[t0];
                sole_pred[t0] = b->id;
            }

            if (t1 < nb) {
                ++edge_cnt[t1];
                sole_pred[t1] = b->id;
            }
        } else if (term->op == IR_SWITCH) {
            uint32_t ci;

            if (term->u.sw.default_target < nb) {
                edge_cnt[term->u.sw.default_target] += 2u;
            }

            for (ci = 0; ci < term->u.sw.case_count; ++ci) {
                if (term->u.sw.cases[ci].target < nb) {
                    edge_cnt[term->u.sw.cases[ci].target] += 2u;
                }
            }
        }
    }

    for (bi = 1; bi < nb; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrBlock *pb;
        IrInst *term;
        IrValList *alist = NULL;
        uint32_t k;

        if (!b || b->param_count == 0 || edge_cnt[bi] != 1u) {
            continue;
        }

        pb = f->blocks[sole_pred[bi]];

        if (!pb || pb->id == b->id || !pb->last) {
            continue;
        }

        term = pb->last;

        if (term->op == IR_BR && term->u.br.target == b->id) {
            alist = &term->u.br.args;
        } else if (term->op == IR_COND_BR && term->u.cond_br.true_target == b->id) {
            alist = &term->u.cond_br.true_args;
        } else if (term->op == IR_COND_BR && term->u.cond_br.false_target == b->id) {
            alist = &term->u.cond_br.false_args;
        }

        if (!alist || alist->count != b->param_count) {
            continue;
        }

        for (k = 0; k < b->param_count; ++k) {
            ir_func_replace_all_uses(f, b->params[k], alist->items[k]);
        }

        b->param_count = 0;
        alist->count = 0;
        changed = 1;
    }

    free(edge_cnt);
    free(sole_pred);
    return changed;
}

// A block with one entry inherits the outcome of its predecessor's branch
static int incoming_branch_truth(const IrFunc *f, const IrBlock *block, IrValId condition)
{
    const IrInst *guard;

    if (block->id == 0 || block->pred_count != 1u || f->values[condition].def_block == block->id) {
        return -1;
    }

    guard = f->blocks[block->preds[0]]->last;

    if (!guard || guard->op != IR_COND_BR || guard->ops[0] != condition ||
        guard->u.cond_br.true_target == guard->u.cond_br.false_target) {
        return -1;
    }

    return guard->u.cond_br.true_target == block->id;
}

// Jump-thread short-circuit join blocks: J(p, ...) { [bool/cmp0 p]; cond_br ..., T, F }
static int thread_phi_cond_br(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    if (collapse_single_pred_params(f)) {
        changed = 1;
    }

    ir_func_recompute_uses(f);

    // Inline empty 0-param cond_br blocks into unconditional IR_BR predecessors (enables cmp->br fusion)
    for (bi = 1; bi < f->block_count; ++bi) {
        IrBlock *j = f->blocks[bi];
        IrInst *cbr;
        IrInst *cur;
        int empty = 1;
        uint32_t pi;

        if (!j || j->param_count != 0u || !j->last || j->last->op != IR_COND_BR) {
            continue;
        }

        cbr = j->last;

        if (cbr->u.cond_br.true_target == j->id || cbr->u.cond_br.false_target == j->id) {
            continue;
        }

        if (f->values[cbr->ops[0]].def_block == j->id) {
            continue;
        }

        if (!vallist_safe_outside_block(f, &cbr->u.cond_br.true_args, j->id) ||
            !vallist_safe_outside_block(f, &cbr->u.cond_br.false_args, j->id)) {
            continue;
        }

        for (cur = j->first; cur != cbr; cur = cur->next) {
            if (cur->op != IR_CONST || f->values[cur->result].use_count != 0u) {
                empty = 0;
                break;
            }
        }

        if (!empty) {
            continue;
        }

        for (pi = 0; pi < f->block_count; ++pi) {
            IrBlock *pb = f->blocks[pi];

            // Skip a second test whose outcome is already known on this edge
            if (pb && pb != j && pb->last && pb->last->op == IR_COND_BR &&
                (pb->last->u.cond_br.true_target == j->id || pb->last->u.cond_br.false_target == j->id)) {
                IrInst *edge = pb->last;
                int same = edge->ops[0] == cbr->ops[0];
                int inherited = -1;

                // Earlier rewrites can change the number of entries into this block
                if (!same && !changed && f->cfg_valid) {
                    inherited = incoming_branch_truth(f, pb, cbr->ops[0]);
                }

                if (same || inherited >= 0) {
                    for (int on_true = 0; on_true <= 1; ++on_true) {
                        IrBlockId *target = on_true ? &edge->u.cond_br.true_target : &edge->u.cond_br.false_target;
                        IrValList *args = on_true ? &edge->u.cond_br.true_args : &edge->u.cond_br.false_args;
                        int truth = same ? on_true : inherited;

                        if (*target == j->id && args->count == 0u) {
                            *target = truth ? cbr->u.cond_br.true_target : cbr->u.cond_br.false_target;
                            copy_vallist(f, args, truth ? &cbr->u.cond_br.true_args : &cbr->u.cond_br.false_args);
                            changed = 1;
                        }
                    }
                }
            }

            if (!pb || pb->id == j->id || !pb->last || pb->last->op != IR_BR ||
                pb->last->u.br.target != j->id || pb->last->u.br.args.count != 0u) {
                continue;
            }

            pb->last->op = IR_COND_BR;
            pb->last->ops[0] = cbr->ops[0];
            pb->last->op_count = 1u;
            pb->last->u.cond_br.true_target = cbr->u.cond_br.true_target;
            pb->last->u.cond_br.false_target = cbr->u.cond_br.false_target;
            copy_vallist(f, &pb->last->u.cond_br.true_args, &cbr->u.cond_br.true_args);
            copy_vallist(f, &pb->last->u.cond_br.false_args, &cbr->u.cond_br.false_args);
            changed = 1;
        }
    }

    for (bi = 1; bi < f->block_count; ++bi) {
        IrBlock *j = f->blocks[bi];
        IrValId p = IR_VAL_NONE;
        uint32_t p_idx = 0;
        IrInst *cbr;
        IrInst *cur;
        int invert = 0;
        int valid = 1;
        IrBlockId t_id;
        IrBlockId f_id;
        uint32_t pi;

        if (!j || j->param_count == 0u || !j->last || j->last->op != IR_COND_BR) {
            continue;
        }

        cbr = j->last;
        t_id = cbr->u.cond_br.true_target;
        f_id = cbr->u.cond_br.false_target;

        if (t_id == j->id || f_id == j->id) {
            continue;
        }

        if (!vallist_safe_outside_block(f, &cbr->u.cond_br.true_args, j->id) ||
            !vallist_safe_outside_block(f, &cbr->u.cond_br.false_args, j->id)) {
            continue;
        }

        // Find which block param drives cbr (directly or via bool/cmp0)
        {
            IrValId cand = cbr->ops[0];
            const IrValue *cv = &f->values[cand];
            uint32_t k;

            for (k = 0; k < j->param_count; ++k) {
                if (j->params[k] == cand) {
                    p = cand;
                    p_idx = k;
                    break;
                }
            }

            if (p == IR_VAL_NONE && !cv->is_param && cv->def_inst &&
                cv->def_block == j->id && cv->use_count == 1u &&
                (cv->def_inst->op == IR_BOOL ||
                 (cv->def_inst->op == IR_CMP &&
                  (cv->def_inst->u.cmp.pred == IR_CMP_NE ||
                   cv->def_inst->u.cmp.pred == IR_CMP_EQ)))) {
                for (k = 0; k < j->param_count; ++k) {
                    if (j->params[k] == cv->def_inst->ops[0]) {
                        p = j->params[k];
                        p_idx = k;
                        break;
                    }
                }
            }
        }

        if (p == IR_VAL_NONE || f->values[p].use_count != 1u) {
            continue;
        }

        // Verify J contains only optional zero-const + bool/cmp0(p) + cond_br
        if (cbr->ops[0] == p) {
            for (cur = j->first; cur != cbr; cur = cur->next) {
                if (cur->op != IR_CONST || f->values[cur->result].use_count != 0u) {
                    valid = 0;
                    break;
                }
            }
        } else {
            const IrValue *cv = &f->values[cbr->ops[0]];

            if (cv->def_inst->op == IR_BOOL && cv->def_inst->ops[0] == p) {
                for (cur = j->first; cur != cbr; cur = cur->next) {
                    if (cur != cv->def_inst &&
                        !(cur->op == IR_CONST && f->values[cur->result].use_count == 0u)) {
                        valid = 0;
                        break;
                    }
                }
            } else if (cv->def_inst->op == IR_CMP && cv->def_inst->ops[0] == p) {
                uint64_t zc = 0;
                IrValId k_val = cv->def_inst->ops[1];

                if (!is_const_val(f, k_val, &zc) ||
                    (zc & type_mask_u64(f->values[p].type)) != 0ULL) {
                    continue;
                }

                invert = (cv->def_inst->u.cmp.pred == IR_CMP_EQ);

                for (cur = j->first; cur != cbr; cur = cur->next) {
                    if (cur == cv->def_inst) {
                        continue;
                    }

                    if (cur->op == IR_CONST &&
                        (cur->result == k_val || f->values[cur->result].use_count == 0u) &&
                        f->values[cur->result].use_count <= 1u) {
                        continue;
                    }

                    valid = 0;
                    break;
                }
            } else {
                continue;
            }
        }

        if (!valid) {
            continue;
        }

        // Thread predecessor edges targeting J
        for (pi = 0; pi < f->block_count; ++pi) {
            IrBlock *pb = f->blocks[pi];
            IrInst *term;

            if (!pb || pb->id == j->id || !pb->last) {
                continue;
            }

            term = pb->last;

            if (term->op == IR_BR && term->u.br.target == j->id &&
                term->u.br.args.count == j->param_count) {
                IrValId arg = term->u.br.args.items[p_idx];
                uint64_t aval = 0;

                if (is_const_val(f, arg, &aval)) {
                    int truth = ((aval & type_mask_u64(f->values[arg].type)) != 0ULL) ^ invert;
                    IrBlockId dst = truth ? t_id : f_id;

                    if (j->param_count == 1u ||
                        target_independent_of_other_params(f, dst, j, p_idx)) {
                        term->u.br.target = dst;
                        copy_vallist(f, &term->u.br.args,
                                     truth ? &cbr->u.cond_br.true_args : &cbr->u.cond_br.false_args);
                        changed = 1;
                    }
                } else if (j->param_count == 1u) {
                    IrValId cond_v = arg;

                    if (f->values[arg].type != IR_I1) {
                        IrInst *bi_inst = ir_inst_create(f, IR_BOOL, IR_I1, AS_NONE);

                        bi_inst->ops[0] = arg;
                        bi_inst->op_count = 1u;
                        ir_block_insert_before(pb, term, bi_inst);
                        f->values[bi_inst->result].def_block = pb->id;
                        cond_v = bi_inst->result;
                    }

                    term->op = IR_COND_BR;
                    term->ops[0] = cond_v;
                    term->op_count = 1u;

                    if (invert) {
                        term->u.cond_br.true_target = f_id;
                        term->u.cond_br.false_target = t_id;
                        copy_vallist(f, &term->u.cond_br.true_args, &cbr->u.cond_br.false_args);
                        copy_vallist(f, &term->u.cond_br.false_args, &cbr->u.cond_br.true_args);
                    } else {
                        term->u.cond_br.true_target = t_id;
                        term->u.cond_br.false_target = f_id;
                        copy_vallist(f, &term->u.cond_br.true_args, &cbr->u.cond_br.true_args);
                        copy_vallist(f, &term->u.cond_br.false_args, &cbr->u.cond_br.false_args);
                    }

                    changed = 1;
                }
            } else if (term->op == IR_COND_BR) {
                uint64_t aval = 0;

                if (term->u.cond_br.true_target == j->id &&
                    term->u.cond_br.true_args.count == j->param_count &&
                    is_const_val(f, term->u.cond_br.true_args.items[p_idx], &aval)) {
                    IrValId arg = term->u.cond_br.true_args.items[p_idx];
                    int truth = ((aval & type_mask_u64(f->values[arg].type)) != 0ULL) ^ invert;
                    IrBlockId dst = truth ? t_id : f_id;

                    if (j->param_count == 1u ||
                        target_independent_of_other_params(f, dst, j, p_idx)) {
                        term->u.cond_br.true_target = dst;
                        copy_vallist(f, &term->u.cond_br.true_args,
                                     truth ? &cbr->u.cond_br.true_args : &cbr->u.cond_br.false_args);
                        changed = 1;
                    }
                }

                if (term->u.cond_br.false_target == j->id &&
                    term->u.cond_br.false_args.count == j->param_count &&
                    is_const_val(f, term->u.cond_br.false_args.items[p_idx], &aval)) {
                    IrValId arg = term->u.cond_br.false_args.items[p_idx];
                    int truth = ((aval & type_mask_u64(f->values[arg].type)) != 0ULL) ^ invert;
                    IrBlockId dst = truth ? t_id : f_id;

                    if (j->param_count == 1u ||
                        target_independent_of_other_params(f, dst, j, p_idx)) {
                        term->u.cond_br.false_target = dst;
                        copy_vallist(f, &term->u.cond_br.false_args,
                                     truth ? &cbr->u.cond_br.true_args : &cbr->u.cond_br.false_args);
                        changed = 1;
                    }
                }
            }
        }
    }

    if (changed) {
        ir_func_rebuild_cfg(f);
        ir_func_recompute_uses(f);
    }

    return changed;
}

// Key for scoped dominator-tree GVN table
typedef struct {
    IrOp op;
    IrType type;
    IrAddrSpace as;
    IrValId op0;
    IrValId op1;
    uint64_t extra0;
    uint64_t extra1;
    const char *sym_name;
    IrValId result;
    IrInst *inst;
    uint32_t hash;
    uint32_t prev_in_bucket;
} GvnEntry;

enum { GVN_HASH_BUCKETS = 512u, GVN_HASH_MASK = GVN_HASH_BUCKETS - 1u };

// Entry for non-volatile load CSE and store-to-load forwarding
typedef struct {
    IrValId ptr;
    uint8_t bytes;
    IrType type;
    IrValId val;
} LoadEntry;

typedef struct {
    IrFunc *f;
    const Parser *p;
    GvnEntry *stack;
    uint32_t count;
    uint32_t cap;
    uint32_t buckets[GVN_HASH_BUCKETS];
    LoadEntry *rom_loads;
    uint32_t rom_count;
    uint32_t rom_cap;
    LoadEntry *mem_loads;
    uint32_t mem_count;
    uint32_t mem_cap;
    uint32_t *dom_first_child;
    uint32_t *dom_next_sibling;
    const Symbol *escape_syms[32];
    uint8_t escape_safe[32];
    uint32_t escape_count;
    IrValId *remap;
    uint32_t remap_count;
    int any_remapped;
    int changed;
} GvnCtx;

static IrValId gvn_remap_resolve(GvnCtx *gc, IrValId v)
{
    IrValId cur = v;

    while (cur < gc->remap_count && gc->remap[cur] != cur) {
        cur = gc->remap[cur];
    }

    while (v < gc->remap_count && gc->remap[v] != cur) {
        IrValId next = gc->remap[v];

        gc->remap[v] = cur;
        v = next;
    }

    return cur;
}

static void gvn_record_remap(GvnCtx *gc, IrValId old_val, IrValId new_val)
{
    if (old_val == new_val || old_val == IR_VAL_NONE) {
        return;
    }

    new_val = gvn_remap_resolve(gc, new_val);

    if (old_val < gc->remap_count) {
        gc->remap[old_val] = new_val;
        gc->any_remapped = 1;
    } else {
        ir_func_replace_all_uses(gc->f, old_val, new_val);
    }
}

static void gvn_resolve_inst_operands(GvnCtx *gc, IrInst *inst)
{
    if (!gc->any_remapped) {
        return;
    }

    for (uint8_t k = 0; k < inst->op_count; ++k) {
        inst->ops[k] = gvn_remap_resolve(gc, inst->ops[k]);
    }

    if (inst->op == IR_CALL) {
        if (inst->u.call.callee_val != IR_VAL_NONE) {
            inst->u.call.callee_val = gvn_remap_resolve(gc, inst->u.call.callee_val);
        }

        if (inst->u.call.sret_ptr != IR_VAL_NONE) {
            inst->u.call.sret_ptr = gvn_remap_resolve(gc, inst->u.call.sret_ptr);
        }

        for (uint32_t a = 0; a < inst->u.call.args.count; ++a) {
            inst->u.call.args.items[a] = gvn_remap_resolve(gc, inst->u.call.args.items[a]);
        }
    } else if (inst->op == IR_BR) {
        for (uint32_t a = 0; a < inst->u.br.args.count; ++a) {
            inst->u.br.args.items[a] = gvn_remap_resolve(gc, inst->u.br.args.items[a]);
        }
    } else if (inst->op == IR_COND_BR) {
        for (uint32_t a = 0; a < inst->u.cond_br.true_args.count; ++a) {
            inst->u.cond_br.true_args.items[a] = gvn_remap_resolve(gc, inst->u.cond_br.true_args.items[a]);
        }

        for (uint32_t a = 0; a < inst->u.cond_br.false_args.count; ++a) {
            inst->u.cond_br.false_args.items[a] = gvn_remap_resolve(gc, inst->u.cond_br.false_args.items[a]);
        }
    }
}

static int is_gvn_pure(const IrInst *inst)
{
    switch (inst->op) {
    case IR_CONST:
    case IR_SYM_ADDR:
    case IR_SLOT_ADDR:
    case IR_ADD:
    case IR_SUB:
    case IR_USUB_SAT:
    case IR_POPCOUNT8:
    case IR_PTR_DIFF:
    case IR_MUL:
    case IR_UDIV:
    case IR_SDIV:
    case IR_UMOD:
    case IR_SMOD:
    case IR_AND:
    case IR_OR:
    case IR_XOR:
    case IR_SHL:
    case IR_LSHR:
    case IR_ASHR:
    case IR_NEG:
    case IR_NOT:
    case IR_CMP:
    case IR_ZEXT:
    case IR_SEXT:
    case IR_TRUNC:
    case IR_BOOL:
    case IR_PTR_TO_INT:
    case IR_INT_TO_PTR:
    case IR_NEAR_TO_FAR:
    case IR_FAR_TO_NEAR:
    case IR_PTR_ADD:
        return 1;
    default:
        return 0;
    }
}

static void build_gvn_key(const IrInst *inst, GvnEntry *key)
{
    memset(key, 0, sizeof *key);
    key->op = inst->op;
    key->type = inst->type;
    key->as = inst->addr_space;
    key->op0 = inst->op_count >= 1u ? inst->ops[0] : IR_VAL_NONE;
    key->op1 = inst->op_count >= 2u ? inst->ops[1] : IR_VAL_NONE;

    if (is_commutative_inst(inst) && key->op0 > key->op1) {
        IrValId tmp = key->op0;

        key->op0 = key->op1;
        key->op1 = tmp;
    }

    if (inst->op == IR_CONST) {
        key->extra0 = inst->u.imm.u64;
    } else if (inst->op == IR_CMP) {
        key->extra0 = (uint64_t)inst->u.cmp.pred;
    } else if (inst->op == IR_SLOT_ADDR) {
        key->extra0 = (uint64_t)inst->u.slot.slot_id;
        key->extra1 = (uint64_t)(uint32_t)inst->u.slot.offset;
    } else if (inst->op == IR_SYM_ADDR) {
        key->sym_name = inst->u.sym.name;
        key->extra0 = (uint64_t)(uint32_t)inst->u.sym.offset;
        key->extra1 = ((uint64_t)inst->u.sym.is_wide_adapter << 2) |
                      ((uint64_t)inst->u.sym.is_func_adapter << 1) |
                      (uint64_t)(inst->u.sym.str != NULL);
    } else if (inst->op == IR_PTR_ADD) {
        key->extra0 = (uint64_t)(uint32_t)inst->u.ptr_add.imm_offset;
        key->extra1 = (uint64_t)inst->u.ptr_add.scale;
    }

    key->result = inst->result;
    key->inst = (IrInst *)inst;
}

// A truncated byte and a masked word can feed the same zero-extended value
static IrValId zero_extended_low_byte(const IrFunc *f, const IrInst *inst)
{
    uint64_t mask;

    if (inst->op != IR_ZEXT || !ir_type_is_int(inst->type) || ir_type_bits(inst->type) != 16u) {
        return IR_VAL_NONE;
    }

    const IrInst *input = f->values[inst->ops[0]].def_inst;

    if (!input || !ir_type_is_int(input->type) ||
        !((input->op == IR_TRUNC && ir_type_bits(input->type) == 8u) ||
          (input->op == IR_AND && ir_type_bits(input->type) == 16u &&
           is_const_val(f, input->ops[1], &mask) && mask == 0xffu))) {
        return IR_VAL_NONE;
    }

    IrValId source = input->ops[0];
    IrType type = f->values[source].type;

    return ir_type_is_int(type) && ir_type_bits(type) == 16u ? source : IR_VAL_NONE;
}

static int gvn_key_equal(const GvnEntry *a, const GvnEntry *b)
{
    if (a->op != b->op || a->type != b->type || a->as != b->as ||
        a->op0 != b->op0 || a->op1 != b->op1 ||
        a->extra0 != b->extra0 || a->extra1 != b->extra1) {
        return 0;
    }

    if (a->sym_name || b->sym_name) {
        if (!a->sym_name || !b->sym_name) {
            return 0;
        }

        return strcmp(a->sym_name, b->sym_name) == 0;
    }

    return 1;
}

// Both arms execute their common prefix once, after evaluating the condition
static int hoist_common_arm_prefixes(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    ir_func_rebuild_cfg(f);

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *term = b->last;
        IrBlock *t;
        IrBlock *fl;

        if (!b->reachable || !term || term->op != IR_COND_BR) {
            continue;
        }

        t = f->blocks[term->u.cond_br.true_target];
        fl = f->blocks[term->u.cond_br.false_target];

        if (t == fl || t == b || fl == b || t->pred_count != 1u || fl->pred_count != 1u ||
            t->param_count || fl->param_count) {
            continue;
        }

        while (t->first && fl->first && is_gvn_pure(t->first) && is_gvn_pure(fl->first)) {
            IrInst *a = t->first;
            IrInst *other = fl->first;
            GvnEntry ka;
            GvnEntry kb;

            build_gvn_key(a, &ka);
            build_gvn_key(other, &kb);

            // A paired remainder consumes the machine result of its immediately preceding division
            if (!gvn_key_equal(&ka, &kb) ||
                (a->op == IR_PTR_ADD && a->u.ptr_add.flags != other->u.ptr_add.flags) ||
                (a->next && a->next->op == IR_DIVMOD_REM) ||
                (other->next && other->next->op == IR_DIVMOD_REM)) {
                break;
            }

            ir_block_remove(t, a);
            ir_block_insert_before(b, term, a);
            f->values[a->result].def_block = b->id;
            ir_func_replace_all_uses(f, other->result, a->result);
            f->values[other->result].def_inst = NULL;
            ir_block_remove(fl, other);
            changed = 1;
        }
    }

    return changed;
}

static uint32_t gvn_key_hash(const GvnEntry *k)
{
    uint32_t h = 2166136261u;

    h = (h ^ (uint32_t)k->op) * 16777619u;
    h = (h ^ (uint32_t)k->type) * 16777619u;
    h = (h ^ (uint32_t)k->as) * 16777619u;
    h = (h ^ k->op0) * 16777619u;
    h = (h ^ k->op1) * 16777619u;
    h = (h ^ (uint32_t)k->extra0) * 16777619u;
    h = (h ^ (uint32_t)(k->extra0 >> 32)) * 16777619u;
    h = (h ^ (uint32_t)k->extra1) * 16777619u;
    h = (h ^ (uint32_t)(k->extra1 >> 32)) * 16777619u;

    if (k->sym_name) {
        for (const unsigned char *s = (const unsigned char *)k->sym_name; *s; ++s) {
            h = (h ^ *s) * 16777619u;
        }
    }

    return h;
}

static void gvn_push(GvnCtx *gc, const GvnEntry *e)
{
    uint32_t idx;
    uint32_t b;
    uint32_t h;

    if (gc->count == gc->cap) {
        uint32_t new_cap = gc->cap ? gc->cap * 2u : 128u;
        GvnEntry *grown = realloc(gc->stack, new_cap * sizeof *grown);

        if (!grown) {
            fputs("zicc: out of memory in ir_gvn\n", stderr);
            exit(EXIT_FAILURE);
        }

        gc->stack = grown;
        gc->cap = new_cap;
    }

    idx = gc->count++;
    h = gvn_key_hash(e);
    b = h & GVN_HASH_MASK;
    gc->stack[idx] = *e;
    gc->stack[idx].hash = h;
    gc->stack[idx].prev_in_bucket = gc->buckets[b];
    gc->buckets[b] = idx;
}

static void gvn_pop_to(GvnCtx *gc, uint32_t saved_count)
{
    while (gc->count > saved_count) {
        uint32_t idx = --gc->count;
        uint32_t b = gc->stack[idx].hash & GVN_HASH_MASK;

        gc->buckets[b] = gc->stack[idx].prev_in_bucket;
    }
}

static void load_push(LoadEntry **arr, uint32_t *count, uint32_t *cap,
                      IrValId ptr, uint8_t bytes, IrType type, IrValId val)
{
    if (*count == *cap) {
        uint32_t new_cap = *cap ? (*cap) * 2u : 32u;
        LoadEntry *grown = realloc(*arr, new_cap * sizeof *grown);

        if (!grown) {
            fputs("zicc: out of memory in ir_gvn load table\n", stderr);
            exit(EXIT_FAILURE);
        }

        *arr = grown;
        *cap = new_cap;
    }

    (*arr)[*count].ptr = ptr;
    (*arr)[*count].bytes = bytes;
    (*arr)[*count].type = type;
    (*arr)[*count].val = val;
    ++(*count);
}

typedef enum {
    MROOT_UNKNOWN = 0,
    MROOT_SYM,
    MROOT_SLOT,
    MROOT_VAL
} MemRootKind;

typedef struct {
    MemRootKind kind;
    const Symbol *sym;
    IrSlotId slot_id;
    IrValId base_val;
    int64_t offset;
    uint8_t exact_off;
} MemRoot;

static void resolve_mem_root(const IrFunc *f, IrValId ptr, MemRoot *out)
{
    int64_t off = 0;
    int exact = 1;
    IrValId cur = ptr;
    int steps = 0;

    memset(out, 0, sizeof *out);

    while (cur != IR_VAL_NONE && cur < f->value_count && steps < 8) {
        const IrValue *v = &f->values[cur];
        const IrInst *d;

        ++steps;

        if (v->is_param || !v->def_inst) {
            out->kind = MROOT_VAL;
            out->sym = ir_resolve_sym_root(f, cur);
            out->base_val = cur;
            out->offset = off;
            out->exact_off = (uint8_t)exact;
            return;
        }

        d = v->def_inst;

        if (d->op == IR_SYM_ADDR && d->u.sym.sym) {
            const Symbol *s = d->u.sym.sym->storage ? d->u.sym.sym->storage : d->u.sym.sym;

            out->kind = MROOT_SYM;
            out->sym = s;
            out->offset = off + (int64_t)d->u.sym.offset;
            out->exact_off = (uint8_t)exact;
            return;
        }

        if (d->op == IR_SLOT_ADDR) {
            out->kind = MROOT_SLOT;
            out->slot_id = d->u.slot.slot_id;
            out->offset = off + (int64_t)d->u.slot.offset;
            out->exact_off = (uint8_t)exact;
            return;
        }

        if (d->op == IR_NEAR_TO_FAR || d->op == IR_FAR_TO_NEAR) {
            cur = d->ops[0];
            continue;
        }

        if (d->op == IR_PTR_ADD) {
            off += (int64_t)d->u.ptr_add.imm_offset;

            if (d->op_count == 2u) {
                exact = 0;
            }

            cur = d->ops[0];
            continue;
        }

        out->kind = MROOT_VAL;
        out->base_val = cur;
        out->offset = off;
        out->exact_off = (uint8_t)exact;
        return;
    }

    out->kind = MROOT_UNKNOWN;
}

static int mem_ranges_disjoint(int64_t o1, uint8_t b1, int64_t o2, uint8_t b2)
{
    return (o1 + (int64_t)b1 <= o2) || (o2 + (int64_t)b2 <= o1);
}

static int root_is_result_addr(const IrFunc *f, const MemRoot *root)
{
    const IrInst *base;

    if (root->kind != MROOT_VAL || root->base_val == IR_VAL_NONE ||
        root->base_val >= f->value_count) {
        return 0;
    }

    base = f->values[root->base_val].def_inst;
    return base && base->op == IR_RESULT_ADDR;
}

static const Symbol *expr_object_root(const Expr *e)
{
    while (e) {
        if (e->kind == EX_OBJECT && e->symbol) {
            return e->symbol->storage ? e->symbol->storage : e->symbol;
        }

        if (e->kind == EX_MEMBER || e->kind == EX_BITFIELD) {
            e = e->left;
            continue;
        }

        break;
    }

    return NULL;
}

static int sym_escapes_expr(const Expr *e, const Symbol *target)
{
    unsigned i;

    if (!e) {
        return 0;
    }

    if (e->kind == EX_ADDRESS && expr_object_root(e->left) == target) {
        return 1;
    }

    if (e->kind == EX_MEMBER && e->type.array && expr_object_root(e) == target) {
        return 1;
    }

    if (sym_escapes_expr(e->left, target) || sym_escapes_expr(e->right, target) ||
        sym_escapes_expr(e->third, target)) {
        return 1;
    }

    for (i = 0; i < e->arg_count; ++i) {
        if (sym_escapes_expr(e->args[i], target)) {
            return 1;
        }
    }

    return 0;
}

static int sym_escapes_stmt(const Statement *s, const Symbol *target)
{
    while (s) {
        if (sym_escapes_expr(s->expression, target) || sym_escapes_expr(s->step, target) ||
            sym_escapes_stmt(s->body, target) || sym_escapes_stmt(s->alternate, target) ||
            sym_escapes_stmt(s->initial, target)) {
            return 1;
        }

        s = s->next;
    }

    return 0;
}

// Return 1 if internal static global never has its address taken anywhere in the TU
static int sym_is_non_escaping_static(GvnCtx *gc, const Symbol *sym)
{
    uint32_t i;
    const Function *fn;
    int safe = 1;

    if (!gc || !gc->p || !sym || !sym->internal || sym->function ||
        sym->type.is_volatile || sym->type.array || sym->address_taken) {
        return 0;
    }

    for (i = 0; i < gc->escape_count; ++i) {
        if (gc->escape_syms[i] == sym) {
            return gc->escape_safe[i];
        }
    }

    for (i = 0; i < gc->p->symbol_count; ++i) {
        const Relocation *rel = gc->p->symbols[i].relocations;

        while (rel) {
            const Symbol *rs = rel->symbol ? (rel->symbol->storage ? rel->symbol->storage : rel->symbol)
                                           : NULL;

            if (rs == sym) {
                safe = 0;
                break;
            }

            rel = rel->next;
        }

        if (!safe) {
            break;
        }
    }

    if (safe) {
        for (fn = gc->p->functions; fn; fn = fn->next) {
            if (sym_escapes_stmt(fn->body, sym)) {
                safe = 0;
                break;
            }
        }
    }

    if (gc->escape_count < 32u) {
        gc->escape_syms[gc->escape_count] = sym;
        gc->escape_safe[gc->escape_count] = (uint8_t)safe;
        ++gc->escape_count;
    }

    return safe;
}

static int mem_access_may_alias(GvnCtx *gc, IrValId p1, uint8_t b1,
                                IrValId p2, uint8_t b2)
{
    const IrFunc *f = gc->f;
    MemRoot r1;
    MemRoot r2;

    if (p1 == p2) {
        return 1;
    }

    resolve_mem_root(f, p1, &r1);
    resolve_mem_root(f, p2, &r2);

    if (r1.kind == MROOT_SYM && r2.kind == MROOT_SYM) {
        if (r1.sym != r2.sym) {
            return 0;
        }

        if (r1.exact_off && r2.exact_off && mem_ranges_disjoint(r1.offset, b1, r2.offset, b2)) {
            return 0;
        }

        return 1;
    }

    if (r1.sym && r2.sym && r1.sym != r2.sym) {
        return 0;
    }

    if (r1.kind == MROOT_SLOT && r2.kind == MROOT_SLOT) {
        if (r1.slot_id != r2.slot_id) {
            return 0;
        }

        if (r1.exact_off && r2.exact_off && mem_ranges_disjoint(r1.offset, b1, r2.offset, b2)) {
            return 0;
        }

        return 1;
    }

    if ((r1.sym && r2.kind == MROOT_SLOT) ||
        (r1.kind == MROOT_SLOT && r2.sym)) {
        return 0;
    }

    // The caller's result buffer existed before this call made its local stack slots
    if ((r1.kind == MROOT_SLOT && root_is_result_addr(f, &r2)) ||
        (r2.kind == MROOT_SLOT && root_is_result_addr(f, &r1))) {
        return 0;
    }

    // Non-escaping internal static global cannot alias an indirect pointer access
    if (r1.sym && !r2.sym &&
        sym_is_non_escaping_static(gc, r1.sym)) {
        return 0;
    }

    if (r2.sym && !r1.sym &&
        sym_is_non_escaping_static(gc, r2.sym)) {
        return 0;
    }

    // Same base pointer value at disjoint constant offsets (e.g. o->x vs o->y)
    if (r1.kind == MROOT_VAL && r2.kind == MROOT_VAL && r1.base_val == r2.base_val &&
        r1.exact_off && r2.exact_off && mem_ranges_disjoint(r1.offset, b1, r2.offset, b2)) {
        return 0;
    }

    return 1;
}

static void load_invalidate_alias(GvnCtx *gc, LoadEntry *arr, uint32_t *count,
                                  IrValId store_ptr, uint8_t store_bytes)
{
    uint32_t out = 0;
    uint32_t i;

    for (i = 0; i < *count; ++i) {
        if (!mem_access_may_alias(gc, arr[i].ptr, arr[i].bytes, store_ptr, store_bytes)) {
            arr[out++] = arr[i];
        }
    }

    *count = out;
}

static int same_exact_ptr(const IrFunc *f, IrValId p1, IrValId p2)
{
    MemRoot r1;
    MemRoot r2;

    if (p1 == p2) {
        return 1;
    }

    if (!f || p1 >= f->value_count || p2 >= f->value_count ||
        f->values[p1].addr_space != f->values[p2].addr_space ||
        f->values[p1].type != f->values[p2].type ||
        f->values[p1].type != IR_PTR16) {
        return 0;
    }

    resolve_mem_root(f, p1, &r1);
    resolve_mem_root(f, p2, &r2);

    if (r1.kind != r2.kind || !r1.exact_off || !r2.exact_off || r1.offset != r2.offset) {
        return 0;
    }

    if (r1.kind == MROOT_SYM) {
        return r1.sym != NULL && r1.sym == r2.sym;
    }

    if (r1.kind == MROOT_SLOT) {
        return r1.slot_id == r2.slot_id;
    }

    if (r1.kind == MROOT_VAL) {
        return r1.base_val != IR_VAL_NONE && r1.base_val == r2.base_val;
    }

    return 0;
}

static IrValId load_find(const IrFunc *f, const LoadEntry *arr, uint32_t count,
                         IrValId ptr, uint8_t bytes, IrType type)
{
    uint32_t i;

    for (i = count; i-- > 0;) {
        if (arr[i].bytes == bytes && arr[i].type == type && same_exact_ptr(f, arr[i].ptr, ptr)) {
            return arr[i].val;
        }
    }

    return IR_VAL_NONE;
}

static IrValId forward_slot_store(const IrFunc *f, const IrInst *load, uint8_t bytes)
{
    IrSlotId slot;
    int64_t offset;

    if (load->op == IR_SLOT_LOAD) {
        slot = load->u.slot.slot_id;
        offset = load->u.slot.offset;
    } else {
        const IrInst *address = f->values[load->ops[0]].def_inst;

        if (!address || address->op != IR_SLOT_ADDR) {
            return IR_VAL_NONE;
        }

        slot = address->u.slot.slot_id;
        offset = address->u.slot.offset;
    }

    if (f->slots[slot].is_volatile || offset < 0 || (uint64_t)offset + bytes > f->slots[slot].size) {
        return IR_VAL_NONE;
    }

    for (const IrInst *scan = load->prev; scan; scan = scan->prev) {
        if (scan->op == IR_SLOT_STORE) {
            IrValId stored = scan->ops[0];
            IrType type = f->values[stored].type;

            if (scan->u.slot.slot_id != slot ||
                mem_ranges_disjoint(scan->u.slot.offset, (uint8_t)ir_type_bytes(type),
                                    offset, bytes)) {
                continue;
            }

            if (!scan->u.slot.mem_flags && type == load->type &&
                ir_type_bytes(type) == bytes && scan->u.slot.offset == offset) {
                const IrValue *value = &f->values[stored];

                // Let an immediate dereference use the stack slot without changing other pointer users
                if (value->addr_space == load->addr_space ||
                    (type == IR_PTR16 && load->addr_space == AS_NEAR && value->addr_space == AS_STACK &&
                     !value->is_param && value->def_inst && value->def_inst->op == IR_SLOT_ADDR &&
                     f->values[load->result].use_count == 1u && load->next &&
                     load->next->op == IR_LOAD && load->next->ops[0] == load->result)) {
                    return stored;
                }
            }

            break;
        }

        if (scan->op == IR_STORE) {
            MemRoot destination;
            uint8_t written = scan->u.mem.access_bytes;

            resolve_mem_root(f, scan->ops[0], &destination);

            if (written && !(scan->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                (destination.kind == MROOT_SYM ||
                 (destination.kind == MROOT_SLOT && (destination.slot_id != slot ||
                  (destination.exact_off && mem_ranges_disjoint(destination.offset, written, offset, bytes)))))) {
                continue;
            }

            break;
        } else if (scan->op != IR_INLINE_MARK && ir_op_has_side_effect(scan->op)) {
            break;
        }
    }

    return IR_VAL_NONE;
}

// A byte of a local that nothing ever writes holds no defined value, such as struct padding
static int slot_byte_never_written(const IrFunc *f, IrSlotId slot, int64_t byte)
{
    IrValId addresses[16];
    uint32_t address_count = 0;

    if (f->slots[slot].is_param || f->slots[slot].is_volatile) {
        return 0;
    }

    // Gather every address of this slot so the scan below can spot other uses
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op != IR_SLOT_ADDR || inst->u.slot.slot_id != slot) {
                continue;
            }

            if (address_count == 16u) {
                return 0;
            }

            addresses[address_count++] = inst->result;
        }
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            const IrInst *address;

            if (inst->op == IR_SLOT_STORE && inst->u.slot.slot_id == slot) {
                uint8_t bytes = (uint8_t)ir_type_bytes(f->values[inst->ops[0]].type);

                if (!mem_ranges_disjoint(inst->u.slot.offset, bytes, byte, 1u)) {
                    return 0;
                }

                continue;
            }

            if (inst->op == IR_LOAD) {
                continue;
            }

            // A plain store through the slot address only writes the bytes it names
            if (inst->op == IR_STORE) {
                const IrInst *value = f->values[inst->ops[1]].def_inst;

                if (value && value->op == IR_SLOT_ADDR && value->u.slot.slot_id == slot) {
                    return 0;
                }

                address = f->values[inst->ops[0]].def_inst;

                if (address && address->op == IR_SLOT_ADDR && address->u.slot.slot_id == slot &&
                    (!inst->u.mem.access_bytes ||
                     !mem_ranges_disjoint(address->u.slot.offset, inst->u.mem.access_bytes, byte, 1u))) {
                    return 0;
                }

                continue;
            }

            // Any other use of the slot address could write through it
            for (uint32_t ai = 0; ai < address_count; ++ai) {
                if (ir_inst_uses_value(inst, addresses[ai])) {
                    return 0;
                }
            }
        }
    }

    return 1;
}

// A signed and an unsigned word share bits. Adjacent known stack bytes can also supply a word
static IrValId reuse_stored_word(GvnCtx *gc, IrBlock *block, IrInst *load)
{
    IrFunc *f = gc->f;
    const IrInst *dest = f->values[load->ops[0]].def_inst;
    unsigned known = 0;
    uint16_t word = 0;

    if ((load->type != IR_U16 && load->type != IR_I16) || load->u.mem.access_bytes != 2u) {
        return IR_VAL_NONE;
    }

    for (uint32_t i = gc->mem_count; i-- > 0;) {
        const LoadEntry *entry = &gc->mem_loads[i];
        const IrInst *src = f->values[entry->ptr].def_inst;
        int64_t offset;
        uint64_t byte;

        if (entry->ptr == load->ops[0] && entry->bytes == 2u) {
            offset = 0;
        } else if (dest && dest->op == IR_SLOT_ADDR && dest->u.slot.offset >= 0 &&
                   src && src->op == IR_SLOT_ADDR && src->u.slot.slot_id == dest->u.slot.slot_id) {
            offset = (int64_t)src->u.slot.offset - dest->u.slot.offset;
        } else {
            continue;
        }

        if (!offset && entry->bytes == 2u && ir_type_is_int(entry->type) && ir_type_bytes(entry->type) == 2u) {
            IrInst *cast;

            if (entry->type == load->type) {
                return entry->val;
            }

            cast = ir_inst_create(f, IR_ZEXT, load->type, AS_NONE);
            cast->ops[0] = entry->val;
            cast->op_count = 1u;
            ir_block_insert_before(block, load, cast);
            f->values[cast->result].def_block = block->id;
            return cast->result;
        }

        if ((offset == 0 || offset == 1) && !(known & (1u << offset)) &&
            entry->bytes == 1u && is_const_val(f, entry->val, &byte)) {
            word |= (uint16_t)((byte & 255u) << (offset * 8));
            known |= 1u << offset;

            if (known == 3u) {
                return insert_const_before(f, block, load, load->type, word)->result;
            }
        }
    }

    // One known byte is enough when the other byte is never written at all
    if ((known == 1u || known == 2u) && dest && dest->op == IR_SLOT_ADDR &&
        slot_byte_never_written(f, dest->u.slot.slot_id, dest->u.slot.offset + (known == 1u ? 1 : 0))) {
        return insert_const_before(f, block, load, load->type, word)->result;
    }

    return IR_VAL_NONE;
}

// Use a still-available word for a read of its low or high byte
static IrValId reuse_word_byte(GvnCtx *gc, IrBlock *b, IrInst *inst, int is_rom)
{
    const LoadEntry *loads = is_rom ? gc->rom_loads : gc->mem_loads;
    uint32_t count = is_rom ? gc->rom_count : gc->mem_count;
    IrFunc *f = gc->f;
    IrValId ptr = inst->ops[0];
    const IrInst *addr = f->values[ptr].def_inst;
    int high = addr && addr->op == IR_PTR_ADD && addr->op_count == 1u && addr->u.ptr_add.imm_offset == 1;
    IrInst *byte;
    IrValId word;

    // Modular pointer addition can wrap where a word read crosses into the next bank
    if (high && !(addr->u.ptr_add.flags & IR_MEM_NOWRAP)) {
        return IR_VAL_NONE;
    }

    if (high) {
        ptr = addr->ops[0];
    }

    word = load_find(f, loads, count, ptr, 2u, IR_U16);

    if (!word || f->values[word].def_block != b->id || !f->values[word].use_count) {
        return IR_VAL_NONE;
    }

    if (high) {
        IrInst *eight = insert_const_before(f, b, inst, IR_U16, 8u);

        word = insert_binary_before(f, b, inst, IR_LSHR, IR_U16, word, eight->result);
    }

    byte = ir_inst_create(f, IR_TRUNC, IR_U8, AS_NONE);
    byte->ops[0] = word;
    byte->op_count = 1u;
    ir_block_insert_before(b, inst, byte);
    f->values[byte->result].def_block = b->id;
    return byte->result;
}

static const GvnEntry *gvn_find(const GvnCtx *gc, const GvnEntry *key)
{
    uint32_t h = gvn_key_hash(key);
    uint32_t idx = gc->buckets[h & GVN_HASH_MASK];

    while (idx != UINT32_MAX) {
        if (gc->stack[idx].hash == h && gvn_key_equal(&gc->stack[idx], key)) {
            return &gc->stack[idx];
        }

        idx = gc->stack[idx].prev_in_bucket;
    }

    return NULL;
}

// The divide helper computes both results. Keep them together at the first dominating operation
static int pair_divmod(GvnCtx *gc, IrInst *inst)
{
    GvnEntry key;
    const GvnEntry *hit;
    IrInst *existing, *other;
    IrBlock *block;
    IrOp complement;
    int want_quotient;

    if (ir_type_bytes(inst->type) > 4u) {
        return 0;
    }

    switch (inst->op) {
    case IR_UDIV:
        complement = IR_UMOD;
        break;
    case IR_SDIV:
        complement = IR_SMOD;
        break;
    case IR_UMOD:
        complement = IR_UDIV;
        break;
    case IR_SMOD:
        complement = IR_SDIV;
        break;
    default:
        return 0;
    }

    build_gvn_key(inst, &key);
    key.op = complement;
    hit = gvn_find(gc, &key);

    if (!hit) {
        return 0;
    }

    existing = hit->inst;
    block = gc->f->blocks[existing->block_id];
    want_quotient = inst->op == IR_UDIV || inst->op == IR_SDIV;

    if (want_quotient) {
        if (existing->op == IR_DIVMOD_REM) {
            ir_func_replace_all_uses(gc->f, inst->result, existing->ops[0]);
            return 1;
        }

        // Keep every use of the original remainder, including uses before the quotient's block
        other = ir_inst_create(gc->f, inst->op, inst->type, AS_NONE);
        other->op_count = 2;
        other->ops[0] = existing->ops[0];
        other->ops[1] = existing->ops[1];
        ir_block_insert_before(block, existing, other);
        gc->f->values[other->result].def_block = block->id;
        existing->op = IR_DIVMOD_REM;
        existing->ops[0] = other->result;
        existing->ops[1] = IR_VAL_NONE;
        existing->op_count = 1;
    } else {
        other = existing->next;

        if (!other || other->op != IR_DIVMOD_REM || other->ops[0] != existing->result) {
            other = ir_inst_create(gc->f, IR_DIVMOD_REM, inst->type, AS_NONE);
            other->ops[0] = existing->result;
            other->op_count = 1;
            ir_block_insert_before(block, existing->next, other);
            gc->f->values[other->result].def_block = block->id;
        }
    }

    ir_func_replace_all_uses(gc->f, inst->result, other->result);
    return 1;
}

// If a branch selects the word already in memory, only the other branch needs to write
static int store_on_changed_arm(GvnCtx *gc, IrBlock *arm)
{
    IrFunc *f = gc->f;
    IrInst *branch = arm->last;
    IrBlock *join, *other;
    IrInst *store, *reload;
    IrValId parameter, address;
    IrType type;
    uint8_t bytes;

    if (!branch || branch->op != IR_BR || branch->u.br.args.count != 1u ||
        arm->pred_count != 1u) {
        return 0;
    }

    join = f->blocks[branch->u.br.target];
    store = join->first;

    if (join->pred_count != 2u || join->param_count != 1u || !store || store->op != IR_STORE ||
        store->ops[1] != join->params[0] || (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    parameter = join->params[0];
    address = gvn_remap_resolve(gc, store->ops[0]);
    type = f->values[parameter].type;
    bytes = (uint8_t)ir_type_bytes(type);

    if (!bytes || store->u.mem.access_bytes != bytes ||
        load_find(f, gc->mem_loads, gc->mem_count, address, bytes, type) != branch->u.br.args.items[0]) {
        return 0;
    }

    other = f->blocks[join->preds[join->preds[0] == arm->id ? 1 : 0]];

    if (other == arm || other == join || other->pred_count != 1u || other->preds[0] != arm->preds[0] ||
        !other->last || other->last->op != IR_BR || other->last->u.br.target != join->id ||
        other->last->u.br.args.count != 1u || !ir_block_dominates(f, f->values[address].def_block, other->id)) {
        return 0;
    }

    ir_block_remove(join, store);
    store->ops[1] = other->last->u.br.args.items[0];
    ir_block_insert_before(other, other->last, store);

    // Later users of the joined value can read the selected word from its final home
    reload = ir_inst_create(f, IR_LOAD, type, f->values[parameter].addr_space);
    reload->ops[0] = address;
    reload->op_count = 1;
    reload->u.mem = store->u.mem;
    ir_block_insert_before(join, join->first, reload);
    f->values[reload->result].def_block = join->id;
    ir_func_replace_all_uses(f, parameter, reload->result);
    join->param_count = 0;
    branch->u.br.args.count = 0;
    other->last->u.br.args.count = 0;
    return 1;
}

// Reaching one arm of an equality test settles another comparison of the same values
static int fold_incoming_equality(const IrFunc *f, const IrBlock *b, IrInst *cmp)
{
    const IrInst *branch;
    const IrInst *test;
    int taken;

    if (b->id == 0 || b->pred_count != 1u || ir_type_is_float(f->values[cmp->ops[0]].type) ||
        (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE)) {
        return 0;
    }

    branch = f->blocks[b->preds[0]]->last;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_target == branch->u.cond_br.false_target) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;

    if (!test || test->op != IR_CMP || (test->u.cmp.pred != IR_CMP_EQ && test->u.cmp.pred != IR_CMP_NE) ||
        !((test->ops[0] == cmp->ops[0] && test->ops[1] == cmp->ops[1]) ||
          (test->ops[0] == cmp->ops[1] && test->ops[1] == cmp->ops[0]))) {
        return 0;
    }

    taken = branch->u.cond_br.true_target == b->id;
    taken ^= cmp->u.cmp.pred != test->u.cmp.pred;
    cmp->op = IR_CONST;
    cmp->op_count = 0;
    cmp->u.imm.u64 = (uint64_t)taken;
    return 1;
}

static IrSlotId address_slot(const IrFunc *f, IrValId value)
{
    const IrInst *address = f->values[value].def_inst;

    return address && address->op == IR_SLOT_ADDR ? address->u.slot.slot_id : IR_SLOT_NONE;
}

// The temporary has one producer and one consumer. A forwarded destination must also stay private
static int private_copy_slots(const IrFunc *f, IrSlotId temp, IrSlotId dest)
{
    uint32_t temp_uses = 0;
    uint32_t dest_uses = 0;
    uint32_t safe_uses = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM ||
                ((inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) && inst->u.slot.slot_id == temp)) {
                return 0;
            }

            if (inst->op == IR_SLOT_ADDR) {
                if (inst->u.slot.slot_id == dest) {
                    dest_uses += f->values[inst->result].use_count;
                } else if (inst->u.slot.slot_id == temp) {
                    temp_uses += f->values[inst->result].use_count;
                }
            } else if (dest == IR_SLOT_NONE) {
                continue;
            } else if (inst->op == IR_LOAD || inst->op == IR_STORE || inst->op == IR_MEMSET ||
                       inst->op == IR_MEMCPY) {
                safe_uses += address_slot(f, inst->ops[0]) == dest;

                if (inst->op == IR_MEMCPY) {
                    safe_uses += address_slot(f, inst->ops[1]) == dest;
                }
            } else if (inst->op == IR_CALL) {
                if (inst->u.call.has_sret && address_slot(f, inst->u.call.sret_ptr) == dest) {
                    ++safe_uses;
                }

                for (uint32_t i = 0; inst->u.call.arg_sizes && i < inst->u.call.args.count; ++i) {
                    if (inst->u.call.arg_sizes[i] && address_slot(f, inst->u.call.args.items[i]) == dest) {
                        ++safe_uses;
                    }
                }
            }
        }
    }

    return temp_uses == 2u && dest_uses == safe_uses;
}

// The callee may write directly to a private local after its by-value arguments have been pushed
static int forward_local_result(IrFunc *f, IrBlock *block, IrInst *copy)
{
    IrInst *call = copy->prev;
    IrValId out = copy->ops[0];
    IrValId in = copy->ops[1];
    IrSlotId dest = address_slot(f, out);
    IrSlotId temp = address_slot(f, in);

    if (!call || call->op != IR_CALL || !call->u.call.has_sret || call->u.call.sret_ptr != in ||
        copy->u.copy.is_volatile || dest == IR_SLOT_NONE || temp == IR_SLOT_NONE || temp == dest ||
        !f->slots[temp].is_copy_temp || f->slots[dest].is_volatile || f->slots[dest].is_param ||
        f->values[in].def_inst->u.slot.offset || f->values[out].def_inst->u.slot.offset ||
        f->slots[temp].size != copy->u.copy.size_bytes || f->slots[dest].size < copy->u.copy.size_bytes ||
        !private_copy_slots(f, temp, dest)) {
        return 0;
    }

    call->u.call.sret_ptr = out;
    ir_block_remove(block, copy);
    return 1;
}

static IrValId move_before_copy(IrBlock *block, IrInst *copy, IrInst *inst)
{
    ir_block_remove(block, inst);
    ir_block_insert_before(block, copy, inst);
    return inst->result;
}

static IrValId copy_field_address(IrFunc *f, IrBlock *block, IrInst *copy, IrValId base,
                                  IrAddrSpace space, uint32_t offset)
{
    const IrInst *address = f->values[base].def_inst;
    IrInst *field;

    if (!offset) {
        return base;
    }

    if (address && address->op == IR_SLOT_ADDR && address->u.slot.offset >= 0 &&
        (uint64_t)address->u.slot.offset + offset < f->slots[address->u.slot.slot_id].size) {
        field = ir_build_slot_addr(f, block, address->u.slot.slot_id, address->u.slot.offset + (int32_t)offset);
    } else {
        field = ir_build_ptr_add(f, block, IR_PTR16, space, base, IR_VAL_NONE, (int32_t)offset, 1u, IR_MEM_NOWRAP);
    }

    return move_before_copy(block, copy, field);
}

// Read-only snapshots need only the fields that their consumers read
static int project_local_snapshot(IrFunc *f, IrBlock *block, IrInst *copy)
{
    IrSlotId slot = address_slot(f, copy->ops[0]);
    uint32_t uses = 0;
    uint32_t reads = 0;

    if (copy->op_count != 2u || slot == IR_SLOT_NONE || !f->slots[slot].is_copy_temp ||
        copy->u.copy.is_volatile ||
        f->values[copy->ops[0]].def_inst->u.slot.offset || address_slot(f, copy->ops[1]) == slot ||
        f->values[copy->ops[1]].type != IR_PTR16 || !is_near_space(copy->u.copy.src_as)) {
        return 0;
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *region = f->blocks[i];
        int after_copy = region != block && ir_block_dominates(f, block->id, region->id);

        for (const IrInst *inst = region->first; inst; inst = inst->next) {
            if (inst == copy) {
                after_copy = 1;
            } else if (inst->op == IR_INLINE_ASM ||
                       ((inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) &&
                        inst->u.slot.slot_id == slot)) {
                return 0;
            } else if (inst->op == IR_SLOT_ADDR && inst->u.slot.slot_id == slot) {
                uses += f->values[inst->result].use_count;
            } else if (inst->op == IR_LOAD && address_slot(f, inst->ops[0]) == slot) {
                int32_t offset = f->values[inst->ops[0]].def_inst->u.slot.offset;
                unsigned width = inst->u.mem.access_bytes;

                if (!after_copy || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                    !width || offset < 0 || (uint64_t)offset + width > copy->u.copy.size_bytes) {
                    return 0;
                }

                ++reads;
            }
        }
    }

    if (uses != 1u + reads) {
        return 0;
    }

    // Read each field at the original copy so later writes cannot affect it
    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *region = f->blocks[i];

        for (IrInst *inst = region->first, *next; inst; inst = next) {
            next = inst->next;

            if (inst->op == IR_LOAD && address_slot(f, inst->ops[0]) == slot) {
                uint32_t offset = (uint32_t)f->values[inst->ops[0]].def_inst->u.slot.offset;

                inst->ops[0] = copy_field_address(f, block, copy, copy->ops[1], copy->u.copy.src_as, offset);
                inst->u.mem.flags = 0;
                ir_block_remove(region, inst);
                ir_block_insert_before(block, copy, inst);
                f->values[inst->result].def_block = block->id;
            }
        }
    }

    ir_block_remove(block, copy);
    return 1;
}

// Capture small fields before returning or copying their bytes
static int split_local_copy(IrFunc *f, IrBlock *block, IrInst *copy)
{
    IrValId source = copy->ops[1];
    IrValId dest = copy->ops[0];
    const IrInst *local = f->values[source].def_inst;
    uint32_t size = copy->u.copy.size_bytes;
    IrValId words[4];

    if (copy->op_count != 2u || !size || size > 8u || copy->u.copy.is_volatile ||
        f->values[source].type != IR_PTR16 || !is_near_space(copy->u.copy.src_as) ||
        f->values[dest].type != IR_PTR16 || !is_near_space(copy->u.copy.dst_as)) {
        return 0;
    }

    if (local && local->op == IR_SLOT_ADDR) {
        const IrSlot *slot = &f->slots[local->u.slot.slot_id];

        if (slot->is_volatile || local->u.slot.offset < 0 || (uint64_t)local->u.slot.offset + size > slot->size) {
            return 0;
        }
    } else if (size > 4u) {
        return 0;
    }

    // Capture every field before writing. The two addresses may refer to the same object
    for (uint32_t off = 0; off < size; off += 2u) {
        IrValId at = copy_field_address(f, block, copy, source, copy->u.copy.src_as, off);
        uint8_t width = size - off >= 2u ? 2u : 1u;
        IrType type = width == 2u ? IR_U16 : IR_U8;

        words[off / 2u] = move_before_copy(block, copy, ir_build_load(f, block, type, AS_NONE, at,
                                                                     copy->u.copy.src_as, 0, width));
    }

    for (uint32_t off = 0; off < size; off += 2u) {
        IrValId at = copy_field_address(f, block, copy, dest, copy->u.copy.dst_as, off);
        uint8_t width = size - off >= 2u ? 2u : 1u;

        move_before_copy(block, copy, ir_build_store(f, block, at, words[off / 2u], copy->u.copy.dst_as, 0, width));
    }

    ir_block_remove(block, copy);
    return 1;
}

static int narrow_high_half_update(IrFunc *f, const Parser *p, IrBlock *block, IrInst *store)
{
    const IrInst *update = f->values[store->ops[1]].def_inst;
    const IrInst *load, *shift;
    const IrInst *base = f->values[store->ops[0]].def_inst;
    uint32_t width = store->u.mem.access_bytes;
    IrType type = width == 8u ? IR_U32 : IR_U16;
    IrValId address, high;
    IrInst *read, *rhs;
    uint64_t count;

    if ((width != 4u && width != 8u) || !p || !base || base->op != IR_SYM_ADDR ||
        base->type != IR_PTR16 || !base->u.sym.sym || base->u.sym.offset < 0 ||
        (uint64_t)base->u.sym.offset + width > ast_type_width(p, base->u.sym.sym->type) ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !update || (update->op != IR_ADD && update->op != IR_SUB) ||
        ir_type_bytes(update->type) != width) {
        return 0;
    }

    load = f->values[update->ops[0]].def_inst;
    shift = f->values[update->ops[1]].def_inst;

    if (!load || load->op != IR_LOAD || load->block_id != block->id ||
        load->ops[0] != store->ops[0] || load->u.mem.access_bytes != width ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !shift || shift->op != IR_SHL ||
        !is_const_val(f, shift->ops[1], &count) || count != width * 4u) {
        return 0;
    }

    for (const IrInst *inst = load->next; inst != store; inst = inst->next) {
        if (ir_op_has_side_effect(inst->op) && inst->op != IR_INLINE_MARK) {
            return 0;
        }
    }

    // The low half changes by zero and cannot carry or borrow into the high half
    address = copy_field_address(f, block, store, store->ops[0], store->addr_space, width / 2u);
    read = ir_build_load(f, block, type, AS_NONE, address, store->addr_space,
                         load->u.mem.flags, (uint8_t)(width / 2u));
    high = move_before_copy(block, store, read);
    rhs = ir_inst_create(f, IR_TRUNC, type, AS_NONE);
    rhs->ops[0] = shift->ops[0];
    rhs->op_count = 1u;
    ir_block_insert_before(block, store, rhs);
    f->values[rhs->result].def_block = block->id;

    store->ops[0] = address;
    store->ops[1] = insert_binary_before(f, block, store, update->op, type, high, rhs->result);
    store->u.mem.access_bytes = (uint8_t)(width / 2u);
    return 1;
}

// One open block in the dominator walk and the tables it puts back after its children
typedef struct {
    IrBlockId child;             // child being visited, IR_BLOCK_NONE once all are done
    uint32_t saved_count;
    uint32_t saved_rom;
    LoadEntry *saved_mem;
    uint32_t saved_mem_count;
} GvnDomFrame;

// Copy the loads this block was entered with before it first clears or drops any of them,
// since until then it only appends and leaving just has to put the old count back
static void keep_entry_loads(GvnCtx *gc, GvnDomFrame *frame)
{
    if (frame->saved_mem || frame->saved_mem_count == 0) {
        return;
    }

    frame->saved_mem = malloc(frame->saved_mem_count * sizeof *frame->saved_mem);

    if (!frame->saved_mem) {
        fputs("zicc: out of memory in gvn_walk_dom\n", stderr);
        exit(EXIT_FAILURE);
    }

    memcpy(frame->saved_mem, gc->mem_loads, frame->saved_mem_count * sizeof *frame->saved_mem);
}

// Keep dominating loads that no path between the immediate dominator and join can overwrite
static void invalidate_loads_before_join(GvnCtx *gc, const IrBlock *join, GvnDomFrame *frame)
{
    const IrFunc *f = gc->f;
    IrBlockId visited[64];
    uint32_t count = 0;
    uint32_t head = 0;
    uint32_t i;

    if (join->idom == IR_BLOCK_NONE || !join->pred_count) {
        keep_entry_loads(gc, frame);
        gc->mem_count = 0;
        return;
    }

    for (i = 0; i < join->pred_count; ++i) {
        IrBlockId pred = join->preds[i];
        uint32_t k;
        int seen = 0;

        if (pred == join->idom) {
            continue;
        }

        for (k = 0; k < count; ++k) {
            if (visited[k] == pred) {
                seen = 1;
                break;
            }
        }

        if (!seen) {
            if (count >= 64u) {
                keep_entry_loads(gc, frame);
                gc->mem_count = 0;
                return;
            }

            visited[count++] = pred;
        }
    }

    while (head < count) {
        const IrBlock *blk = f->blocks[visited[head++]];

        if (!ir_block_dominates(f, join->idom, blk->id)) {
            keep_entry_loads(gc, frame);
            gc->mem_count = 0;
            return;
        }

        for (i = 0; i < blk->pred_count; ++i) {
            IrBlockId pred = blk->preds[i];
            uint32_t k;
            int seen = 0;

            if (pred == join->idom) {
                continue;
            }

            for (k = 0; k < count; ++k) {
                if (visited[k] == pred) {
                    seen = 1;
                    break;
                }
            }

            if (!seen) {
                if (count >= 64u) {
                    keep_entry_loads(gc, frame);
                    gc->mem_count = 0;
                    return;
                }

                visited[count++] = pred;
            }
        }
    }

    int is_loop_header = 0;

    for (i = 0; i < count; ++i) {
        if (visited[i] == join->id) {
            is_loop_header = 1;
            break;
        }
    }

    for (i = 0; i < count && gc->mem_count > 0; ++i) {
        const IrBlock *blk = f->blocks[visited[i]];
        const IrInst *inst;

        for (inst = blk->first; inst && gc->mem_count > 0; inst = inst->next) {
            if (inst->op == IR_LOAD) {
                if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    keep_entry_loads(gc, frame);
                    gc->mem_count = 0;
                    return;
                }

                continue;
            }

            if (inst->op == IR_STORE) {
                uint8_t bytes;
                IrValId store_ptr;

                if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    keep_entry_loads(gc, frame);
                    gc->mem_count = 0;
                    return;
                }

                store_ptr = gvn_remap_resolve(gc, inst->ops[0]);

                if (is_loop_header && !ir_resolve_sym_root(f, store_ptr)) {
                    const IrValue *pv = &f->values[store_ptr];

                    if (pv->is_param || !pv->def_inst || pv->def_inst->op != IR_SLOT_ADDR) {
                        keep_entry_loads(gc, frame);
                        gc->mem_count = 0;
                        return;
                    }
                }

                bytes = inst->u.mem.access_bytes
                            ? inst->u.mem.access_bytes
                            : (uint8_t)ir_type_bytes(f->values[inst->ops[1]].type);
                keep_entry_loads(gc, frame);
                load_invalidate_alias(gc, gc->mem_loads, &gc->mem_count, store_ptr, bytes);
                continue;
            }

            if (is_gvn_pure(inst) || inst->op == IR_BR || inst->op == IR_COND_BR ||
                inst->op == IR_SWITCH) {
                continue;
            }

            keep_entry_loads(gc, frame);
            gc->mem_count = 0;
            return;
        }
    }
}

// Value-number one block and remember what to undo before its siblings run
static void gvn_enter_block(GvnCtx *gc, IrBlockId bid, GvnDomFrame *frame)
{
    IrBlock *b = gc->f->blocks[bid];
    IrInst *inst = b->first;
    int do_cse = !(gc->p && gc->p->no_value_reuse);
    int do_divmod = !(gc->p && gc->p->no_divmod_reuse);
    struct {
        IrValId ptr;
        uint8_t bytes;
        IrInst *inst;
    } blk_stores[16];
    uint32_t blk_store_count = 0;
    const IrInst *slot_read = NULL;

    frame->saved_count = gc->count;
    frame->saved_rom = gc->rom_count;
    frame->saved_mem = NULL;
    frame->saved_mem_count = gc->mem_count; // sibling blocks must see the parent's exact exit loads

    // A join can inherit dominating loads that intervening paths cannot overwrite
    if (bid == 0) {
        keep_entry_loads(gc, frame);
        gc->mem_count = 0;
    } else if (gc->mem_count && b->pred_count != 1u) {
        invalidate_loads_before_join(gc, b, frame);
    }

    while (inst) {
        IrInst *next = inst->next;

        gvn_resolve_inst_operands(gc, inst);

        if (do_cse && inst->op == IR_CMP && fold_incoming_equality(gc->f, b, inst)) {
            gc->changed = 1;
        }

        if (do_divmod && pair_divmod(gc, inst)) {
            gc->changed = 1;
            inst = next;
            continue;
        }

        // Sound non-volatile load CSE, store-to-load forwarding, and intra-block DSE
        if (inst->op == IR_LOAD) {
            if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                slot_read = NULL;
                blk_store_count = 0;
            } else {
                uint8_t bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                                         : (uint8_t)ir_type_bytes(inst->type);
                int is_rom = (gc->f->values[inst->ops[0]].addr_space == AS_ROM);
                IrValId hit = IR_VAL_NONE;

                if (do_cse) {
                    hit = is_rom ? load_find(gc->f, gc->rom_loads, gc->rom_count,
                                             inst->ops[0], bytes, inst->type)
                                 : load_find(gc->f, gc->mem_loads, gc->mem_count,
                                             inst->ops[0], bytes, inst->type);
                }

                if (!hit && do_cse && !is_rom) {
                    hit = forward_slot_store(gc->f, inst, bytes);
                }

                if (!hit && do_cse && !is_rom && bytes == 2u) {
                    hit = reuse_stored_word(gc, b, inst);
                }

                if (!hit && do_cse && bytes == 1u && inst->type == IR_U8) {
                    hit = reuse_word_byte(gc, b, inst, is_rom);
                }

                if (hit != IR_VAL_NONE) {
                    gvn_record_remap(gc, inst->result, hit);
                    gc->changed = 1;
                } else {
                    uint32_t sk;
                    uint32_t sout = 0;

                    for (sk = 0; sk < blk_store_count; ++sk) {
                        if (!mem_access_may_alias(gc, blk_stores[sk].ptr, blk_stores[sk].bytes,
                                                  inst->ops[0], bytes)) {
                            blk_stores[sout++] = blk_stores[sk];
                        }
                    }

                    blk_store_count = sout;

                    if (do_cse) {
                        if (is_rom) {
                            load_push(&gc->rom_loads, &gc->rom_count, &gc->rom_cap,
                                      inst->ops[0], bytes, inst->type, inst->result);
                        } else {
                            load_push(&gc->mem_loads, &gc->mem_count, &gc->mem_cap,
                                      inst->ops[0], bytes, inst->type, inst->result);
                        }
                    }
                }
            }
        } else if (inst->op == IR_SLOT_LOAD) {
            IrValId stored = IR_VAL_NONE;

            if (do_cse && !inst->u.slot.mem_flags) {
                stored = forward_slot_store(gc->f, inst, (uint8_t)ir_type_bytes(inst->type));
            }

            if (stored != IR_VAL_NONE) {
                gvn_record_remap(gc, inst->result, stored);
                gc->changed = 1;
                inst = next;
                continue;
            }

            // A pointer store may have supplied this stack read
            blk_store_count = 0;

            if (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                slot_read = NULL;
            } else if (do_cse && slot_read && slot_read->type == inst->type &&
                       slot_read->addr_space == inst->addr_space &&
                       slot_read->u.slot.slot_id == inst->u.slot.slot_id &&
                       slot_read->u.slot.offset == inst->u.slot.offset) {
                gvn_record_remap(gc, inst->result, slot_read->result);
                gc->changed = 1;
            } else {
                slot_read = inst;
            }
        } else if (inst->op == IR_STORE) {
            if (do_cse && (!gc->p || !gc->p->no_strength_reduction) &&
                narrow_high_half_update(gc->f, gc->p, b, inst)) {
                gc->changed = 1;
            }

            IrType vt = gc->f->values[inst->ops[1]].type;
            uint8_t bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                                     : (uint8_t)ir_type_bytes(vt);

            slot_read = NULL;

            if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                keep_entry_loads(gc, frame);
                gc->mem_count = 0;
                blk_store_count = 0;
            } else {
                uint32_t sk;
                uint32_t sout = 0;
                int replaced = 0;

                if (do_cse) {
                    for (sk = 0; sk < blk_store_count; ++sk) {
                        if (!replaced && blk_stores[sk].ptr == inst->ops[0] &&
                            blk_stores[sk].bytes == bytes) {
                            ir_block_remove(b, blk_stores[sk].inst);
                            blk_stores[sk].inst = inst;
                            blk_stores[sout++] = blk_stores[sk];
                            replaced = 1;
                            gc->changed = 1;
                        } else if (!mem_access_may_alias(gc, blk_stores[sk].ptr,
                                                         blk_stores[sk].bytes,
                                                         inst->ops[0], bytes)) {
                            blk_stores[sout++] = blk_stores[sk];
                        }
                    }

                    blk_store_count = sout;

                    if (!replaced && blk_store_count < 16u) {
                        blk_stores[blk_store_count].ptr = inst->ops[0];
                        blk_stores[blk_store_count].bytes = bytes;
                        blk_stores[blk_store_count].inst = inst;
                        ++blk_store_count;
                    }
                } else {
                    blk_store_count = 0;
                }

                keep_entry_loads(gc, frame);
                load_invalidate_alias(gc, gc->mem_loads, &gc->mem_count, inst->ops[0], bytes);

                if (do_cse) {
                    load_push(&gc->mem_loads, &gc->mem_count, &gc->mem_cap,
                              inst->ops[0], bytes, vt, inst->ops[1]);
                }
            }
        } else if (inst->op == IR_CALL || inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
                   inst->op == IR_BITFIELD_SET || inst->op == IR_BITFIELD_GET ||
                   inst->op == IR_INLINE_ASM || inst->op == IR_SLOT_STORE) {
            slot_read = NULL;
            keep_entry_loads(gc, frame);
            gc->mem_count = 0;
            blk_store_count = 0;

            if (inst->op == IR_MEMCPY && (!gc->p || (!gc->p->no_body_optimizations && !gc->p->no_copy_selection)) &&
                split_local_copy(gc->f, b, inst)) {
                gc->changed = 1;
                inst = next;
                continue;
            }
        }

        // Binary32 truncation through __fix32 has no floating-point environment effects
        int pure_conversion = inst->op == IR_FTOI && ir_type_bytes(inst->type) <= 4u &&
                              gc->f->values[inst->ops[0]].type == IR_F32;

        if (do_cse && (is_gvn_pure(inst) || pure_conversion) && inst->result != IR_VAL_NONE) {
            GvnEntry key;
            const GvnEntry *hit;
            IrValId low_byte = zero_extended_low_byte(gc->f, inst);

            build_gvn_key(inst, &key);
            if (low_byte != IR_VAL_NONE) {
                key.op0 = low_byte;
                key.extra0 = 0xffu;
            }

            hit = gvn_find(gc, &key);

            // A nearby field can step from a shared word address with the same modular result
            if (!hit && inst->op == IR_PTR_ADD && inst->type == IR_PTR16 && inst->op_count == 2u &&
                inst->u.ptr_add.imm_offset > 0 &&
                !(inst->u.ptr_add.flags & IR_MEM_NOWRAP)) {
                const IrInst *symbol = gc->f->values[inst->ops[0]].def_inst;
                GvnEntry base_key = key;
                const GvnEntry *base;

                base_key.extra0 = 0;
                base = gvn_find(gc, &base_key);

                const IrKnown *placement = &gc->f->values[inst->ops[0]].known;
                const IrKnown *index = &gc->f->values[inst->ops[1]].known;
                uint64_t last = (uint64_t)placement->umax + (uint64_t)index->umax * inst->u.ptr_add.scale +
                                (uint32_t)inst->u.ptr_add.imm_offset;

                if ((!placement->valid || !index->valid || last > UINT16_MAX) &&
                    symbol && symbol->op == IR_SYM_ADDR && symbol->addr_space == AS_NEAR &&
                    base && base->inst->block_id == bid && gc->f->values[base->result].use_count >= 2u) {
                    inst->ops[0] = base->result;
                    inst->ops[1] = IR_VAL_NONE;
                    inst->op_count = 1u;
                    inst->u.ptr_add.scale = 1u;
                    build_gvn_key(inst, &key);
                    hit = gvn_find(gc, &key);
                    gc->changed = 1;
                }
            }

            // A loop can fold a far byte offset into [$dp],Y and build the full address after it exits
            if (hit && inst->op == IR_PTR_ADD && inst->type == IR_PTR24 && inst->op_count == 2u &&
                inst->u.ptr_add.scale == 1u && inst->u.ptr_add.imm_offset == 0 &&
                gc->f->values[inst->ops[1]].type == IR_U16 && hit->inst &&
                gc->f->blocks[hit->inst->block_id]->loop_depth > b->loop_depth) {
                hit = NULL;
            }

            // Avoid cross-block GVN of positive constant-offset ptr_add (free in addressing modes locally)
            if (hit && !(inst->op == IR_PTR_ADD && inst->op_count == 1u &&
                         inst->u.ptr_add.imm_offset > 0 &&
                         hit->inst && hit->inst->block_id != bid)) {
                gvn_record_remap(gc, inst->result, hit->result);
                gc->changed = 1;
            } else if (!(inst->op == IR_PTR_ADD && inst->op_count == 1u &&
                         inst->u.ptr_add.imm_offset > 0 && hit)) {
                gvn_push(gc, &key);
            }
        }

        inst = next;
    }

    if (do_cse && store_on_changed_arm(gc, b)) {
        gc->changed = 1;
    }

    frame->child = gc->dom_first_child[bid];
}

// Drop a finished block's values so the next sibling starts from the parent's state
static void gvn_leave_block(GvnCtx *gc, GvnDomFrame *frame)
{
    gvn_pop_to(gc, frame->saved_count);
    gc->rom_count = frame->saved_rom;
    gc->mem_count = frame->saved_mem_count;

    if (frame->saved_mem) {
        memcpy(gc->mem_loads, frame->saved_mem, frame->saved_mem_count * sizeof *frame->saved_mem);
        free(frame->saved_mem);
    }
}

// Visit the dominator tree in preorder with a heap stack, since a long if-goto chain
// makes the tree thousands of blocks deep and recursion would overflow the C stack
static void gvn_walk_dom(GvnCtx *gc, IrBlockId root)
{
    GvnDomFrame *frames = malloc(sizeof *frames);
    uint32_t depth = 1;
    uint32_t cap = 1;

    if (!frames) {
        fputs("zicc: out of memory in gvn_walk_dom\n", stderr);
        exit(EXIT_FAILURE);
    }

    gvn_enter_block(gc, root, &frames[0]);

    while (depth > 0) {
        IrBlockId child = frames[depth - 1].child;

        // All children are done, so undo this block and move its parent to the next sibling
        if (child == IR_BLOCK_NONE) {
            gvn_leave_block(gc, &frames[depth - 1]);
            --depth;

            if (depth > 0) {
                frames[depth - 1].child = gc->dom_next_sibling[frames[depth - 1].child];
            }

            continue;
        }

        if (depth == cap) {
            GvnDomFrame *grown = realloc(frames, cap * 2u * sizeof *frames);

            if (!grown) {
                fputs("zicc: out of memory in gvn_walk_dom\n", stderr);
                exit(EXIT_FAILURE);
            }

            frames = grown;
            cap *= 2u;
        }

        gvn_enter_block(gc, child, &frames[depth]);
        ++depth;
    }

    free(frames);
}

static int is_carry_cond_byte(const IrFunc *f, IrValId cond)
{
    const IrValue *v;
    const IrInst *d;

    if (cond == IR_VAL_NONE || cond >= f->value_count) {
        return 0;
    }

    v = &f->values[cond];

    if (v->is_param || !v->def_inst) {
        return ir_type_bytes(v->type) == 1u;
    }

    d = v->def_inst;

    if (d->op == IR_BOOL && d->op_count == 1u) {
        return ir_type_bytes(f->values[d->ops[0]].type) == 1u;
    }

    if (d->op == IR_CMP && d->op_count == 2u) {
        IrCmpPred pr = d->u.cmp.pred;

        if (ir_type_bytes(f->values[d->ops[0]].type) != 1u ||
            ir_type_bytes(f->values[d->ops[1]].type) != 1u) {
            return 0;
        }

        if (pr == IR_CMP_UGE || pr == IR_CMP_UGT || pr == IR_CMP_ULT ||
            pr == IR_CMP_ULE || pr == IR_CMP_EQ || pr == IR_CMP_NE) {
            uint64_t c0 = 0;
            uint64_t c1 = 0;
            int has_c0 = is_const_val(f, d->ops[0], &c0);
            int has_c1 = is_const_val(f, d->ops[1], &c1);

            if (pr == IR_CMP_UGE || pr == IR_CMP_ULE) {
                return 1;
            }

            if (pr == IR_CMP_UGT && has_c1 && (c1 & 0xFFu) < 255u) {
                return 1;
            }

            if (pr == IR_CMP_ULT && has_c1 && (c1 & 0xFFu) > 0u) {
                return 1;
            }

            if ((pr == IR_CMP_EQ || pr == IR_CMP_NE) &&
                ((has_c1 && (c1 & 0xFFu) == 0u) || (has_c0 && (c0 & 0xFFu) == 0u))) {
                return 1;
            }
        }
    }

    return ir_type_bytes(v->type) == 1u;
}

static int is_small_pow2_mask(uint64_t v)
{
    return v != 0ULL && v <= 128ULL && (v & (v - 1ULL)) == 0ULL;
}

static IrValId before_zero_extension(const IrFunc *f, IrValId value)
{
    const IrInst *def = f->values[value].def_inst;

    while (def && def->op == IR_ZEXT) {
        value = def->ops[0];
        def = f->values[value].def_inst;
    }

    return value;
}

// Apply a constant offset on each incoming edge when all the choices are already known
static int fold_constant_phi_offset(IrFunc *f, IrBlock *block, IrInst *inst)
{
    IrValId param;
    uint64_t k;
    uint32_t index;
    uint32_t i;
    int left = 0;

    if ((inst->op != IR_ADD && inst->op != IR_SUB) || !ir_type_is_int(inst->type) ||
        !block->pred_count) {
        return 0;
    }

    if (!is_const_val(f, inst->ops[1], &k)) {
        if (!is_const_val(f, inst->ops[0], &k)) {
            return 0;
        }

        left = 1;
    }

    param = inst->ops[left];

    if (!f->values[param].is_param || f->values[param].def_block != block->id ||
        f->values[param].type != inst->type || f->values[param].use_count != 1u) {
        return 0;
    }

    index = f->values[param].def_param_index;

    for (i = 0; i < block->pred_count; ++i) {
        const IrInst *end = f->blocks[block->preds[i]]->last;
        uint64_t value;

        if (end->op != IR_BR || end->u.br.args.count <= index ||
            !is_const_val(f, end->u.br.args.items[index], &value)) {
            return 0;
        }
    }

    for (i = 0; i < block->pred_count; ++i) {
        IrBlock *pred = f->blocks[block->preds[i]];
        IrValId *arg = &pred->last->u.br.args.items[index];
        uint64_t value = f->values[*arg].def_inst->u.imm.u64;
        uint64_t result = inst->op == IR_ADD ? value + k : left ? k - value : value - k;

        *arg = insert_const_before(f, pred, pred->last, inst->type, result)->result;
    }

    ir_func_replace_all_uses(f, inst->result, param);
    ir_block_remove(block, inst);
    f->values[param].known.valid = 0;
    return 1;
}

// The arguments one predecessor passes to block, or NULL when the edge is not a plain branch
static const IrValList *edge_args_into(const IrFunc *f, IrBlockId pred, IrBlockId block)
{
    const IrInst *end = f->blocks[pred]->last;

    if (!end) {
        return NULL;
    }

    if (end->op == IR_BR && end->u.br.target == block) {
        return &end->u.br.args;
    }

    if (end->op == IR_COND_BR && end->u.cond_br.true_target != end->u.cond_br.false_target) {
        if (end->u.cond_br.true_target == block) {
            return &end->u.cond_br.true_args;
        }

        if (end->u.cond_br.false_target == block) {
            return &end->u.cond_br.false_args;
        }
    }

    return NULL;
}

static int same_operand(const IrFunc *f, IrValId a, IrValId b)
{
    uint64_t ka;
    uint64_t kb;

    if (a == b) {
        return 1;
    }

    return is_const_val(f, a, &ka) && is_const_val(f, b, &kb) && ka == kb &&
           f->values[a].type == f->values[b].type;
}

// x and col both arrive as parameters of one block, and every edge passes col = x >> 8,
// so x >> 8 anywhere that block dominates is just col
static int reuse_param_of_op(IrFunc *f, IrBlock *home, IrInst *inst)
{
    IrBlock *block;
    IrValId param;
    IrValId other;
    uint32_t index;
    int side;

    if (inst->op != IR_ADD && inst->op != IR_SUB && inst->op != IR_AND && inst->op != IR_OR &&
        inst->op != IR_XOR && inst->op != IR_SHL && inst->op != IR_LSHR && inst->op != IR_ASHR &&
        inst->op != IR_MUL) {
        return 0;
    }

    if (inst->op_count != 2u || !ir_type_is_int(inst->type)) {
        return 0;
    }

    for (side = 0; side < 2; ++side) {
        param = inst->ops[side];
        other = inst->ops[1 - side];

        if (param == IR_VAL_NONE || param >= f->value_count || !f->values[param].is_param ||
            f->values[param].def_block >= f->block_count) {
            continue;
        }

        // Every use of a parameter sits where its block dominates, so col is in scope there too
        block = f->blocks[f->values[param].def_block];

        if (!block->pred_count) {
            continue;
        }

        // The other operand must mean the same thing on every edge, so it may not be a parameter here
        if (other == IR_VAL_NONE || other >= f->value_count ||
            (f->values[other].is_param && f->values[other].def_block == block->id)) {
            continue;
        }

        index = f->values[param].def_param_index;

        for (uint32_t j = 0; j < block->param_count; ++j) {
            IrValId candidate = block->params[j];
            int matches = 1;

            if (j == index || f->values[candidate].type != inst->type) {
                continue;
            }

            for (uint32_t i = 0; i < block->pred_count && matches; ++i) {
                const IrValList *args = edge_args_into(f, block->preds[i], block->id);
                const IrInst *def;

                if (!args || args->count <= index || args->count <= j) {
                    matches = 0;
                    break;
                }

                def = f->values[args->items[j]].def_inst;

                if (f->values[args->items[j]].is_param || !def || def->op != inst->op ||
                    def->type != inst->type || def->op_count != 2u ||
                    def->ops[side] != args->items[index] || !same_operand(f, def->ops[1 - side], other)) {
                    matches = 0;
                }
            }

            if (matches) {
                ir_func_replace_all_uses(f, inst->result, candidate);
                ir_block_remove(home, inst);
                f->values[candidate].known.valid = 0;
                return 1;
            }
        }
    }

    return 0;
}

typedef struct {
    IrValId input;
    uint32_t lower;
    uint32_t upper;
    uint32_t sign_bit;
} WordInterval;

static int comparison_interval(const IrFunc *f, const IrInst *cmp, WordInterval *range)
{
    uint64_t k;
    IrCmpPred pred;
    int constant_on_left;
    int lower_bound;
    int inclusive;
    IrType type;

    if (!cmp || cmp->op != IR_CMP || cmp->u.cmp.pred < IR_CMP_ULT) {
        return 0;
    }

    constant_on_left = !is_const_val(f, cmp->ops[1], &k);

    if (constant_on_left && !is_const_val(f, cmp->ops[0], &k)) {
        return 0;
    }

    range->input = cmp->ops[constant_on_left];
    type = f->values[range->input].type;

    if (type != IR_I16 && type != IR_U16) {
        return 0;
    }

    pred = cmp->u.cmp.pred;
    range->sign_bit = pred >= IR_CMP_SLT ? 0x8000u : 0u;
    k = (uint16_t)k ^ range->sign_bit;
    lower_bound = pred == IR_CMP_SGE || pred == IR_CMP_SGT || pred == IR_CMP_UGE || pred == IR_CMP_UGT;
    inclusive = pred == IR_CMP_SGE || pred == IR_CMP_SLE || pred == IR_CMP_UGE || pred == IR_CMP_ULE;

    // Keep the upper endpoint exclusive so 65536 represents the end of the word range
    if (lower_bound != constant_on_left) {
        range->lower = (uint32_t)k + !inclusive;
        range->upper = 65536u;
    } else {
        range->lower = 0;
        range->upper = (uint32_t)k + inclusive;
    }

    return 1;
}

static int fold_word_interval(IrFunc *f, IrBlock *head)
{
    IrInst *branch = head->last;
    IrBlock *rhs;
    IrInst *jump;
    IrInst *cmp;
    IrInst *inst;
    WordInterval a;
    WordInterval b;
    uint64_t skipped;
    IrBlockId join;
    int invert;
    uint32_t lower;
    uint32_t upper;
    uint32_t count;
    IrValId input;
    IrType type;

    if (!branch || branch->op != IR_COND_BR ||
        !comparison_interval(f, f->values[branch->ops[0]].def_inst, &a)) {
        return 0;
    }

    if (!branch->u.cond_br.true_args.count && branch->u.cond_br.false_args.count == 1u &&
        is_const_val(f, branch->u.cond_br.false_args.items[0], &skipped) && skipped == 0u) {
        rhs = f->blocks[branch->u.cond_br.true_target];
        join = branch->u.cond_br.false_target;
        invert = 0;
    } else if (!branch->u.cond_br.false_args.count && branch->u.cond_br.true_args.count == 1u &&
               is_const_val(f, branch->u.cond_br.true_args.items[0], &skipped) && skipped == 1u) {
        rhs = f->blocks[branch->u.cond_br.false_target];
        join = branch->u.cond_br.true_target;
        invert = 1;
    } else {
        return 0;
    }

    jump = rhs->last;

    if (rhs == head || rhs->pred_count != 1u || !jump || jump->op != IR_BR ||
        jump->u.br.target != join || jump->u.br.args.count != 1u) {
        return 0;
    }

    cmp = f->values[jump->u.br.args.items[0]].def_inst;

    if (!comparison_interval(f, cmp, &b) || a.input != b.input || a.sign_bit != b.sign_bit ||
        cmp->block_id != rhs->id || f->values[cmp->result].use_count != 1u) {
        return 0;
    }

    // Both comparisons will run even on the path that previously skipped the second
    for (inst = rhs->first; inst != jump; inst = inst->next) {
        if (inst != cmp && inst->op != IR_CONST) {
            return 0;
        }
    }

    if (invert) {
        // An OR is false on the intersection of the two false intervals
        WordInterval *ranges[2] = {&a, &b};

        for (unsigned i = 0; i < 2u; ++i) {
            WordInterval *range = ranges[i];

            if (range->lower == 0u) {
                range->lower = range->upper;
                range->upper = 65536u;
            } else {
                range->upper = range->lower;
                range->lower = 0u;
            }
        }
    }

    lower = a.lower > b.lower ? a.lower : b.lower;
    upper = a.upper < b.upper ? a.upper : b.upper;
    count = upper > lower ? upper - lower : 0u;
    input = a.input;
    type = f->values[input].type;
    lower ^= a.sign_bit;

    if (count == 0 || count == 65536u) {
        jump->u.br.args.items[0] = insert_const_before(f, rhs, jump, IR_I1, (count != 0) != invert)->result;
    } else if (count == 1u || count == 65535u) {
        uint32_t endpoint = count == 1u ? lower : lower - 1u;

        cmp->ops[0] = input;
        cmp->ops[1] = insert_const_before(f, rhs, cmp, type, endpoint)->result;
        cmp->u.cmp.pred = (count == 1u) != invert ? IR_CMP_EQ : IR_CMP_NE;
    } else {
        if (lower) {
            IrValId offset = insert_const_before(f, rhs, cmp, type, (uint16_t)(0u - lower))->result;
            IrInst *add = ir_inst_create(f, IR_ADD, type, AS_NONE);

            add->ops[0] = input;
            add->ops[1] = offset;
            add->op_count = 2;
            ir_block_insert_before(rhs, cmp, add);
            f->values[add->result].def_block = rhs->id;
            input = add->result;
        }

        cmp->ops[0] = input;
        cmp->ops[1] = insert_const_before(f, rhs, cmp, type, count)->result;
        cmp->u.cmp.pred = invert ? IR_CMP_UGE : IR_CMP_ULT;
    }

    ir_block_remove(head, branch);
    ir_build_br(f, head, rhs->id, NULL, 0);
    return 1;
}

typedef struct {
    IrValId index;
    uint16_t offset, limit;
    int invert;
} RangeBit;

static int same_order_operand(const IrFunc *f, const IrBlock *head, IrValId a, IrValId b)
{
    const IrInst *first = f->values[a].def_inst;
    const IrInst *second = f->values[b].def_inst;
    uint16_t left_off, right_off;

    if (a == b) {
        return 1;
    }

    if (!first || !second || first->op != IR_LOAD || second->op != IR_LOAD ||
        first->block_id != head->id || first->type != second->type ||
        first->u.mem.access_bytes != 2u || second->u.mem.access_bytes != 2u ||
        ((first->u.mem.flags | second->u.mem.flags) & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[first->ops[0]].type != IR_PTR16 || f->values[second->ops[0]].type != IR_PTR16 ||
        f->values[first->ops[0]].addr_space != f->values[second->ops[0]].addr_space ||
        near_address_base(f, first->ops[0], &left_off) != near_address_base(f, second->ops[0], &right_off) ||
        left_off != right_off) {
        return 0;
    }

    for (const IrInst *inst = first->next; inst != head->last; inst = inst->next) {
        if (ir_op_has_side_effect(inst->op) ||
            (inst->op == IR_LOAD && (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
            return 0;
        }
    }

    return 1;
}

// Check equality once when the original code checks both directions of a word comparison
static int test_word_equality_first(IrFunc *f, IrBlock *head)
{
    IrInst *branch = head->last;
    IrInst *first, *second, *next;
    IrBlock *other;
    IrCmpPred opposite;
    IrBlockId unequal;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count || branch->u.cond_br.true_target == branch->u.cond_br.false_target) {
        return 0;
    }

    first = f->values[branch->ops[0]].def_inst;

    if (!first || first->op != IR_CMP || first->block_id != head->id || f->values[first->result].use_count != 1u ||
        !ir_type_is_int(f->values[first->ops[0]].type) || ir_type_bytes(f->values[first->ops[0]].type) != 2u) {
        return 0;
    }

    switch (first->u.cmp.pred) {
    case IR_CMP_SGT:
        opposite = IR_CMP_SLT;
        break;
    case IR_CMP_SLT:
        opposite = IR_CMP_SGT;
        break;
    case IR_CMP_UGT:
        opposite = IR_CMP_ULT;
        break;
    case IR_CMP_ULT:
        opposite = IR_CMP_UGT;
        break;
    default:
        return 0;
    }

    other = f->blocks[branch->u.cond_br.false_target];
    next = other->last;

    if (other == head || other->pred_count != 1u || !next || next->op != IR_COND_BR ||
        next->u.cond_br.true_args.count || next->u.cond_br.false_args.count ||
        next->u.cond_br.true_target == other->id || next->u.cond_br.false_target == other->id) {
        return 0;
    }

    second = f->values[next->ops[0]].def_inst;

    if (!second || second->op != IR_CMP || second->block_id != other->id ||
        second->u.cmp.pred != opposite || f->values[second->result].use_count != 1u ||
        !same_order_operand(f, head, first->ops[0], second->ops[0]) ||
        !same_order_operand(f, head, first->ops[1], second->ops[1])) {
        return 0;
    }

    for (const IrInst *inst = other->first; inst != next; inst = inst->next) {
        uint32_t uses = 0;

        if (inst != second && inst->op != IR_CONST && inst->op != IR_PTR_ADD &&
            (inst->op != IR_LOAD || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
            return 0;
        }

        // Every definition skipped by the equal edge must be local to the second test
        for (const IrInst *use = inst->next; use; use = use->next) {
            if (ir_inst_uses_value(use, inst->result)) {
                ++uses;
            }
        }

        if (uses != f->values[inst->result].use_count) {
            return 0;
        }
    }

    unequal = branch->u.cond_br.true_target;
    branch->u.cond_br.true_target = next->u.cond_br.false_target;
    next->u.cond_br.false_target = unequal;
    first->u.cmp.pred = IR_CMP_EQ;
    second->ops[0] = first->ops[0];
    second->ops[1] = first->ops[1];
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

// Remember the blocks a word test rewrite touched, since their edge lists are now out of date
static void mark_word_test_blocks(const IrFunc *f, const IrBlock *head, uint8_t *stale)
{
    const IrInst *branch = head->last;
    const IrBlock *other = f->blocks[branch->u.cond_br.false_target];

    stale[head->id] = 1;
    stale[other->id] = 1;
    stale[branch->u.cond_br.true_target] = 1;       // now entered from head
    stale[other->last->u.cond_br.false_target] = 1; // now entered from the second test
}

// Rewrite the later word tests in the same pass, so a chain of x > y / x < y pairs needs
// one optimizer round instead of one round per pair. Edges are only rebuilt afterwards, so
// skip a test whose second block an earlier rewrite touched and leave it for the next round
static void test_later_word_equalities(IrFunc *f, uint32_t first_head, uint32_t nb)
{
    uint8_t *stale = calloc(nb, sizeof *stale);
    uint32_t i;

    if (!stale) {
        fputs("zicc: out of memory in ir_gvn_optimize\n", stderr);
        exit(EXIT_FAILURE);
    }

    mark_word_test_blocks(f, f->blocks[first_head], stale);

    for (i = first_head + 1u; i < nb; ++i) {
        IrBlock *head = f->blocks[i];
        const IrInst *branch = head->last;

        if (!head->reachable || !branch || branch->op != IR_COND_BR ||
            branch->u.cond_br.false_target >= nb || stale[branch->u.cond_br.false_target]) {
            continue;
        }

        if (test_word_equality_first(f, head)) {
            mark_word_test_blocks(f, head, stale);
        }
    }

    free(stale);
}

static int range_bit(const IrFunc *f, IrValId id, RangeBit *out)
{
    const IrInst *extend = f->values[id].def_inst;
    const IrInst *cmp, *bias;
    uint64_t limit, offset;

    if (!extend || extend->op != IR_ZEXT || ir_type_bytes(extend->type) != 2u) {
        return 0;
    }

    cmp = f->values[extend->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP ||
        (cmp->u.cmp.pred != IR_CMP_ULT && cmp->u.cmp.pred != IR_CMP_UGE) ||
        !is_const_val(f, cmp->ops[1], &limit)) {
        return 0;
    }

    bias = f->values[cmp->ops[0]].def_inst;

    if (!bias || bias->op != IR_ADD || ir_type_bytes(bias->type) != 2u ||
        !is_const_val(f, bias->ops[1], &offset) || ir_type_bytes(f->values[bias->ops[0]].type) != 2u) {
        return 0;
    }

    *out = (RangeBit){bias->ops[0], (uint16_t)offset, (uint16_t)limit, cmp->u.cmp.pred == IR_CMP_UGE};
    return 1;
}

// A check against a sum of two range bits can compare memory with a constant on each interval
static int select_range_check(IrFunc *f, IrBlock *block)
{
    IrInst *branch = block->last;
    IrInst *cmp, *load;
    const IrInst *sum, *base;
    RangeBit a, b;
    IrValId expected;
    uint32_t boundaries[6], ends[5], count = 0;
    uint16_t values[5];
    uint64_t constant;
    IrBlock *select = block;

    if (!block->loop_depth || !branch || branch->op != IR_COND_BR) {
        return 0;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP || cmp->block_id != block->id ||
        cmp->u.cmp.pred != IR_CMP_NE || f->values[cmp->result].use_count != 1u) {
        return 0;
    }

    load = f->values[cmp->ops[0]].def_inst;
    expected = cmp->ops[1];

    if (!load || load->op != IR_LOAD || load->block_id != block->id ||
        load->u.mem.access_bytes != 2u || load->type != IR_U16 ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u || f->values[expected].use_count != 1u) {
        return 0;
    }

    sum = f->values[expected].def_inst;

    if (sum && sum->op == IR_ZEXT && ir_type_bytes(f->values[sum->ops[0]].type) == 2u) {
        sum = f->values[sum->ops[0]].def_inst;
    }

    if (!sum || sum->op != IR_ADD || ir_type_bytes(sum->type) != 2u || !range_bit(f, sum->ops[1], &a)) {
        return 0;
    }

    base = f->values[sum->ops[0]].def_inst;

    if (!base || base->op != IR_ADD || ir_type_bytes(base->type) != 2u ||
        !is_const_val(f, base->ops[1], &constant) || !range_bit(f, base->ops[0], &b) ||
        a.index != b.index) {
        return 0;
    }

    for (const IrInst *inst = load->next; inst != branch; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_ADD && inst->op != IR_CMP && inst->op != IR_ZEXT) {
            return 0;
        }
    }

    boundaries[0] = 0;
    boundaries[1] = (uint16_t)(0u - a.offset);
    boundaries[2] = (uint16_t)(a.limit - a.offset);
    boundaries[3] = (uint16_t)(0u - b.offset);
    boundaries[4] = (uint16_t)(b.limit - b.offset);
    boundaries[5] = 65536u;

    for (unsigned i = 1; i < 5u; ++i) {
        uint32_t point = boundaries[i];
        unsigned j = i;

        while (j && point < boundaries[j - 1u]) {
            boundaries[j] = boundaries[j - 1u];
            --j;
        }

        boundaries[j] = point;
    }

    for (unsigned i = 0; i < 5u; ++i) {
        uint32_t point = boundaries[i];
        uint16_t value;

        if (point == boundaries[i + 1u]) {
            continue;
        }

        value = (uint16_t)(constant + (((uint16_t)(point + a.offset) < a.limit) != a.invert) +
                          (((uint16_t)(point + b.offset) < b.limit) != b.invert));

        if (!count || values[count - 1u] != value) {
            values[count++] = value;
        }

        ends[count - 1u] = boundaries[i + 1u];
    }

    ir_block_remove(block, branch);
    ir_block_remove(block, cmp);
    ir_block_remove(block, load);

    for (uint32_t i = 0; i < count; ++i) {
        IrBlock *check = ir_func_add_block(f, "range_check");
        IrValId read, wanted, failed;

        check->loop_depth = block->loop_depth;
        wanted = ir_build_const(f, check, IR_U16, values[i])->result;
        read = ir_build_load(f, check, IR_U16, AS_NONE, load->ops[0], load->addr_space,
                             load->u.mem.flags, 2u)->result;
        failed = ir_build_cmp(f, check, IR_CMP_NE, read, wanted)->result;
        ir_build_cond_br(f, check, failed, branch->u.cond_br.true_target,
                         branch->u.cond_br.true_args.items, branch->u.cond_br.true_args.count,
                         branch->u.cond_br.false_target, branch->u.cond_br.false_args.items,
                         branch->u.cond_br.false_args.count);

        if (i + 1u == count) {
            ir_build_br(f, select, check->id, NULL, 0u);
        } else {
            IrBlock *next = ir_func_add_block(f, "range_next");
            IrValId bound = ir_build_const(f, select, f->values[a.index].type, ends[i])->result;
            IrValId below = ir_build_cmp(f, select, IR_CMP_ULT, a.index, bound)->result;

            next->loop_depth = block->loop_depth;
            ir_build_cond_br(f, select, below, check->id, NULL, 0u, next->id, NULL, 0u);
            select = next;
        }
    }

    return 1;
}

static int fold_saturating_subtract(IrFunc *f, IrBlock *head)
{
    IrInst *branch = head->last;
    const IrInst *cmp;
    int side;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return 0;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP || cmp->u.cmp.pred < IR_CMP_ULT || cmp->u.cmp.pred > IR_CMP_UGE) {
        return 0;
    }

    for (side = 0; side < 2; ++side) {
        IrBlock *diff = f->blocks[side ? branch->u.cond_br.false_target : branch->u.cond_br.true_target];
        IrBlock *zero = f->blocks[side ? branch->u.cond_br.true_target : branch->u.cond_br.false_target];
        IrInst *dbr = diff->last;
        IrInst *zbr = zero->last;
        IrInst *sub;
        int reversed = (cmp->u.cmp.pred == IR_CMP_ULT || cmp->u.cmp.pred == IR_CMP_ULE) != side;
        uint64_t k;

        if (diff == zero || diff->pred_count != 1u || !dbr || !zbr ||
            dbr->op != IR_BR || zbr->op != IR_BR || dbr->u.br.target != zbr->u.br.target ||
            dbr->u.br.args.count != 1u || zbr->u.br.args.count != 1u ||
            !is_const_val(f, zbr->u.br.args.items[0], &k) || k != 0 ||
            (zero->first != zbr && (zero->first->op != IR_CONST || zero->first->next != zbr))) {
            continue;
        }

        sub = f->values[before_zero_extension(f, dbr->u.br.args.items[0])].def_inst;

        if (!sub || sub != diff->first || sub->op != IR_SUB ||
            (sub->type != IR_U8 && sub->type != IR_U16 && sub->type != IR_I16) ||
            before_zero_extension(f, sub->ops[0]) != before_zero_extension(f, cmp->ops[reversed]) ||
            before_zero_extension(f, sub->ops[1]) != before_zero_extension(f, cmp->ops[1 - reversed])) {
            continue;
        }

        // Only the difference and its optional widening may execute on the zero path
        if (sub->next != dbr && (!sub->next || sub->next->op != IR_ZEXT || sub->next->next != dbr)) {
            continue;
        }

        if (ir_type_bytes(sub->type) == 2u &&
            f->values[before_zero_extension(f, sub->ops[0])].type == IR_U8 &&
            f->values[before_zero_extension(f, sub->ops[1])].type == IR_U8) {
            IrInst *byte = ir_inst_create(f, IR_USUB_SAT, IR_U8, AS_NONE);

            byte->ops[0] = before_zero_extension(f, sub->ops[0]);
            byte->ops[1] = before_zero_extension(f, sub->ops[1]);
            byte->op_count = 2;
            ir_block_insert_before(diff, sub, byte);
            f->values[byte->result].def_block = diff->id;
            sub->op = IR_ZEXT;
            sub->ops[0] = byte->result;
            sub->op_count = 1;
        } else {
            sub->op = IR_USUB_SAT;
        }

        ir_block_remove(head, branch);
        ir_build_br(f, head, diff->id, NULL, 0);
        return 1;
    }

    return 0;
}

// Convert one-arm bit-collector diamonds (if (c) mask |= 1 << k) into IR_SELECT chains
static int fold_bit_collector_diamonds(IrFunc *f)
{
    int any_changed = 0;
    uint32_t iter;

    for (iter = 0; iter < 8u; ++iter) {
        int step = 0;
        uint32_t bi;

        ir_func_rebuild_cfg(f);

        for (bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];
            IrInst *br;
            int arm_side;

            if (!b || !b->last || b->last->op != IR_COND_BR) {
                continue;
            }

            br = b->last;

            if (!is_carry_cond_byte(f, br->ops[0])) {
                continue;
            }

            for (arm_side = 0; arm_side < 2; ++arm_side) {
                IrBlockId arm_id = arm_side ? br->u.cond_br.false_target
                                            : br->u.cond_br.true_target;
                IrBlockId merge_id = arm_side ? br->u.cond_br.true_target
                                              : br->u.cond_br.false_target;
                const IrValList *arm_in = arm_side ? &br->u.cond_br.false_args
                                                   : &br->u.cond_br.true_args;
                const IrValList *merge_in = arm_side ? &br->u.cond_br.true_args
                                                     : &br->u.cond_br.false_args;
                IrBlock *arm_bb;
                IrBlock *merge_bb;
                IrInst *arm_br;
                IrValId pass_val;
                IrValId arm_val;
                IrType mtype;
                IrInst *cur;
                IrInst *or_inst = NULL;
                int ok = 1;
                uint64_t cv0 = 0;
                uint64_t cv1 = 0;

                if (arm_id >= f->block_count || merge_id >= f->block_count ||
                    arm_id == bi || merge_id == bi || arm_id == merge_id) {
                    continue;
                }

                arm_bb = f->blocks[arm_id];
                merge_bb = f->blocks[merge_id];

                if (!arm_bb || !merge_bb || arm_bb->param_count != 0 ||
                    arm_bb->pred_count != 1u || arm_in->count != 0 ||
                    merge_bb->param_count != 1u || merge_in->count != 1u) {
                    continue;
                }

                mtype = f->values[merge_bb->params[0]].type;

                if (!ir_type_is_int(mtype) || ir_type_bytes(mtype) > 2u) {
                    continue;
                }

                if (!arm_bb->last || arm_bb->last->op != IR_BR ||
                    arm_bb->last->u.br.target != merge_id ||
                    arm_bb->last->u.br.args.count != 1u) {
                    continue;
                }

                arm_br = arm_bb->last;
                pass_val = merge_in->items[0];
                arm_val = arm_br->u.br.args.items[0];

                for (cur = arm_bb->first; cur && cur != arm_br; cur = cur->next) {
                    if (cur->op == IR_CONST) {
                        continue;
                    }

                    if (cur->op == IR_OR && !or_inst && cur->result == arm_val) {
                        or_inst = cur;
                        continue;
                    }

                    ok = 0;
                    break;
                }

                if (!ok) {
                    continue;
                }

                if (or_inst) {
                    int m0 = (or_inst->ops[0] == pass_val &&
                              is_const_val(f, or_inst->ops[1], &cv1) &&
                              is_small_pow2_mask(cv1));
                    int m1 = (or_inst->ops[1] == pass_val &&
                              is_const_val(f, or_inst->ops[0], &cv0) &&
                              is_small_pow2_mask(cv0));

                    if (!m0 && !m1) {
                        continue;
                    }
                } else {
                    if (!is_const_val(f, pass_val, &cv0) || cv0 != 0ULL ||
                        !is_const_val(f, arm_val, &cv1) || !is_small_pow2_mask(cv1)) {
                        continue;
                    }
                }

                // Hoist pure arm instructions into b before cond_br and replace with IR_SELECT
                cur = arm_bb->first;

                while (cur && cur != arm_br) {
                    IrInst *nxt = cur->next;

                    ir_block_remove(arm_bb, cur);
                    ir_block_insert_before(b, br, cur);

                    if (cur->result != IR_VAL_NONE) {
                        f->values[cur->result].def_block = bi;
                    }

                    cur = nxt;
                }

                {
                    IrInst *sel = ir_inst_create(f, IR_SELECT, mtype, AS_NONE);
                    IrInst *new_br = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);

                    sel->ops[0] = br->ops[0];
                    sel->ops[1] = arm_side ? pass_val : arm_val;
                    sel->ops[2] = arm_side ? arm_val : pass_val;
                    sel->op_count = 3u;
                    ir_block_insert_before(b, br, sel);
                    f->values[sel->result].def_block = bi;

                    new_br->u.br.target = merge_id;
                    ir_vallist_push(f, &new_br->u.br.args, sel->result);
                    ir_block_remove(b, br);
                    ir_block_append(b, new_br);
                    step = 1;
                    any_changed = 1;
                    break;
                }
            }
        }

        if (!step) {
            break;
        }

        ir_cfg_simplify(f);
    }

    return any_changed;
}

static uint32_t uf_find_u32(uint32_t *parent, uint32_t x)
{
    while (parent[x] != x) {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }

    return x;
}

static void uf_union_u32(uint32_t *parent, uint32_t a, uint32_t b)
{
    uint32_t ra = uf_find_u32(parent, a);
    uint32_t rb = uf_find_u32(parent, b);

    if (ra != rb) {
        parent[rb] = ra;
    }
}

static int is_known_nonneg_i16(const IrFunc *f, IrValId v)
{
    const IrValue *val;

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 0;
    }

    val = &f->values[v];

    if (val->known.valid && val->known.signed_valid && val->known.min >= 0) {
        return 1;
    }

    if (!val->is_param && val->def_inst) {
        const IrInst *d = val->def_inst;

        if (d->op == IR_ZEXT && d->op_count == 1u &&
            ir_type_bytes(f->values[d->ops[0]].type) == 1u) {
            return 1;
        }

        if (d->op == IR_AND && d->op_count == 2u) {
            uint64_t m = 0;

            if (is_const_val(f, d->ops[1], &m) && (m & 0x8000ULL) == 0ULL) {
                return 1;
            }
        }
    }

    return 0;
}

static IrCmpPred flip_signed_to_unsigned_pred(IrCmpPred pr)
{
    switch (pr) {
    case IR_CMP_SLT:
        return IR_CMP_ULT;
    case IR_CMP_SLE:
        return IR_CMP_ULE;
    case IR_CMP_SGT:
        return IR_CMP_UGT;
    case IR_CMP_SGE:
        return IR_CMP_UGE;
    default:
        return pr;
    }
}

// Rough run count of a block at this loop depth, for weighing cycles inside loops
static uint32_t bias_loop_weight(uint32_t depth)
{
    return 1u << (3u * (depth < 5u ? depth : 5u));
}

// The compare's memory operand was computed just before it, so biasing it means parking it in
// scratch and reloading the other side. A signed subtract could have read it from memory
static int bias_needs_spill(const IrFunc *f, const IrBlock *b, IrValId memory_side)
{
    const IrValue *value = &f->values[memory_side];

    // Function parameters already sit in a register or direct page
    return !value->is_param && value->def_inst && value->def_inst->op != IR_CONST &&
           value->def_inst->op != IR_SELECT && value->def_inst->op != IR_PARAM &&
           value->def_block == b->id;
}

// Bias closed comparison-only IR_I16 value classes by ^0x8000 so signed compares become unsigned
static int bias_signed_cmp_keys(IrFunc *f)
{
    uint32_t orig_nv = f->value_count;
    uint32_t *uf_parent;
    uint8_t *bad;
    uint8_t *has_scmp;
    uint8_t *hoisted;
    uint32_t *cmp_cnt;
    uint32_t *src_cnt;
    uint32_t *gain; // weighted cycles saved by dropping overflow checks
    uint32_t *cost; // weighted cycles spent on the eors and any forced spills
    uint8_t *spills;
    IrValId *biased_map;
    uint32_t bi;
    uint32_t v;
    int any_good = 0;

    if (orig_nv <= 1u || f->block_count == 0) {
        return 0;
    }

    uf_parent = malloc(orig_nv * sizeof *uf_parent);
    bad = calloc(orig_nv, sizeof *bad);
    has_scmp = calloc(orig_nv, sizeof *has_scmp);
    hoisted = calloc(orig_nv, sizeof *hoisted);
    cmp_cnt = calloc(orig_nv, sizeof *cmp_cnt);
    src_cnt = calloc(orig_nv, sizeof *src_cnt);
    gain = calloc(orig_nv, sizeof *gain);
    cost = calloc(orig_nv, sizeof *cost);
    spills = calloc(orig_nv, sizeof *spills);
    biased_map = malloc(orig_nv * sizeof *biased_map);

    if (!uf_parent || !bad || !has_scmp || !hoisted || !cmp_cnt || !src_cnt || !gain || !cost ||
        !spills || !biased_map) {
        fputs("zicc: out of memory in bias_signed_cmp_keys\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (v = 0; v < orig_nv; ++v) {
        uf_parent[v] = v;
        biased_map[v] = IR_VAL_NONE;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t k;

            if (inst->op == IR_CMP && inst->op_count == 2u &&
                inst->ops[0] < orig_nv && inst->ops[1] < orig_nv &&
                f->values[inst->ops[0]].type == IR_I16 &&
                f->values[inst->ops[1]].type == IR_I16) {
                IrCmpPred pr = inst->u.cmp.pred;
                IrValId a = inst->ops[0];
                IrValId bv = inst->ops[1];
                uint64_t ca = 0;
                uint64_t cb = 0;
                int a_const = is_const_val(f, a, &ca);
                int b_const = is_const_val(f, bv, &cb);
                int is_ord = (pr == IR_CMP_SLT || pr == IR_CMP_SLE ||
                              pr == IR_CMP_SGT || pr == IR_CMP_SGE);
                int is_eq = (pr == IR_CMP_EQ || pr == IR_CMP_NE);

                if (!is_ord && !is_eq) {
                    if (!a_const) {
                        bad[a] = 1;
                    }

                    if (!b_const) {
                        bad[bv] = 1;
                    }

                    continue;
                }

                // Tests for zero or positivity can use N and Z directly
                if ((a_const && (ca & 0xFFFFULL) == 0ULL) ||
                    (b_const && (cb & 0xFFFFULL) == 0ULL) ||
                    (b_const && (cb & 0xFFFFULL) == 1ULL &&
                     (pr == IR_CMP_SLT || pr == IR_CMP_SGE)) ||
                    (a_const && (ca & 0xFFFFULL) == 1ULL &&
                     (pr == IR_CMP_SGT || pr == IR_CMP_SLE))) {
                    if (!a_const) {
                        bad[a] = 1;
                    }

                    if (!b_const) {
                        bad[bv] = 1;
                    }

                    continue;
                }

                if (!a_const && !b_const) {
                    uf_union_u32(uf_parent, a, bv);
                }

                if (is_ord) {
                    IrValId rep = !a_const ? a : (!b_const ? bv : IR_VAL_NONE);

                    if (rep != IR_VAL_NONE &&
                        (!is_known_nonneg_i16(f, a) || !is_known_nonneg_i16(f, bv))) {
                        uint32_t weight = bias_loop_weight(b->loop_depth);
                        IrValId memory_side = (pr == IR_CMP_SLT || pr == IR_CMP_SGE) ? bv : a;

                        has_scmp[rep] = 1;
                        ++cmp_cnt[rep];

                        // An unsigned compare skips SEC and the overflow fixup, about 5 cycles
                        gain[rep] += 5u * weight;

                        // Parking the biased value costs a store and a reload. A compare with
                        // a constant can flip its order instead, so it never parks anything
                        if (!a_const && !b_const && bias_needs_spill(f, b, memory_side)) {
                            cost[rep] += 8u * weight;
                            spills[rep] = 1;
                        }

                        if (!a_const && f->values[a].def_block < f->block_count &&
                            b->loop_depth > f->blocks[f->values[a].def_block]->loop_depth) {
                            hoisted[rep] = 1;
                        }

                        if (!b_const && f->values[bv].def_block < f->block_count &&
                            b->loop_depth > f->blocks[f->values[bv].def_block]->loop_depth) {
                            hoisted[rep] = 1;
                        }
                    }
                }

                continue;
            }

            if (inst->op == IR_SELECT && inst->op_count == 3u &&
                inst->result < orig_nv && f->values[inst->result].type == IR_I16) {
                uint64_t cv = 0;

                if (inst->ops[0] < orig_nv && f->values[inst->ops[0]].type == IR_I16) {
                    bad[inst->ops[0]] = 1;
                }

                if (inst->ops[1] < orig_nv && !is_const_val(f, inst->ops[1], &cv)) {
                    uf_union_u32(uf_parent, inst->ops[1], inst->result);
                }

                if (inst->ops[2] < orig_nv && !is_const_val(f, inst->ops[2], &cv)) {
                    uf_union_u32(uf_parent, inst->ops[2], inst->result);
                }

                continue;
            }

            if (inst->op == IR_BR) {
                const IrBlock *dst = f->blocks[inst->u.br.target];

                for (k = 0; k < inst->u.br.args.count && k < dst->param_count; ++k) {
                    IrValId arg = inst->u.br.args.items[k];
                    IrValId param = dst->params[k];
                    uint64_t cv = 0;

                    if (param < orig_nv && f->values[param].type == IR_I16 &&
                        arg < orig_nv && !is_const_val(f, arg, &cv)) {
                        uf_union_u32(uf_parent, arg, param);
                    }
                }

                continue;
            }

            if (inst->op == IR_COND_BR) {
                const IrBlock *t_dst = f->blocks[inst->u.cond_br.true_target];
                const IrBlock *f_dst = f->blocks[inst->u.cond_br.false_target];

                if (inst->ops[0] < orig_nv && f->values[inst->ops[0]].type == IR_I16) {
                    bad[inst->ops[0]] = 1;
                }

                for (k = 0; k < inst->u.cond_br.true_args.count && k < t_dst->param_count; ++k) {
                    IrValId arg = inst->u.cond_br.true_args.items[k];
                    IrValId param = t_dst->params[k];
                    uint64_t cv = 0;

                    if (param < orig_nv && f->values[param].type == IR_I16 &&
                        arg < orig_nv && !is_const_val(f, arg, &cv)) {
                        uf_union_u32(uf_parent, arg, param);
                    }
                }

                for (k = 0; k < inst->u.cond_br.false_args.count && k < f_dst->param_count; ++k) {
                    IrValId arg = inst->u.cond_br.false_args.items[k];
                    IrValId param = f_dst->params[k];
                    uint64_t cv = 0;

                    if (param < orig_nv && f->values[param].type == IR_I16 &&
                        arg < orig_nv && !is_const_val(f, arg, &cv)) {
                        uf_union_u32(uf_parent, arg, param);
                    }
                }

                continue;
            }

            // Any other instruction escapes the value out of pure-comparison space
            for (k = 0; k < inst->op_count; ++k) {
                if (inst->ops[k] < orig_nv && f->values[inst->ops[k]].type == IR_I16) {
                    bad[inst->ops[k]] = 1;
                }
            }

            if (inst->op == IR_CALL) {
                for (k = 0; k < inst->u.call.args.count; ++k) {
                    IrValId av = inst->u.call.args.items[k];

                    if (av < orig_nv && f->values[av].type == IR_I16) {
                        bad[av] = 1;
                    }
                }
            }
        }
    }

    // Aggregate per-component flags and source/compare counts onto UF roots
    for (v = 1; v < orig_nv; ++v) {
        uint32_t r;

        if (f->values[v].type != IR_I16) {
            continue;
        }

        r = uf_find_u32(uf_parent, v);

        if (r != v) {
            bad[r] |= bad[v];
            has_scmp[r] |= has_scmp[v];
            hoisted[r] |= hoisted[v];
            cmp_cnt[r] += cmp_cnt[v];
            gain[r] += gain[v];
            cost[r] += cost[v];
            spills[r] |= spills[v];
        }

        if (f->values[v].is_param) {
            if (f->values[v].def_block < f->block_count &&
                f->blocks[f->values[v].def_block]->loop_depth > 0) {
                hoisted[r] = 1;
            }
        } else if (f->values[v].def_inst &&
                   f->values[v].def_inst->op != IR_CONST &&
                   f->values[v].def_inst->op != IR_SELECT) {
            ++src_cnt[r];

            // Each biased source needs one EOR where it is made
            if (f->values[v].def_block < f->block_count) {
                cost[r] += 3u * bias_loop_weight(f->blocks[f->values[v].def_block]->loop_depth);
            }
        }
    }

    for (v = 1; v < orig_nv; ++v) {
        // When biasing forces spills, it must still pay for itself
        int too_costly = spills[v] && cost[v] >= gain[v];

        if (uf_parent[v] == v && f->values[v].type == IR_I16 &&
            !bad[v] && has_scmp[v] && src_cnt[v] > 0u && !too_costly &&
            (hoisted[v] || cmp_cnt[v] >= src_cnt[v])) {
            any_good = 1;
        } else if (uf_parent[v] == v) {
            bad[v] = 1;
        }
    }

    if (!any_good) {
        free(uf_parent);
        free(bad);
        free(has_scmp);
        free(hoisted);
        free(cmp_cnt);
        free(src_cnt);
        free(gain);
        free(cost);
        free(spills);
        free(biased_map);
        return 0;
    }

    // Materialize biased = v ^ 0x8000 right after each source definition in good components
    for (v = 1; v < orig_nv; ++v) {
        uint32_t r;
        IrInst *def;
        IrBlock *db;
        IrInst *pos;
        IrInst *c8000;
        IrInst *xv;

        if (f->values[v].type != IR_I16 || f->values[v].is_param || !f->values[v].def_inst) {
            continue;
        }

        def = f->values[v].def_inst;

        if (def->op == IR_CONST || def->op == IR_SELECT) {
            continue;
        }

        r = uf_find_u32(uf_parent, v);

        if (bad[r] || !has_scmp[r]) {
            continue;
        }

        db = f->blocks[f->values[v].def_block];
        pos = def->next;

        if (def->op == IR_PARAM) {
            while (pos && pos->op == IR_PARAM) {
                pos = pos->next;
            }
        }

        c8000 = insert_const_before(f, db, pos, IR_I16, 0x8000ULL);
        xv = ir_inst_create(f, IR_XOR, IR_I16, AS_NONE);
        xv->ops[0] = v;
        xv->ops[1] = c8000->result;
        xv->op_count = 2u;
        ir_block_insert_before(db, pos, xv);
        f->values[xv->result].def_block = db->id;
        biased_map[v] = xv->result;
    }

    // Rewrite all compares, selects, and branch args belonging to good components
    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t k;

            if (inst->op == IR_CMP && inst->op_count == 2u &&
                inst->ops[0] < orig_nv && inst->ops[1] < orig_nv &&
                f->values[inst->ops[0]].type == IR_I16 &&
                f->values[inst->ops[1]].type == IR_I16) {
                uint64_t cv = 0;
                int good = 0;

                for (k = 0; k < 2u; ++k) {
                    if (!is_const_val(f, inst->ops[k], &cv)) {
                        uint32_t r = uf_find_u32(uf_parent, inst->ops[k]);

                        if (!bad[r] && has_scmp[r]) {
                            good = 1;
                        }
                    }
                }

                if (good) {
                    inst->u.cmp.pred = flip_signed_to_unsigned_pred(inst->u.cmp.pred);

                    for (k = 0; k < 2u; ++k) {
                        if (is_const_val(f, inst->ops[k], &cv)) {
                            IrInst *bc = insert_const_before(f, b, inst, IR_I16,
                                                             (cv & 0xFFFFULL) ^ 0x8000ULL);

                            inst->ops[k] = bc->result;
                        } else if (biased_map[inst->ops[k]] != IR_VAL_NONE) {
                            inst->ops[k] = biased_map[inst->ops[k]];
                        }
                    }
                }
            } else if (inst->op == IR_SELECT && inst->op_count == 3u &&
                       inst->result < orig_nv && f->values[inst->result].type == IR_I16) {
                uint32_t r = uf_find_u32(uf_parent, inst->result);

                if (!bad[r] && has_scmp[r]) {
                    for (k = 1u; k <= 2u; ++k) {
                        uint64_t cv = 0;

                        if (inst->ops[k] < orig_nv && is_const_val(f, inst->ops[k], &cv)) {
                            IrInst *bc = insert_const_before(f, b, inst, IR_I16,
                                                             (cv & 0xFFFFULL) ^ 0x8000ULL);

                            inst->ops[k] = bc->result;
                        } else if (inst->ops[k] < orig_nv &&
                                   biased_map[inst->ops[k]] != IR_VAL_NONE) {
                            inst->ops[k] = biased_map[inst->ops[k]];
                        }
                    }
                }
            } else if (inst->op == IR_BR) {
                const IrBlock *dst = f->blocks[inst->u.br.target];

                for (k = 0; k < inst->u.br.args.count && k < dst->param_count; ++k) {
                    IrValId param = dst->params[k];
                    IrValId arg = inst->u.br.args.items[k];

                    if (param < orig_nv && f->values[param].type == IR_I16) {
                        uint32_t r = uf_find_u32(uf_parent, param);

                        if (!bad[r] && has_scmp[r]) {
                            uint64_t cv = 0;

                            if (arg < orig_nv && is_const_val(f, arg, &cv)) {
                                IrInst *bc = insert_const_before(f, b, inst, IR_I16,
                                                                 (cv & 0xFFFFULL) ^ 0x8000ULL);

                                inst->u.br.args.items[k] = bc->result;
                            } else if (arg < orig_nv && biased_map[arg] != IR_VAL_NONE) {
                                inst->u.br.args.items[k] = biased_map[arg];
                            }
                        }
                    }
                }
            } else if (inst->op == IR_COND_BR) {
                const IrBlock *t_dst = f->blocks[inst->u.cond_br.true_target];
                const IrBlock *f_dst = f->blocks[inst->u.cond_br.false_target];

                for (k = 0; k < inst->u.cond_br.true_args.count && k < t_dst->param_count; ++k) {
                    IrValId param = t_dst->params[k];
                    IrValId arg = inst->u.cond_br.true_args.items[k];

                    if (param < orig_nv && f->values[param].type == IR_I16) {
                        uint32_t r = uf_find_u32(uf_parent, param);

                        if (!bad[r] && has_scmp[r]) {
                            uint64_t cv = 0;

                            if (arg < orig_nv && is_const_val(f, arg, &cv)) {
                                IrInst *bc = insert_const_before(f, b, inst, IR_I16,
                                                                 (cv & 0xFFFFULL) ^ 0x8000ULL);

                                inst->u.cond_br.true_args.items[k] = bc->result;
                            } else if (arg < orig_nv && biased_map[arg] != IR_VAL_NONE) {
                                inst->u.cond_br.true_args.items[k] = biased_map[arg];
                            }
                        }
                    }
                }

                for (k = 0; k < inst->u.cond_br.false_args.count && k < f_dst->param_count; ++k) {
                    IrValId param = f_dst->params[k];
                    IrValId arg = inst->u.cond_br.false_args.items[k];

                    if (param < orig_nv && f->values[param].type == IR_I16) {
                        uint32_t r = uf_find_u32(uf_parent, param);

                        if (!bad[r] && has_scmp[r]) {
                            uint64_t cv = 0;

                            if (arg < orig_nv && is_const_val(f, arg, &cv)) {
                                IrInst *bc = insert_const_before(f, b, inst, IR_I16,
                                                                 (cv & 0xFFFFULL) ^ 0x8000ULL);

                                inst->u.cond_br.false_args.items[k] = bc->result;
                            } else if (arg < orig_nv && biased_map[arg] != IR_VAL_NONE) {
                                inst->u.cond_br.false_args.items[k] = biased_map[arg];
                            }
                        }
                    }
                }
            }
        }
    }

    free(uf_parent);
    free(bad);
    free(has_scmp);
    free(hoisted);
    free(cmp_cnt);
    free(src_cnt);
    free(gain);
    free(cost);
    free(spills);
    free(biased_map);
    return 1;
}

// Finds where a branch edge leads once an empty forwarding block is skipped, and the values it passes
static IrBlockId extreme_edge(const IrFunc *f, IrBlockId target, const IrValList *args, const IrValList **values)
{
    const IrBlock *b = f->blocks[target];

    *values = args;

    if (args->count == 0u && b->param_count == 0u && b->pred_count == 1u && b->first && b->first == b->last &&
        b->first->op == IR_BR) {
        *values = &b->first->u.br.args;
        return b->first->u.br.target;
    }

    return target;
}

// A running extremum such as "if (x > m) m = x" picks the same value when x equals m, so the test may include
// or exclude equality. Prefer the form that branches once on carry and leaves x in A for the store
static int relax_extreme_updates(IrFunc *f)
{
    int changed = 0;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    ir_func_recompute_uses(f);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *br = b->last;
        IrInst *cmp;
        const IrValList *true_values;
        const IrValList *false_values;
        IrBlockId true_join;
        IrBlockId false_join;
        IrCmpPred relaxed;
        uint32_t picks = 0;
        int mixed = 0;

        if (!b->reachable || !br || br->op != IR_COND_BR || f->values[br->ops[0]].is_param) {
            continue;
        }

        cmp = f->values[br->ops[0]].def_inst;

        if (!cmp || cmp->op != IR_CMP || f->values[cmp->result].use_count != 1u || cmp->ops[0] == cmp->ops[1] ||
            !ir_type_is_int(f->values[cmp->ops[0]].type)) {
            continue;
        }

        switch (cmp->u.cmp.pred) {
        case IR_CMP_UGT:
            relaxed = IR_CMP_UGE;
            break;

        case IR_CMP_ULE:
            relaxed = IR_CMP_ULT;
            break;

        case IR_CMP_SGT:
            relaxed = IR_CMP_SGE;
            break;

        case IR_CMP_SLE:
            relaxed = IR_CMP_SLT;
            break;

        default:
            continue;
        }

        true_join = extreme_edge(f, br->u.cond_br.true_target, &br->u.cond_br.true_args, &true_values);
        false_join = extreme_edge(f, br->u.cond_br.false_target, &br->u.cond_br.false_args, &false_values);

        // Both edges must meet at once, with nothing but the join's arguments to tell them apart
        if (true_join != false_join || true_values->count != false_values->count) {
            continue;
        }

        // Every argument that differs picks one compared value on one edge and the other on the other edge
        for (uint32_t i = 0; i < true_values->count; ++i) {
            IrValId t = true_values->items[i];
            IrValId e = false_values->items[i];

            if (t == e) {
                continue;
            }

            if ((t == cmp->ops[0] && e == cmp->ops[1]) || (t == cmp->ops[1] && e == cmp->ops[0])) {
                ++picks;
            } else {
                mixed = 1;
                break;
            }
        }

        if (mixed || picks == 0u) {
            continue;
        }

        cmp->u.cmp.pred = relaxed;
        changed = 1;
    }

    return changed;
}

// Rejecting the two highest or lowest values needs only one unsigned comparison
static int merge_extreme_sentinels(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *first = f->blocks[bi];
        IrInst *br = first->last;
        IrInst *cmp;
        IrBlock *middle;
        IrInst *next;
        IrInst *other;
        IrInst *scan;
        const IrValList *first_args;
        const IrValList *other_args;
        IrBlockId miss;
        IrValList miss_args;
        IrValId input;
        IrType type;
        uint64_t a;
        uint64_t b;
        uint64_t mask;
        uint64_t limit;
        int equal;

        if (!br || br->op != IR_COND_BR) {
            continue;
        }

        cmp = f->values[br->ops[0]].def_inst;

        if (!cmp || cmp->op != IR_CMP || cmp->block_id != bi || f->values[cmp->result].use_count != 1u ||
            (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE)) {
            continue;
        }

        equal = cmp->u.cmp.pred == IR_CMP_EQ;
        middle = f->blocks[equal ? br->u.cond_br.false_target : br->u.cond_br.true_target];
        next = middle->last;

        if (middle == first || middle->pred_count != 1u || middle->param_count ||
            !next || next->op != IR_COND_BR ||
            (equal ? br->u.cond_br.true_target != next->u.cond_br.true_target :
                     br->u.cond_br.false_target != next->u.cond_br.false_target)) {
            continue;
        }

        input = cmp->ops[0];
        type = f->values[input].type;
        other = f->values[next->ops[0]].def_inst;
        first_args = equal ? &br->u.cond_br.true_args : &br->u.cond_br.false_args;
        other_args = equal ? &next->u.cond_br.true_args : &next->u.cond_br.false_args;

        if (!other || other->op != IR_CMP || other->block_id != middle->id ||
            other->u.cmp.pred != cmp->u.cmp.pred || other->ops[0] != input ||
            !ir_type_is_int(type) || !is_const_val(f, cmp->ops[1], &a) ||
            !is_const_val(f, other->ops[1], &b) || first_args->count != other_args->count ||
            (first_args->count && memcmp(first_args->items, other_args->items,
                                         first_args->count * sizeof *first_args->items))) {
            continue;
        }

        for (scan = middle->first; scan != next; scan = scan->next) {
            if (scan != other && scan->op != IR_CONST && scan->op != IR_NOP) {
                break;
            }
        }

        if (scan != next) {
            continue;
        }

        mask = type_mask_u64(type);
        a &= mask;
        b &= mask;

        if ((a == 0u && b == 1u) || (b == 0u && a == 1u)) {
            cmp->u.cmp.pred = equal ? IR_CMP_ULE : IR_CMP_UGT;
            limit = 1u;
        } else if ((a == mask && b == mask - 1u) || (b == mask && a == mask - 1u)) {
            cmp->u.cmp.pred = equal ? IR_CMP_UGE : IR_CMP_ULT;
            limit = mask - 1u;
        } else {
            continue;
        }

        if (limit != a) {
            cmp->ops[1] = insert_const_before(f, first, cmp, type, limit)->result;
        }

        miss = equal ? next->u.cond_br.false_target : next->u.cond_br.true_target;
        miss_args = equal ? next->u.cond_br.false_args : next->u.cond_br.true_args;
        next->op = IR_BR;
        next->op_count = 0;
        next->u.br.target = miss;
        next->u.br.args = miss_args;
        changed = 1;
    }

    if (changed) {
        ir_func_rebuild_cfg(f);
        ir_func_recompute_uses(f);
    }

    return changed;
}

// The lowest-numbered block other than skip that reads v, as a block-order scan would find it
static IrBlockId first_reader_block(const IrValueReaders *vr, IrValId v, IrBlockId skip)
{
    IrBlockId best = IR_BLOCK_NONE;
    uint32_t k;

    for (k = 0; k < vr->count[v]; ++k) {
        IrBlockId block_id = vr->readers[vr->first[v] + k]->block_id;

        if (block_id != IR_BLOCK_NONE && block_id != skip && (best == IR_BLOCK_NONE || block_id < best)) {
            best = block_id;
        }
    }

    return best;
}

// Bias near pointers that have multiple negative constant offsets (e.g. c[-32], c[-1], c[0], c[1], c[32])
// into q = c + min_off so every access becomes a positive indexed addressing mode a:$off,y
static int bias_negative_near_ptrs(IrFunc *f)
{
    uint32_t orig_nv = f->value_count;
    uint32_t vid;
    int changed = 0;
    IrValueReaders readers = {0};

    ir_value_readers_build(&readers, f);

    for (vid = 1u; vid < orig_nv; ++vid) {
        IrValue *pv = &f->values[vid];
        IrInst *def_i;
        int32_t min_off = 0;
        int32_t max_off = 0;
        uint32_t neg_count = 0;
        int all_ok = 1;
        uint32_t bi;

        if (pv->is_param || !pv->def_inst || pv->type != IR_PTR16 ||
            pv->addr_space == AS_DP || pv->use_count < 2u) {
            continue;
        }

        def_i = pv->def_inst;

        if (def_i->op == IR_SYM_ADDR || def_i->op == IR_SLOT_ADDR) {
            continue;
        }

        // Check every use of vid across the function. Any use that rules biasing out
        // decides the answer alone, so the order the readers are seen in does not matter
        for (uint32_t k = 0; k < readers.count[vid] && all_ok; ++k) {
            const IrInst *u = readers.readers[readers.first[vid] + k];
            uint32_t oi;
            int uses_here = 0;

            for (oi = 0; oi < u->op_count; ++oi) {
                if (u->ops[oi] == vid) {
                    uses_here = 1;
                }
            }

            if (u->op == IR_CALL) {
                for (oi = 0; oi < u->u.call.args.count; ++oi) {
                    if (u->u.call.args.items[oi] == vid) {
                        all_ok = 0;
                    }
                }

                if (u->u.call.callee_val == vid ||
                    (u->u.call.has_sret && u->u.call.sret_ptr == vid)) {
                    all_ok = 0;
                }
            } else if (u->op == IR_BR) {
                for (oi = 0; oi < u->u.br.args.count; ++oi) {
                    if (u->u.br.args.items[oi] == vid) {
                        all_ok = 0;
                    }
                }
            } else if (u->op == IR_COND_BR) {
                for (oi = 0; oi < u->u.cond_br.true_args.count; ++oi) {
                    if (u->u.cond_br.true_args.items[oi] == vid) {
                        all_ok = 0;
                    }
                }

                for (oi = 0; oi < u->u.cond_br.false_args.count; ++oi) {
                    if (u->u.cond_br.false_args.items[oi] == vid) {
                        all_ok = 0;
                    }
                }
            }

            if (!uses_here) {
                continue;
            }

            if (u->op == IR_LOAD && u->ops[0] == vid) {
                // offset 0
            } else if (u->op == IR_STORE && u->ops[0] == vid && u->ops[1] != vid) {
                // offset 0
            } else if (u->op == IR_PTR_ADD && u->op_count == 1u && u->ops[0] == vid &&
                       u->type == IR_PTR16 &&
                       u->u.ptr_add.imm_offset >= -256 && u->u.ptr_add.imm_offset <= 255) {
                int32_t off = u->u.ptr_add.imm_offset;

                if (off < min_off) {
                    min_off = off;
                }

                if (off > max_off) {
                    max_off = off;
                }

                if (off < 0) {
                    ++neg_count;
                }
            } else {
                all_ok = 0;
                break;
            }
        }

        if (!all_ok || neg_count < 2u || min_off >= 0 || (max_off - min_off) > 255) {
            continue;
        }

        // Biasing helps only when one hardware index can reach every access without bank carry
        if (!pv->known.valid || (int64_t)pv->known.umin + min_off < 0 ||
            (int64_t)pv->known.umax + max_off > UINT16_MAX) {
            continue;
        }

        // Materialize biased pointer q = ptr_add vid + min_off (or ptr_add(base+min_off, idx) so base+min_off hoists!)
        {
            IrBlock *def_b = f->blocks[def_i->block_id];
            IrInst *q;

            if (def_i->op == IR_PTR_ADD && def_i->op_count == 2u &&
                def_i->u.ptr_add.imm_offset == 0 && def_i->u.ptr_add.scale == 1u) {
                IrInst *bm = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pv->addr_space);

                bm->ops[0] = def_i->ops[0];
                bm->op_count = 1u;
                bm->u.ptr_add.imm_offset = min_off;
                bm->u.ptr_add.scale = 1u;
                ir_block_insert_before(def_b, def_i, bm);
                f->values[bm->result].def_block = def_b->id;

                q = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pv->addr_space);
                q->ops[0] = bm->result;
                q->ops[1] = def_i->ops[1];
                q->op_count = 2u;
                q->u.ptr_add.imm_offset = 0;
                q->u.ptr_add.scale = 1u;
                ir_block_insert_before(def_b, def_i->next, q);
                f->values[q->result].def_block = def_b->id;
            } else {
                q = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pv->addr_space);
                q->ops[0] = vid;
                q->op_count = 1u;
                q->u.ptr_add.imm_offset = min_off;
                q->u.ptr_add.scale = 1u;
                ir_block_insert_before(def_b, def_i->next, q);
                f->values[q->result].def_block = def_b->id;
            }

            for (bi = 0; bi < f->block_count; ++bi) {
                IrBlock *b = f->blocks[bi];
                IrInst *u;

                for (u = b->first; u; u = u->next) {
                    if (u == q) {
                        continue;
                    }

                    if (u->op == IR_PTR_ADD && u->op_count == 1u && u->ops[0] == vid) {
                        u->ops[0] = q->result;
                        u->u.ptr_add.imm_offset -= min_off;
                        u->u.ptr_add.flags |= IR_MEM_NOWRAP;
                    } else if ((u->op == IR_LOAD || u->op == IR_STORE) && u->ops[0] == vid) {
                        IrInst *p0 = ir_inst_create(f, IR_PTR_ADD, IR_PTR16, pv->addr_space);

                        p0->ops[0] = q->result;
                        p0->op_count = 1u;
                        p0->u.ptr_add.imm_offset = -min_off;
                        p0->u.ptr_add.scale = 1u;
                        p0->u.ptr_add.flags = IR_MEM_NOWRAP;
                        ir_block_insert_before(b, u, p0);
                        f->values[p0->result].def_block = b->id;
                        u->ops[0] = p0->result;
                    }
                }
            }

            // The new pointers and rewritten readers change who reads what
            ir_value_readers_build(&readers, f);
            changed = 1;
        }
    }

    ir_value_readers_free(&readers);
    return changed;
}

// Keep a loop counter in one register when its next value is only needed at the back edge
static int sink_latch_step(IrFunc *f, IrBlock *head, IrInst *step)
{
    if (!head->loop_depth || (step->op != IR_ADD && step->op != IR_SUB) ||
        !f->values[step->ops[0]].is_param || f->values[step->ops[0]].def_block != head->id ||
        f->values[step->result].use_count != 2u) {
        return 0;
    }

    for (uint32_t i = 0; i < head->pred_count; ++i) {
        IrBlock *latch = f->blocks[head->preds[i]];
        IrInst *branch = latch->last;
        IrInst *test;

        if (latch == head || latch->loop_depth != head->loop_depth || !branch ||
            branch->op != IR_COND_BR || !ir_inst_uses_value(branch, step->result) ||
            !ir_block_dominates(f, head->id, latch->id)) {
            continue;
        }

        test = f->values[branch->ops[0]].def_inst;

        if (test && test->op == IR_CMP && test->block_id == latch->id && ir_inst_uses_value(test, step->result)) {
            ir_block_remove(head, step);
            ir_block_insert_before(latch, test, step);
            f->values[step->result].def_block = latch->id;
            return 1;
        }
    }

    return 0;
}

// Count how often u reads a pointer that may only be cloned into plain consumers, and
// clear ok when a branch reads it
static uint32_t pointer_reads(const IrInst *u, IrValId value, int *ok)
{
    uint32_t oi;
    uint32_t hits = 0;

    for (oi = 0; oi < u->op_count; ++oi) {
        if (u->ops[oi] == value) {
            ++hits;
        }
    }

    if (u->op == IR_CALL) {
        for (oi = 0; oi < u->u.call.args.count; ++oi) {
            if (u->u.call.args.items[oi] == value) {
                ++hits;
            }
        }

        if (u->u.call.callee_val == value) {
            ++hits;
        }

        if (u->u.call.has_sret && u->u.call.sret_ptr == value) {
            ++hits;
        }
    }

    if (u->op == IR_BR || u->op == IR_COND_BR || u->op == IR_SWITCH) {
        if (hits > 0u) {
            *ok = 0;
        }

        if (u->op == IR_BR) {
            for (oi = 0; oi < u->u.br.args.count; ++oi) {
                if (u->u.br.args.items[oi] == value) {
                    *ok = 0;
                }
            }
        } else if (u->op == IR_COND_BR) {
            for (oi = 0; oi < u->u.cond_br.true_args.count; ++oi) {
                if (u->u.cond_br.true_args.items[oi] == value) {
                    *ok = 0;
                }
            }

            for (oi = 0; oi < u->u.cond_br.false_args.count; ++oi) {
                if (u->u.cond_br.false_args.items[oi] == value) {
                    *ok = 0;
                }
            }
        }
    }

    return hits;
}

// Sink single-use pure ops from hot blocks into strictly dominated cold single-pred blocks
static int sink_pure_to_cold_block(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;
    IrValueReaders readers = {0};

    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);
    ir_value_readers_build(&readers, f);

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst = b->last;

        while (inst) {
            IrInst *prev = inst->prev;

            if (inst->result != IR_VAL_NONE && f->values[inst->result].use_count == 1u &&
                (inst->op == IR_PTR_ADD || inst->op == IR_ADD || inst->op == IR_SUB ||
                 (inst->op == IR_SEXT && f->values[inst->ops[0]].type == IR_I8) ||
                 (inst->op == IR_ZEXT && f->values[inst->ops[0]].type == IR_U8 &&
                  f->values[inst->ops[0]].def_inst &&
                  f->values[inst->ops[0]].def_inst->op == IR_LOAD) ||
                 inst->op == IR_MUL || inst->op == IR_SHL || inst->op == IR_LSHR ||
                 inst->op == IR_AND || inst->op == IR_OR || inst->op == IR_XOR)) {
                // Find the unique consumer block
                IrBlockId use_bid = first_reader_block(&readers, inst->result, bi);

                // Place operands of loop edges in their entry block, outside the repeated body
                while (use_bid != IR_BLOCK_NONE && use_bid != bi && use_bid != 0u &&
                       (f->blocks[use_bid]->pred_count != 1u || f->blocks[use_bid]->loop_depth > b->loop_depth)) {
                    use_bid = f->blocks[use_bid]->idom;
                }

                if (use_bid != IR_BLOCK_NONE && use_bid != bi && ir_block_dominates(f, bi, use_bid)) {
                    IrBlock *ub = f->blocks[use_bid];

                    ir_block_remove(b, inst);
                    ir_block_insert_before(ub, ub->first, inst);
                    f->values[inst->result].def_block = use_bid;
                    changed = 1;
                }
            } else if (sink_latch_step(f, b, inst)) {
                changed = 1;
            } else if (inst->result != IR_VAL_NONE && f->values[inst->result].use_count == 2u &&
                       inst->op == IR_PTR_ADD && inst->type == IR_PTR16 && inst->op_count == 2u &&
                       inst->u.ptr_add.scale == 1u && inst->u.ptr_add.imm_offset == 0) {
                IrBlockId ub[2] = {IR_BLOCK_NONE, IR_BLOCK_NONE};
                const IrInst *pair[2] = {NULL, NULL};
                uint32_t reader_count = readers.count[inst->result];
                uint32_t found = 0;
                int ok = 1;
                uint32_t k;

                // A third reader means a third use, which can never be cloned into two blocks
                if (reader_count > 2u) {
                    ok = 0;
                }

                for (k = 0; k < reader_count && ok; ++k) {
                    pair[k] = readers.readers[readers.first[inst->result] + k];
                }

                // Visit readers in block order, as a scan of the whole function would
                if (pair[0] && pair[1] && pair[1]->block_id < pair[0]->block_id) {
                    const IrInst *swap = pair[0];

                    pair[0] = pair[1];
                    pair[1] = swap;
                }

                // Clone cheap base+offset pointer into two cold single-pred consumer blocks
                for (k = 0; k < 2u && pair[k] && ok; ++k) {
                    IrBlockId u_bi = pair[k]->block_id;
                    uint32_t hits = pointer_reads(pair[k], inst->result, &ok);

                    while (hits > 0u && ok) {
                        if (u_bi == bi || found >= 2u) {
                            ok = 0;
                            break;
                        }

                        ub[found++] = u_bi;
                        --hits;
                    }
                }

                if (ok && found == 2u && ub[0] != ub[1] &&
                    f->blocks[ub[0]]->pred_count == 1u && f->blocks[ub[1]]->pred_count == 1u &&
                    f->blocks[ub[0]]->loop_depth <= b->loop_depth &&
                    f->blocks[ub[1]]->loop_depth <= b->loop_depth &&
                    ir_block_dominates(f, bi, ub[0]) && ir_block_dominates(f, bi, ub[1])) {
                    IrBlock *b0 = f->blocks[ub[0]];
                    IrBlock *b1 = f->blocks[ub[1]];
                    IrInst *dup = ir_inst_create(f, IR_PTR_ADD, inst->type, inst->addr_space);
                    IrInst *u;

                    dup->ops[0] = inst->ops[0];
                    dup->ops[1] = inst->ops[1];
                    dup->op_count = 2u;
                    dup->u.ptr_add.imm_offset = 0;
                    dup->u.ptr_add.scale = 1u;
                    ir_block_insert_before(b1, b1->first, dup);
                    f->values[dup->result].def_block = ub[1];

                    for (u = dup->next; u; u = u->next) {
                        uint32_t oi;

                        for (oi = 0; oi < u->op_count; ++oi) {
                            if (u->ops[oi] == inst->result) {
                                u->ops[oi] = dup->result;
                            }
                        }

                        if (u->op == IR_CALL) {
                            for (oi = 0; oi < u->u.call.args.count; ++oi) {
                                if (u->u.call.args.items[oi] == inst->result) {
                                    u->u.call.args.items[oi] = dup->result;
                                }
                            }

                            if (u->u.call.callee_val == inst->result) {
                                u->u.call.callee_val = dup->result;
                            }

                            if (u->u.call.has_sret && u->u.call.sret_ptr == inst->result) {
                                u->u.call.sret_ptr = dup->result;
                            }
                        }
                    }

                    ir_block_remove(b, inst);
                    ir_block_insert_before(b0, b0->first, inst);
                    f->values[inst->result].def_block = ub[0];
                    ir_func_recompute_uses(f);
                    ir_value_readers_build(&readers, f);
                    changed = 1;
                }
            }

            inst = prev;
        }
    }

    ir_value_readers_free(&readers);
    return changed;
}

static const Symbol *gvn_sym_root_of(const IrFunc *f, IrValId vid)
{
    int depth = 0;

    while (vid != IR_VAL_NONE && vid < f->value_count && depth < 6) {
        const IrValue *v = &f->values[vid];

        if (v->is_param) {
            const IrBlock *hb;
            uint32_t pi;
            uint32_t found = 0;
            uint32_t pbi;
            const Symbol *resolved = NULL;

            if (v->def_block == IR_BLOCK_NONE || v->def_block >= f->block_count) {
                return NULL;
            }

            hb = f->blocks[v->def_block];

            for (pi = 0; pi < hb->param_count; ++pi) {
                if (hb->params[pi] == vid) {
                    found = 1;
                    break;
                }
            }

            if (!found) {
                return NULL;
            }

            // Trace strength-reduced pointer cursor block param back to its symbol base
            for (pbi = 0; pbi < hb->pred_count; ++pbi) {
                const IrBlock *pb = f->blocks[hb->preds[pbi]];
                const IrInst *pt = pb->last;
                const IrValList *args = NULL;
                IrValId inc;

                if (!pt) {
                    return NULL;
                }

                if (pt->op == IR_BR && pt->u.br.target == hb->id) {
                    args = &pt->u.br.args;
                } else if (pt->op == IR_COND_BR) {
                    if (pt->u.cond_br.true_target == hb->id) {
                        args = &pt->u.cond_br.true_args;
                    } else if (pt->u.cond_br.false_target == hb->id) {
                        args = &pt->u.cond_br.false_args;
                    }
                }

                if (!args || pi >= args->count) {
                    return NULL;
                }

                inc = args->items[pi];

                if (inc == vid) {
                    continue;
                }

                // Ignore self-recurrence cursor + imm
                if (!f->values[inc].is_param && f->values[inc].def_inst &&
                    f->values[inc].def_inst->op == IR_PTR_ADD &&
                    f->values[inc].def_inst->op_count == 1u &&
                    f->values[inc].def_inst->ops[0] == vid) {
                    continue;
                }

                if (resolved) {
                    if (gvn_sym_root_of(f, inc) != resolved) {
                        return NULL;
                    }
                } else {
                    resolved = gvn_sym_root_of(f, inc);

                    if (!resolved) {
                        return NULL;
                    }
                }
            }

            return resolved;
        }

        if (!v->def_inst) {
            return NULL;
        }

        if (v->def_inst->op == IR_SYM_ADDR) {
            return v->def_inst->u.sym.sym;
        }

        if (v->def_inst->op == IR_PTR_ADD && v->def_inst->op_count >= 1u) {
            vid = v->def_inst->ops[0];
            ++depth;
            continue;
        }

        return NULL;
    }

    return NULL;
}

int ir_same_read_expression(const IrFunc *f, IrValId a, IrValId b,
                            const Symbol *const *written_syms, uint32_t written_count,
                            int depth, IrValId iv_a, IrValId iv_b)
{
    const IrValue *va;
    const IrValue *vb;
    const IrInst *ia;
    const IrInst *ib;
    uint32_t i;

    if (a == b || (a == iv_a && b == iv_b)) {
        return 1;
    }

    if (depth > 4 || a == IR_VAL_NONE || b == IR_VAL_NONE ||
        a >= f->value_count || b >= f->value_count) {
        return 0;
    }

    va = &f->values[a];
    vb = &f->values[b];

    if (va->is_param || vb->is_param || !va->def_inst || !vb->def_inst) {
        return 0;
    }

    ia = va->def_inst;
    ib = vb->def_inst;

    if (ia->op != ib->op || ia->type != ib->type || ia->op_count != ib->op_count) {
        return 0;
    }

    if (ia->op == IR_CONST) {
        return ia->u.imm.u64 == ib->u.imm.u64;
    }

    if (ia->op == IR_SYM_ADDR) {
        return ia->u.sym.sym && ia->u.sym.sym == ib->u.sym.sym &&
               ia->u.sym.offset == ib->u.sym.offset;
    }

    if (ia->op == IR_PTR_ADD) {
        if (ia->u.ptr_add.imm_offset != ib->u.ptr_add.imm_offset ||
            ia->u.ptr_add.scale != ib->u.ptr_add.scale) {
            return 0;
        }
    } else if (ia->op == IR_CMP) {
        if (ia->u.cmp.pred != ib->u.cmp.pred) {
            return 0;
        }
    } else if (ia->op == IR_LOAD) {
        const Symbol *lsym;
        uint32_t si;

        if ((ia->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
            (ib->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
            ia->u.mem.access_bytes != ib->u.mem.access_bytes) {
            return 0;
        }

        lsym = gvn_sym_root_of(f, ia->ops[0]);

        if (!lsym) {
            return 0;
        }

        for (si = 0; si < written_count; ++si) {
            if (written_syms[si] == lsym) {
                return 0;
            }
        }
    } else if (ia->op != IR_ZEXT && ia->op != IR_SEXT && ia->op != IR_TRUNC &&
               ia->op != IR_BOOL) {
        return 0;
    }

    for (i = 0; i < ia->op_count; ++i) {
        if (!ir_same_read_expression(f, ia->ops[i], ib->ops[i],
                                   written_syms, written_count, depth + 1, iv_a, iv_b)) {
            return 0;
        }
    }

    return 1;
}

static int sink_repeated_branch_step(IrFunc *f, IrInst *entry, IrBlock *arm, IrBlock *join, int invert)
{
    IrInst *branch = join->last;
    IrInst *step = join->first;
    IrBlockId taken = invert ? branch->u.cond_br.false_target : branch->u.cond_br.true_target;
    IrBlockId untaken = invert ? branch->u.cond_br.true_target : branch->u.cond_br.false_target;
    const IrValList *taken_args = invert ? &branch->u.cond_br.false_args : &branch->u.cond_br.true_args;
    const IrValList *untaken_args = invert ? &branch->u.cond_br.true_args : &branch->u.cond_br.false_args;
    IrBlockId *entry_other = invert ? &entry->u.cond_br.true_target : &entry->u.cond_br.false_target;
    IrValList *entry_args = invert ? &entry->u.cond_br.true_args : &entry->u.cond_br.false_args;

    if (entry->ops[0] != branch->ops[0] || taken == join->id || untaken == join->id ||
        taken == arm->id || untaken == arm->id || !step || step->op != IR_ADD ||
        step->next != branch || !ir_type_is_int(step->type) || f->values[step->result].use_count != 1u ||
        !vallist_safe_outside_block(f, untaken_args, join->id)) {
        return 0;
    }

    for (uint32_t i = 0; i < taken_args->count; ++i) {
        if (taken_args->items[i] == step->result) {
            // Only the arm that takes the repeated branch needs the step
            ir_block_remove(join, step);
            ir_block_insert_before(arm, arm->last, step);
            f->values[step->result].def_block = arm->id;
            arm->last->u.br.target = taken;
            copy_vallist(f, &arm->last->u.br.args, taken_args);
            *entry_other = untaken;
            copy_vallist(f, entry_args, untaken_args);
            ir_block_remove(join, branch);
            ir_build_unreachable(f, join);
            return 1;
        }
    }

    return 0;
}

// A block that only jumps somewhere, entered from one place
static int is_bare_arm(const IrBlock *b, IrBlockId from)
{
    return b->pred_count == 1u && b->preds[0] == from && b->param_count == 0u && b->first == b->last &&
           b->last && b->last->op == IR_BR;
}

// Swap a join's parameters for the values one arm passed to it
static IrValId arm_value(const IrBlock *join, const IrValList *join_args, IrValId value)
{
    for (uint32_t i = 0; i < join->param_count && i < join_args->count; ++i) {
        if (join->params[i] == value) {
            return join_args->items[i];
        }
    }

    return value;
}

// Two value diamonds on the same test, like a ? 1 : 2 then a ? 3 : 4, become one diamond
static int merge_same_cond_value_diamonds(IrFunc *f)
{
    int changed = 0;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *a = f->blocks[bi];
        IrInst *first_test = a->last;
        IrBlock *t1;
        IrBlock *f1;
        IrBlock *join;
        IrBlock *t2;
        IrBlock *f2;
        IrBlock *after;
        IrInst *second_test;
        IrValList t1_args;
        IrValList f1_args;
        uint32_t old_count;

        if (!first_test || first_test->op != IR_COND_BR || first_test->u.cond_br.true_args.count ||
            first_test->u.cond_br.false_args.count ||
            first_test->u.cond_br.true_target == first_test->u.cond_br.false_target) {
            continue;
        }

        t1 = f->blocks[first_test->u.cond_br.true_target];
        f1 = f->blocks[first_test->u.cond_br.false_target];

        if (!is_bare_arm(t1, a->id) || !is_bare_arm(f1, a->id) ||
            t1->last->u.br.target != f1->last->u.br.target) {
            continue;
        }

        join = f->blocks[t1->last->u.br.target];
        second_test = join->last;

        // The join must hold nothing but a second branch on the very same test
        if (join->id == a->id || join->pred_count != 2u || join->first != second_test || !second_test ||
            second_test->op != IR_COND_BR || second_test->ops[0] != first_test->ops[0] ||
            second_test->u.cond_br.true_args.count || second_test->u.cond_br.false_args.count ||
            second_test->u.cond_br.true_target == second_test->u.cond_br.false_target) {
            continue;
        }

        t2 = f->blocks[second_test->u.cond_br.true_target];
        f2 = f->blocks[second_test->u.cond_br.false_target];

        if (!is_bare_arm(t2, join->id) || !is_bare_arm(f2, join->id) ||
            t2->last->u.br.target != f2->last->u.br.target) {
            continue;
        }

        after = f->blocks[t2->last->u.br.target];

        if (after->id == a->id || after->id == join->id || after->pred_count != 2u ||
            after->id == t1->id || after->id == f1->id) {
            continue;
        }

        // Each first arm now carries both values straight to the final join
        memset(&t1_args, 0, sizeof t1_args);
        memset(&f1_args, 0, sizeof f1_args);
        old_count = after->param_count;

        for (uint32_t i = 0; i < t2->last->u.br.args.count; ++i) {
            ir_vallist_push(f, &t1_args, arm_value(join, &t1->last->u.br.args, t2->last->u.br.args.items[i]));
        }

        for (uint32_t i = 0; i < f2->last->u.br.args.count; ++i) {
            ir_vallist_push(f, &f1_args, arm_value(join, &f1->last->u.br.args, f2->last->u.br.args.items[i]));
        }

        for (uint32_t i = 0; i < join->param_count; ++i) {
            IrValId merged = ir_block_add_param(f, after, f->values[join->params[i]].type,
                                                f->values[join->params[i]].addr_space);

            ir_vallist_push(f, &t1_args, t1->last->u.br.args.items[i]);
            ir_vallist_push(f, &f1_args, f1->last->u.br.args.items[i]);
            ir_func_replace_all_uses(f, join->params[i], merged);
        }

        if (after->param_count != old_count + join->param_count) {
            continue;
        }

        t1->last->u.br.target = after->id;
        t1->last->u.br.args = t1_args;
        f1->last->u.br.target = after->id;
        f1->last->u.br.args = f1_args;

        // The old join and its arms can no longer be reached
        ir_block_remove(join, second_test);
        ir_build_unreachable(f, join);
        ir_block_remove(t2, t2->last);
        ir_build_unreachable(f, t2);
        ir_block_remove(f2, f2->last);
        ir_build_unreachable(f, f2);
        ir_func_rebuild_cfg(f);
        changed = 1;
    }

    if (changed) {
        f->dom_valid = 0;
        ir_func_recompute_uses(f);
    }

    return changed;
}

// Merge adjacent diamond ifs that test the exact same condition (e.g. after loop fusion)
static int merge_adjacent_same_cond_ifs(IrFunc *f)
{
    uint32_t bi;
    int changed = 0;

    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *a = f->blocks[bi];
        IrInst *at;
        int pol;

        if (!a->last || a->last->op != IR_COND_BR) {
            continue;
        }

        at = a->last;

        if (at->u.cond_br.true_args.count != 0u || at->u.cond_br.false_args.count != 0u) {
            continue;
        }

        for (pol = 0; pol < 2; ++pol) {
            IrBlockId t1_id = pol ? at->u.cond_br.false_target : at->u.cond_br.true_target;
            IrBlockId j1_id = pol ? at->u.cond_br.true_target : at->u.cond_br.false_target;
            IrBlock *t1;
            IrBlock *j1;
            IrInst *jt;
            IrBlockId t2_id;
            IrBlockId j2_id;
            const Symbol *written[32];
            uint32_t written_count = 0;
            int opaque = 0;
            const IrInst *inst;

            if (t1_id == j1_id || t1_id == bi || j1_id == bi) {
                continue;
            }

            t1 = f->blocks[t1_id];
            j1 = f->blocks[j1_id];

            if (t1->pred_count != 1u || t1->param_count != 0u ||
                !t1->last || t1->last->op != IR_BR ||
                t1->last->u.br.target != j1_id || t1->last->u.br.args.count != 0u) {
                continue;
            }

            if (j1_id == 0 || j1->pred_count != 2u || j1->param_count != 0u ||
                !j1->last || j1->last->op != IR_COND_BR) {
                continue;
            }

            jt = j1->last;

            if (jt->u.cond_br.true_args.count || jt->u.cond_br.false_args.count) {
                if (sink_repeated_branch_step(f, at, t1, j1, pol)) {
                    ir_func_compute_doms(f);
                    changed = 1;
                    break;
                }

                continue;
            }

            t2_id = pol ? jt->u.cond_br.false_target : jt->u.cond_br.true_target;
            j2_id = pol ? jt->u.cond_br.true_target : jt->u.cond_br.false_target;

            if (t2_id == j1_id || j2_id == j1_id || t2_id == t1_id || j2_id == t1_id ||
                t2_id == j2_id) {
                continue;
            }

            // Collect symbols written in t1; bail on calls or opaque stores
            for (inst = t1->first; inst && !opaque; inst = inst->next) {
                if (inst->op == IR_CALL || inst->op == IR_MEMCPY ||
                    inst->op == IR_MEMSET || inst->op == IR_INLINE_ASM ||
                    inst->op == IR_SLOT_STORE) {
                    opaque = 1;
                } else if (inst->op == IR_STORE) {
                    const Symbol *ws = gvn_sym_root_of(f, inst->ops[0]);

                    if (!ws || written_count >= 32u) {
                        opaque = 1;
                    } else {
                        written[written_count++] = ws;
                    }
                }
            }

            if (opaque) {
                continue;
            }

            // Make sure j1 only computes pure ops / loads for its own branch (no side effects or escaping defs)
            {
                int j1_clean = 1;
                uint32_t ubi;

                for (inst = j1->first; inst && inst != jt; inst = inst->next) {
                    if (inst->op != IR_CONST && inst->op != IR_SYM_ADDR &&
                        inst->op != IR_PTR_ADD && inst->op != IR_LOAD &&
                        inst->op != IR_CMP && inst->op != IR_ZEXT &&
                        inst->op != IR_SEXT && inst->op != IR_TRUNC &&
                        inst->op != IR_BOOL) {
                        j1_clean = 0;
                        break;
                    }

                    if (inst->op == IR_LOAD &&
                        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                        j1_clean = 0;
                        break;
                    }
                }

                for (ubi = 0; ubi < f->block_count && j1_clean; ++ubi) {
                    const IrInst *u;

                    if (ubi == j1_id) {
                        continue;
                    }

                    for (u = f->blocks[ubi]->first; u && j1_clean; u = u->next) {
                        uint32_t oi;

                        for (oi = 0; oi < u->op_count; ++oi) {
                            if (u->ops[oi] != IR_VAL_NONE &&
                                f->values[u->ops[oi]].def_block == j1_id) {
                                j1_clean = 0;
                                break;
                            }
                        }

                        if (j1_clean && u->op == IR_CALL) {
                            for (oi = 0; oi < u->u.call.args.count; ++oi) {
                                if (f->values[u->u.call.args.items[oi]].def_block == j1_id) {
                                    j1_clean = 0;
                                    break;
                                }
                            }
                        }
                    }
                }

                if (!j1_clean) {
                    continue;
                }
            }

            if (!ir_same_read_expression(f, at->ops[0], jt->ops[0], written, written_count,
                                         0, IR_VAL_NONE, IR_VAL_NONE)) {
                continue;
            }

            // Bypass j1: t1 jumps straight into t2, and a's other branch skips straight to j2
            t1->last->u.br.target = t2_id;

            if (pol) {
                at->u.cond_br.true_target = j2_id;
            } else {
                at->u.cond_br.false_target = j2_id;
            }

            changed = 1;
            ir_func_compute_doms(f);
            break;
        }
    }

    return changed;
}

// Calculate the next address before entering byte mode for two consecutive stores
static int group_byte_stores(GvnCtx *gc)
{
    IrFunc *f = gc->f;
    int changed = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *pending = NULL;
        int crossed_word = 0;

        for (IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_STORE && inst->u.mem.access_bytes == 1u &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                const IrInst *address = f->values[inst->ops[0]].def_inst;
                const IrInst *produce = f->values[inst->ops[1]].def_inst;
                IrInst *word_store = inst->prev;
                uint64_t value;

                // An independent word store can wait until the byte is out of the accumulator
                if (produce && produce->type == IR_U8 &&
                    (produce->op == IR_ADD || produce->op == IR_SUB) && word_store &&
                    word_store->prev == produce && word_store->op == IR_STORE &&
                    word_store->u.mem.access_bytes == 2u &&
                    !(word_store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                    !mem_access_may_alias(gc, inst->ops[0], 1u, word_store->ops[0], 2u)) {
                    ir_block_remove(block, word_store);
                    ir_block_insert_before(block, inst->next, word_store);
                    changed = 1;
                }

                if (pending && crossed_word) {
                    ir_block_remove(block, pending);
                    ir_block_insert_before(block, inst, pending);
                    changed = 1;
                }

                pending = address && address->op == IR_SYM_ADDR &&
                          is_const_val(f, inst->ops[1], &value) && value == 0 ? inst : NULL;
                crossed_word = 0;
            } else if (pending && inst->op == IR_LOAD && inst->u.mem.access_bytes == 2u &&
                       !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                       f->values[inst->ops[0]].def_inst &&
                       f->values[inst->ops[0]].def_inst->op == IR_SYM_ADDR &&
                       !mem_access_may_alias(gc, pending->ops[0], 1u, inst->ops[0], 2u)) {
                crossed_word = 1;
            } else if (inst->op != IR_CONST && inst->op != IR_SYM_ADDR && inst->op != IR_PTR_ADD &&
                       inst->op != IR_ZEXT && inst->op != IR_TRUNC) {
                pending = NULL;
                crossed_word = 0;
            }
        }
    }

    return changed;
}

// Sink single-use non-volatile loads right before their same-block store when nothing writes between
static int is_binary32_arithmetic(const IrInst *inst)
{
    return inst->type == IR_F32 &&
           (inst->op == IR_FADD || inst->op == IR_FSUB ||
            inst->op == IR_FMUL || inst->op == IR_FDIV);
}

static IrInst *after_ring_index_update(const IrFunc *f, const IrInst *load)
{
    IrInst *step = load->next;
    IrInst *mask;
    IrInst *use;
    uint64_t amount;
    uint64_t bits;

    if (load->u.mem.access_bytes != 2u ||
        f->values[load->ops[0]].type != IR_PTR16 ||
        !step || step->op != IR_ADD || step->type != IR_U16 ||
        step->ops[0] == load->result ||
        !is_const_val(f, step->ops[1], &amount) || amount != 1u) {
        return NULL;
    }

    mask = step->next;

    if (!mask || mask->op != IR_AND || mask->ops[0] != step->result ||
        !is_const_val(f, mask->ops[1], &bits) || !bits ||
        (bits & (bits + 1u)) != 0u) {
        return NULL;
    }

    use = mask->next;

    if (use && use->op == IR_PTR_ADD && use->op_count == 2u &&
        use->ops[1] == load->result) {
        return use;
    }

    return NULL;
}

static int adjacent_near_word_read(const IrInst *address)
{
    const IrInst *load = address ? address->next : NULL;

    return address && address->op == IR_PTR_ADD && address->type == IR_PTR16 &&
           address->addr_space == AS_NEAR && address->op_count == 2u &&
           load && load->op == IR_LOAD && load->ops[0] == address->result &&
           load->u.mem.access_bytes == 2u && !(load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));
}

typedef struct {
    IrInst *src;
    IrInst *dst;
    IrInst *sum;
    uint64_t bias;
} WordCopy;

static int word_copy(const IrFunc *f, IrInst *store, WordCopy *copy)
{
    const IrInst *load = f->values[store->ops[1]].def_inst;
    const IrInst *extend;
    unsigned addresses = 0;

    if (!load || load->op != IR_LOAD || load->block_id != store->block_id ||
        load->u.mem.access_bytes != 2u || store->u.mem.access_bytes != 2u ||
        !store->u.mem.declared_array_element ||
        ir_inst_may_stop_control(load)) {
        return 0;
    }

    copy->src = f->values[load->ops[0]].def_inst;
    copy->dst = f->values[store->ops[0]].def_inst;

    for (unsigned side = 0; side < 2u; ++side) {
        const IrInst *addr = side ? copy->dst : copy->src;

        if (!addr || addr->op != IR_PTR_ADD || addr->op_count != 2u ||
            addr->block_id != store->block_id ||
            addr->addr_space != (side ? AS_NEAR : AS_ROM) || f->values[addr->result].use_count != 1u ||
            !f->values[addr->ops[0]].def_inst || f->values[addr->ops[0]].def_inst->op != IR_SYM_ADDR) {
            return 0;
        }
    }

    // Both address calculations must follow the previous store so the first pair dominates
    for (const IrInst *scan = store->prev; scan && scan->op != IR_STORE; scan = scan->prev) {
        if (scan == copy->src || scan == copy->dst) {
            ++addresses;
        }
    }

    extend = f->values[copy->src->ops[1]].def_inst;

    if (addresses != 2u || !extend || extend->op != IR_ZEXT || copy->dst->u.ptr_add.scale != 2u ||
        f->values[copy->dst->ops[1]].type != IR_U16) {
        return 0;
    }

    // Byte-addressed ROM reads already have their displacements and share a byte index
    if (copy->src->u.ptr_add.scale == 1u) {
        copy->sum = NULL;
        return f->values[extend->ops[0]].type == IR_U16;
    }

    if (copy->src->u.ptr_add.scale != 2u || !load->u.mem.declared_array_element ||
        copy->src->u.ptr_add.imm_offset || f->values[copy->src->ops[0]].def_inst->u.sym.offset) {
        return 0;
    }

    copy->sum = f->values[extend->ops[0]].def_inst;
    return copy->sum && copy->sum->op == IR_ADD && copy->sum->type == IR_U16 &&
           is_const_val(f, copy->sum->ops[1], &copy->bias);
}

// Use the first valid ROM subscript as the origin, including any unsigned wrap in i + bias
void ir_share_copy_offsets(IrFunc *f, const Parser *p)
{
    int changed = 0;

    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *b = f->blocks[i];
        WordCopy copies[16];
        WordCopy *first = copies;
        IrValId one, dst;
        unsigned j;
        unsigned count = 0;

        for (IrInst *inst = b->first; inst; inst = inst->next) {
            if (ir_inst_may_stop_control(inst)) {
                break;
            }

            if (inst->op == IR_STORE) {
                if (count == sizeof copies / sizeof copies[0] || !word_copy(f, inst, &copies[count])) {
                    break;
                }

                ++count;
            }
        }

        if (count < 2u) {
            continue;
        }

        // The first word fits in 64 KiB, so adding up to 16383 words cannot wrap its subscript
        if ((first->sum && !symbol_object_bytes(f, p, first->src->ops[0])) || first->dst->u.ptr_add.imm_offset ||
            f->values[first->dst->ops[0]].def_inst->u.sym.offset) {
            continue;
        }

        for (j = 1; j < count; ++j) {
            WordCopy *copy = &copies[j];

            if (copy->dst->ops[0] != first->dst->ops[0] || copy->dst->ops[1] != first->dst->ops[1]) {
                break;
            }

            if (!first->sum) {
                if (copy->sum || copy->src->ops[1] != first->src->ops[1]) {
                    break;
                }
            } else if (!copy->sum || copy->src->ops[0] != first->src->ops[0] ||
                       copy->sum->ops[0] != first->sum->ops[0] ||
                       copy->bias < first->bias || copy->bias - first->bias > 16383u) {
                break;
            }
        }

        if (j != count) {
            continue;
        }

        // Set up Y before the grid read so the source offset can go straight into X
        IrInst *before = !first->sum && f->values[first->dst->ops[1]].is_param ? b->first : first->dst;

        one = insert_const_before(f, b, before, IR_U16, 1u)->result;
        dst = insert_binary_before(f, b, before, IR_SHL, IR_U16, first->dst->ops[1], one);

        for (j = 0; j < count; ++j) {
            WordCopy *copy = &copies[j];

            if (first->sum) {
                copy->src->ops[1] = first->sum->result;
                copy->src->u.ptr_add.imm_offset = (int32_t)(2u * (copy->bias - first->bias));
            }

            copy->dst->ops[1] = dst;
            copy->dst->u.ptr_add.scale = 1u;
            copy->dst->u.ptr_add.flags |= IR_MEM_PREFER_Y | IR_MEM_IN_OBJECT;
        }

        changed = 1;
    }

    if (changed) {
        ir_dce(f);
    }
}

void ir_order_near_word_reads(IrFunc *f)
{
    uint32_t i;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    for (i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];
        IrInst *upper = block->first;
        IrInst *lower;
        const IrInst *branch;
        const IrInst *check;
        const IrInst *anchor = NULL;
        uint32_t operand;

        if (!block->loop_depth || block->pred_count != 1u || !adjacent_near_word_read(upper)) {
            continue;
        }

        lower = upper->next->next;
        branch = f->blocks[block->preds[0]]->last;

        if (!adjacent_near_word_read(lower) || !branch || branch->op != IR_COND_BR ||
            upper->ops[0] != lower->ops[0] || upper->ops[1] != lower->ops[1] ||
            upper->u.ptr_add.scale != lower->u.ptr_add.scale ||
            (int64_t)upper->u.ptr_add.imm_offset - lower->u.ptr_add.imm_offset != 2) {
            continue;
        }

        check = f->values[branch->ops[0]].def_inst;

        if (!check || check->op != IR_CMP || check->block_id != branch->block_id) {
            continue;
        }

        for (operand = 0; operand < check->op_count; ++operand) {
            const IrInst *load = f->values[check->ops[operand]].def_inst;
            const IrInst *address = load && load->op == IR_LOAD ? f->values[load->ops[0]].def_inst : NULL;

            if (adjacent_near_word_read(address) && address->next == load &&
                address->block_id == branch->block_id && address->ops[0] == lower->ops[0] &&
                address->ops[1] == lower->ops[1] && address->u.ptr_add.scale == lower->u.ptr_add.scale &&
                (int64_t)lower->u.ptr_add.imm_offset - address->u.ptr_add.imm_offset == 2) {
                anchor = address;
                break;
            }
        }

        if (anchor) {
            IrInst *read = lower->next;

            // Read the two unchecked words in address order so the index only moves forward
            ir_block_remove(block, lower);
            ir_block_remove(block, read);
            ir_block_insert_before(block, upper, lower);
            ir_block_insert_before(block, upper, read);
        }
    }
}

// A store cannot change a local slot read when it targets a global, another slot, other bytes of
// the same slot, or the caller's result buffer, which existed before this call made its locals
static int store_misses_slot_read(const IrFunc *f, const IrInst *store, const IrInst *load)
{
    MemRoot read;
    MemRoot write;

    if (store->op != IR_STORE || !store->u.mem.access_bytes || !load->u.mem.access_bytes ||
        (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    resolve_mem_root(f, load->ops[0], &read);
    resolve_mem_root(f, store->ops[0], &write);

    if (read.kind != MROOT_SLOT || !read.exact_off) {
        return 0;
    }

    if (write.kind == MROOT_SYM) {
        return 1;
    }

    if (write.kind == MROOT_SLOT) {
        return write.slot_id != read.slot_id ||
               (write.exact_off && mem_ranges_disjoint(write.offset, store->u.mem.access_bytes,
                                                       read.offset, load->u.mem.access_bytes));
    }

    return root_is_result_addr(f, &write);
}

static int sink_load_to_consumer(IrFunc *f, int reduce_strength)
{
    uint32_t bi;
    int changed = 0;

    ir_func_recompute_uses(f);

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst = b->last;

        while (inst) {
            IrInst *prev = inst->prev;
            int binary32 = reduce_strength && inst->type == IR_F32;

            if (reduce_strength && inst->op == IR_LOAD &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                IrInst *use = after_ring_index_update(f, inst);

                if (use) {
                    // Keep the loaded value in A for the address calculation that uses it first
                    ir_block_remove(b, inst);
                    ir_block_insert_before(b, use, inst);
                    changed = 1;
                    inst = prev;
                    continue;
                }
            }

            if (inst->op == IR_LOAD && inst->result != IR_VAL_NONE &&
                f->values[inst->result].use_count == 1u &&
                (ir_type_bytes(inst->type) <= 2u || binary32) &&
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0) {
                IrInst *scan = inst->next;
                IrInst *target = NULL;
                IrInst *field = NULL;
                int crossed_float = 0;

                if (inst->type == IR_PTR16 && scan && scan->op == IR_PTR_ADD &&
                    scan->op_count == 1u && scan->ops[0] == inst->result &&
                    f->values[scan->result].use_count == 1u) {
                    field = scan;
                }

                while (scan) {
                    if (binary32) {
                        if (is_binary32_arithmetic(scan)) {
                            if (ir_inst_uses_value(scan, inst->result)) {
                                if (crossed_float) {
                                    target = scan;
                                }

                                break;
                            }

                            // These helpers write scratch without changing program memory
                            crossed_float = 1;
                        } else if (scan->op != IR_CONST && scan->op != IR_SYM_ADDR &&
                                   scan->op != IR_PTR_ADD && scan->op != IR_NOP &&
                                   scan->op != IR_LOAD) {
                            break;
                        }
                    }

                    if (scan->op == IR_STORE && scan->ops[1] == inst->result &&
                        scan->ops[0] != inst->result) {
                        target = scan;
                        break;
                    }

                    if (field && scan->op == IR_STORE && scan->ops[0] == field->result) {
                        target = scan;
                        break;
                    }

                    if (store_misses_slot_read(f, scan, inst)) {
                        scan = scan->next;
                        continue;
                    }

                    if (ir_op_has_side_effect(scan->op) || scan->op == IR_BITFIELD_GET ||
                        (scan->op == IR_SLOT_LOAD && scan->u.slot.mem_flags) ||
                        (scan->op == IR_LOAD &&
                         (scan->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
                        break;
                    }

                    scan = scan->next;
                }

                if (target && inst->next != target && (!field || field->next != target)) {
                    ir_block_remove(b, inst);
                    ir_block_insert_before(b, target, inst);

                    if (field) {
                        ir_block_remove(b, field);
                        ir_block_insert_before(b, target, field);
                    }

                    changed = 1;
                }
            }

            inst = prev;
        }
    }

    return changed;
}

typedef struct {
    uint32_t address_uses;
    uint32_t direct_reads;
    uint32_t direct_writes;
    uint32_t used_extent;
    int observed;
    int mixed_elements;
    int direct_slot_access;
    IrType element_type;
    IrAddrSpace element_space;
    IrSlotId *elements;
} LocalSlotUses;

static IrSlotId fixed_local_access(const IrFunc *f, const IrInst *inst)
{
    if (inst->op == IR_SLOT_STORE || inst->op == IR_SLOT_LOAD) {
        return inst->u.slot.slot_id;
    }

    if (inst->op == IR_STORE || inst->op == IR_LOAD) {
        const IrInst *address = f->values[inst->ops[0]].def_inst;

        if (address && address->op == IR_SLOT_ADDR && address->u.slot.offset >= 0 &&
            inst->u.mem.access_bytes && (uint64_t)address->u.slot.offset +
            inst->u.mem.access_bytes <= f->slots[address->u.slot.slot_id].size) {
            return address->u.slot.slot_id;
        }
    }

    return IR_SLOT_NONE;
}

static void count_local_access(const IrFunc *f, const IrInst *inst, LocalSlotUses *uses)
{
    IrSlotId slot = fixed_local_access(f, inst);
    LocalSlotUses *use;
    const IrValue *value;
    uint32_t bytes;

    if (slot == IR_SLOT_NONE) {
        return;
    }

    use = &uses[slot];

    if (inst->op == IR_SLOT_LOAD || inst->op == IR_SLOT_STORE) {
        use->direct_slot_access = 1;
        use->observed |= inst->op == IR_SLOT_LOAD || (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));
        return;
    }

    if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
        use->observed = 1;
        return;
    }

    if (inst->op == IR_LOAD) {
        ++use->direct_reads;
        value = &f->values[inst->result];
    } else {
        ++use->direct_writes;
        value = &f->values[inst->ops[1]];
    }

    bytes = ir_type_bytes(value->type);
    uint32_t end = (uint32_t)f->values[inst->ops[0]].def_inst->u.slot.offset + inst->u.mem.access_bytes;

    if (end > use->used_extent) {
        use->used_extent = end;
    }

    if (use->element_type == IR_VOID) {
        use->element_type = value->type;
        use->element_space = value->addr_space;
    }

    if (use->element_type != value->type || use->element_space != value->addr_space || !bytes ||
        bytes != inst->u.mem.access_bytes || f->values[inst->ops[0]].def_inst->u.slot.offset % bytes) {
        use->mixed_elements = 1;
    }
}

static int fold_private_partial_word(IrFunc *f, IrBlock *block, IrInst *load, const LocalSlotUses *use)
{
    if (load->op != IR_LOAD || load->u.mem.access_bytes != 2u ||
        (load->type != IR_I16 && load->type != IR_U16) || use->direct_slot_access ||
        use->direct_reads != 1u || use->direct_writes != 1u || use->address_uses != 2u) {
        return 0;
    }

    for (IrInst *store = load->prev; store; store = store->prev) {
        if (store->op == IR_STORE && store->ops[0] == load->ops[0] &&
            store->u.mem.access_bytes == 1u && ir_type_is_int(f->values[store->ops[1]].type) &&
            ir_type_bytes(f->values[store->ops[1]].type) == 1u) {
            // The private slot has one written byte. The other byte can take any value
            load->op = IR_ZEXT;
            load->op_count = 1u;
            load->ops[0] = store->ops[1];
            ir_block_remove(block, store);
            return 1;
        }
    }

    return 0;
}

// Promote fixed, non-overlapping elements only when every use of the object's address is accounted for
static int simplify_private_local_accesses(IrFunc *f)
{
    uint32_t slots = f->slot_count;
    LocalSlotUses *uses;
    uint32_t bi, i;
    int changed = 0;
    int promoted = 0;

    if (!slots) {
        return 0;
    }

    uses = calloc(slots, sizeof *uses);

    if (!uses) {
        fputs("zicc: out of memory counting local slot uses\n", stderr);
        exit(EXIT_FAILURE);
    }

    ir_func_recompute_uses(f);

    for (bi = 0; bi < f->block_count; ++bi) {
        IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM) {
                free(uses);
                return 0;
            }

            if (inst->op == IR_SLOT_ADDR) {
                uses[inst->u.slot.slot_id].address_uses += f->values[inst->result].use_count;
            } else {
                count_local_access(f, inst, uses);
            }
        }
    }

    for (i = 0; i < slots; ++i) {
        LocalSlotUses *use = &uses[i];
        uint32_t bytes = ir_type_bytes(use->element_type);

        // The last use of a scalar's address can disappear when its pointer copy is dead
        if (f->slots[i].addr_taken && !f->slots[i].is_param && !f->slots[i].is_volatile &&
            !f->slots[i].is_aggregate && !use->address_uses && use->direct_slot_access) {
            f->slots[i].addr_taken = 0;
            promoted = 1;
        }

        // Limit the number of new scalar slots entering the dominance-frontier pass
        if (!use->observed && !use->direct_slot_access && !use->mixed_elements && use->direct_reads &&
            use->address_uses == use->direct_reads + use->direct_writes && !f->slots[i].is_volatile &&
            !f->slots[i].is_param && bytes && use->used_extent / bytes <= 64u) {
            use->elements = calloc(use->used_extent / bytes, sizeof *use->elements);

            if (!use->elements) {
                fputs("zicc: out of memory promoting local elements\n", stderr);
                exit(EXIT_FAILURE);
            }
        }
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;
            IrSlotId slot = fixed_local_access(f, inst);

            if (slot != IR_SLOT_NONE && slot < slots && !f->slots[slot].is_param &&
                !f->slots[slot].is_volatile && !uses[slot].observed) {
                LocalSlotUses *use = &uses[slot];

                if (fold_private_partial_word(f, block, inst, use)) {
                    changed = 1;
                } else if ((inst->op == IR_STORE || inst->op == IR_SLOT_STORE) &&
                    use->address_uses == use->direct_writes) {
                    ir_block_remove(block, inst);
                    changed = 1;
                } else if (inst->op == IR_LOAD && use->direct_slot_access &&
                           !use->mixed_elements && use->address_uses == use->direct_reads + use->direct_writes &&
                           f->slots[slot].size == ir_type_bytes(inst->type) &&
                           f->values[inst->ops[0]].def_inst->u.slot.offset == 0) {
                    inst->op = IR_SLOT_LOAD;
                    inst->op_count = 0;
                    memset(&inst->u, 0, sizeof inst->u);
                    inst->u.slot.slot_id = slot;
                    changed = 1;
                    promoted = 1;
                } else if (use->elements) {
                    uint32_t bytes = ir_type_bytes(use->element_type);
                    uint32_t offset = (uint32_t)f->values[inst->ops[0]].def_inst->u.slot.offset;
                    IrSlotId *element = &use->elements[offset / bytes];

                    if (!*element) {
                        char name[80];

                        snprintf(name, sizeof name, "%s+%u", f->slots[slot].name, offset);
                        *element = ir_func_add_slot(f, name, bytes, f->slots[slot].align,
                                                    use->element_type, use->element_space);
                    }

                    if (inst->op == IR_LOAD) {
                        inst->op = IR_SLOT_LOAD;
                        inst->op_count = 0;
                    } else {
                        inst->op = IR_SLOT_STORE;
                        inst->ops[0] = inst->ops[1];
                        inst->op_count = 1;
                    }

                    inst->u.slot.slot_id = *element;
                    inst->u.slot.offset = 0;
                    inst->u.slot.mem_flags = 0;
                    promoted = 1;
                }
            } else if (inst->op == IR_SLOT_STORE && inst->u.slot.slot_id < slots &&
                       !f->slots[inst->u.slot.slot_id].is_param &&
                       !f->slots[inst->u.slot.slot_id].is_volatile &&
                       !uses[inst->u.slot.slot_id].observed &&
                       uses[inst->u.slot.slot_id].address_uses == 0u) {
                ir_block_remove(block, inst);
                changed = 1;
            }

            inst = next;
        }
    }

    for (i = 0; i < slots; ++i) {
        free(uses[i].elements);
    }

    free(uses);

    if (promoted) {
        ir_mem2reg(f);
    }

    return changed || promoted;
}

typedef struct {
    const Symbol *array;
    IrValId index;
    uint32_t scale;
    int64_t offset;
} ByteStoreAddress;

static int array_byte_address(const IrFunc *f, IrValId addr, ByteStoreAddress *out)
{
    const IrInst *base = f->values[addr].def_inst;

    out->index = IR_VAL_NONE;
    out->scale = 0;
    out->offset = 0;

    if (base && base->op == IR_PTR_ADD) {
        out->offset = base->u.ptr_add.imm_offset;

        if (base->op_count == 2u) {
            out->index = base->ops[1];
            out->scale = base->u.ptr_add.scale;
        }

        base = f->values[base->ops[0]].def_inst;
    }

    if (!base || base->op != IR_SYM_ADDR || base->addr_space != AS_NEAR ||
        !base->u.sym.sym || !base->u.sym.sym->type.array) {
        return 0;
    }

    out->array = base->u.sym.sym;
    out->offset += base->u.sym.offset;
    return 1;
}

static int adjacent_array_bytes(const IrFunc *f, const Parser *p, const IrInst *low, const IrInst *high)
{
    ByteStoreAddress a, b;
    uint64_t last;

    if (!array_byte_address(f, low->ops[0], &a) || !array_byte_address(f, high->ops[0], &b) ||
        a.array != b.array || a.index != b.index || a.scale != b.scale ||
        a.offset < 0 || a.offset + 1 != b.offset) {
        return 0;
    }

    last = (uint64_t)b.offset;

    if (a.index != IR_VAL_NONE) {
        if (ir_type_bytes(f->values[a.index].type) > 2u) {
            return 0;
        }

        last += ir_unsigned_max_at(f, a.index, low->block_id) * a.scale;
    }

    return last < ast_type_width(p, a.array->type);
}

static IrInst *byte_check_load(IrFunc *f, const IrBlock *block, uint64_t *expected)
{
    const IrInst *branch = block->last;
    IrInst *cmp, *load;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return NULL;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP || cmp->u.cmp.pred != IR_CMP_NE ||
        cmp->block_id != block->id || f->values[cmp->result].use_count != 1u ||
        !is_const_val(f, cmp->ops[1], expected) || *expected > UINT8_MAX) {
        return NULL;
    }

    load = f->values[cmp->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->type != IR_U8 || load->block_id != block->id ||
        load->u.mem.access_bytes != 1u || (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u) {
        return NULL;
    }

    return load;
}

static int value_used_outside_block(const IrFunc *f, IrValId value, IrBlockId block_id)
{
    for (uint32_t i = 0; i < f->block_count; ++i) {
        const IrBlock *block = f->blocks[i];

        if (block->id == block_id) {
            continue;
        }

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            if (ir_inst_uses_value(inst, value)) {
                return 1;
            }
        }
    }

    return 0;
}

static int combine_byte_checks(IrFunc *f, const Parser *p, IrBlock *first)
{
    IrBlock *second;
    IrInst *low, *high, *cmp;
    const IrInst *addr_lo, *addr_hi;
    uint64_t lo, hi;

    low = byte_check_load(f, first, &lo);

    if (!low) {
        return 0;
    }

    second = f->blocks[first->last->u.cond_br.false_target];
    high = byte_check_load(f, second, &hi);

    if (!high || second == first || second->pred_count != 1u ||
        first->last->u.cond_br.true_target != second->last->u.cond_br.true_target ||
        second->last->u.cond_br.false_target == second->id) {
        return 0;
    }

    addr_lo = f->values[low->ops[0]].def_inst;
    addr_hi = f->values[high->ops[0]].def_inst;

    if (!addr_lo || addr_lo->op != IR_SYM_ADDR || addr_lo->addr_space != AS_NEAR ||
        !addr_hi || addr_hi->op != IR_SYM_ADDR || addr_hi->addr_space != AS_NEAR ||
        !addr_lo->u.sym.sym || addr_lo->u.sym.sym != addr_hi->u.sym.sym ||
        addr_lo->u.sym.offset < 0 || (int64_t)addr_lo->u.sym.offset + 1 != addr_hi->u.sym.offset ||
        (uint64_t)addr_hi->u.sym.offset >= ast_type_width(p, addr_hi->u.sym.sym->type)) {
        return 0;
    }

    for (const IrInst *inst = low->next; inst != first->last; inst = inst->next) {
        if (ir_op_has_side_effect(inst->op)) {
            return 0;
        }
    }

    for (const IrInst *inst = second->first; inst != second->last; inst = inst->next) {
        if (inst != high && inst != addr_hi && inst->op != IR_CONST &&
            inst->result != second->last->ops[0]) {
            return 0;
        }

        // The first check will bypass this block, so its values must stay local
        if (inst->result != IR_VAL_NONE && value_used_outside_block(f, inst->result, second->id)) {
            return 0;
        }
    }

    cmp = f->values[first->last->ops[0]].def_inst;
    low->type = IR_U16;
    low->u.mem.access_bytes = 2u;
    f->values[low->result].type = IR_U16;
    memset(&f->values[low->result].known, 0, sizeof f->values[low->result].known);
    cmp->ops[1] = insert_const_before(f, first, cmp, IR_U16, lo | (hi << 8u))->result;
    first->last->u.cond_br.false_target = second->last->u.cond_br.false_target;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return 1;
}

static IrValId byte_pair_word(const IrFunc *f, const IrInst *low, const IrInst *high)
{
    const IrInst *lo = f->values[low->ops[1]].def_inst;
    const IrInst *hi = f->values[high->ops[1]].def_inst;
    const IrInst *mask;
    const IrInst *shift;
    IrValId word;
    uint64_t constant;

    if (!lo || lo->op != IR_TRUNC || !hi || hi->op != IR_TRUNC) {
        return IR_VAL_NONE;
    }

    word = lo->ops[0];
    mask = f->values[word].def_inst;

    if (mask && mask->op == IR_AND && is_const_val(f, mask->ops[1], &constant) && constant == 255u) {
        word = mask->ops[0];
    }

    shift = f->values[hi->ops[0]].def_inst;

    if (ir_type_bytes(f->values[word].type) != 2u || !shift ||
        (shift->op != IR_LSHR && shift->op != IR_ASHR) || shift->ops[0] != word ||
        !is_const_val(f, shift->ops[1], &constant) || constant != 8u) {
        return IR_VAL_NONE;
    }

    return word;
}

static int fuse_byte_stores(IrFunc *f, const Parser *p)
{
    int changed = 0;
    uint32_t i;

    for (i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];
        IrInst *low = NULL;
        IrInst *inst = block->first;

        while (inst) {
            IrInst *next = inst->next;

            if (inst->op == IR_STORE && inst->u.mem.access_bytes == 1u &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                IrValId word = low ? byte_pair_word(f, low, inst) : IR_VAL_NONE;

                if (word != IR_VAL_NONE && adjacent_array_bytes(f, p, low, inst)) {
                    low->ops[1] = word;
                    low->u.mem.access_bytes = 2u;
                    low->u.mem.flags &= inst->u.mem.flags;
                    ir_block_remove(block, inst);
                    low = NULL;
                    changed = 1;
                } else {
                    low = inst;
                }
            } else if (!is_gvn_pure(inst)) {
                // An intervening load or call might observe the first byte
                low = NULL;
            }

            inst = next;
        }
    }

    return changed;
}

typedef struct {
    IrValId left;
    IrValId right;
    int order; // Signed or unsigned ordering once a relational test is seen
    unsigned leaves;
    unsigned visited;
    uint64_t less;
    uint64_t equal;
    uint64_t greater;
} ComparisonMask;

static int collect_comparison_bits(const IrFunc *f, const IrInst *node, unsigned mask_bytes,
                                   ComparisonMask *bits)
{
    uint64_t shift = 0;
    uint64_t bit;
    unsigned operand_bytes;
    unsigned mask;
    int reversed;
    IrCmpPred pred;

    if (!node || ++bits->visited > 31u || ir_type_bytes(node->type) != mask_bytes) {
        return 0;
    }

    if (node->op == IR_OR) {
        const IrInst *left = f->values[node->ops[0]].def_inst;
        const IrInst *right = f->values[node->ops[1]].def_inst;

        return f->values[node->ops[0]].use_count == 1u && f->values[node->ops[1]].use_count == 1u &&
               collect_comparison_bits(f, left, mask_bytes, bits) &&
               collect_comparison_bits(f, right, mask_bytes, bits);
    }

    if (node->op == IR_SHL && is_const_val(f, node->ops[1], &shift) && shift < mask_bytes * 8u) {
        node = f->values[node->ops[0]].def_inst;
    }

    if (!node || node->op != IR_ZEXT || ir_type_bytes(node->type) != mask_bytes) {
        return 0;
    }

    node = f->values[node->ops[0]].def_inst;

    if (!node || node->op != IR_CMP || !ir_type_is_int(f->values[node->ops[0]].type) ||
        !ir_type_is_int(f->values[node->ops[1]].type)) {
        return 0;
    }

    operand_bytes = ir_type_bytes(f->values[node->ops[0]].type);

    if (operand_bytes < 2u || operand_bytes != ir_type_bytes(f->values[node->ops[1]].type)) {
        return 0;
    }

    if (!bits->leaves) {
        bits->left = node->ops[0];
        bits->right = node->ops[1];
    }

    reversed = node->ops[0] != bits->left;

    if (node->ops[reversed] != bits->left || node->ops[!reversed] != bits->right) {
        return 0;
    }

    pred = node->u.cmp.pred;

    if (pred != IR_CMP_EQ && pred != IR_CMP_NE) {
        int order = pred >= IR_CMP_SLT ? -1 : 1;

        if (bits->order && bits->order != order) {
            return 0;
        }

        bits->order = order;
    }

    // Each bit has three possible answers: less, equal and greater
    switch (pred) {
    case IR_CMP_EQ:
        mask = 2u;
        break;
    case IR_CMP_NE:
        mask = 5u;
        break;
    case IR_CMP_ULT:
    case IR_CMP_SLT:
        mask = 1u;
        break;
    case IR_CMP_ULE:
    case IR_CMP_SLE:
        mask = 3u;
        break;
    case IR_CMP_UGT:
    case IR_CMP_SGT:
        mask = 4u;
        break;
    case IR_CMP_UGE:
    case IR_CMP_SGE:
        mask = 6u;
        break;
    default:
        return 0;
    }

    bit = UINT64_C(1) << shift;
    bits->less |= (mask & (reversed ? 4u : 1u)) ? bit : 0u;
    bits->equal |= (mask & 2u) ? bit : 0u;
    bits->greater |= (mask & (reversed ? 1u : 4u)) ? bit : 0u;
    ++bits->leaves;
    return 1;
}

static int fold_comparison_masks(IrFunc *f)
{
    int changed = 0;

    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *b = f->blocks[i];

        for (IrInst *node = b->last; node; node = node->prev) {
            ComparisonMask bits = {0};
            unsigned mask_bytes = ir_type_bytes(node->type);
            IrBlock *order;
            IrBlock *join;
            IrValId equal;
            IrValId less;
            IrValId greater;
            IrValId result;
            IrValId is_equal;
            IrValId is_less;

            if (node->op != IR_OR || !ir_type_is_int(node->type) || mask_bytes < 2u ||
                !f->values[node->result].use_count ||
                !collect_comparison_bits(f, node, mask_bytes, &bits) || bits.leaves < 3u || !bits.order) {
                continue;
            }

            order = ir_func_add_block(f, "compare_order");
            join = ir_func_add_block(f, "compare_join");
            result = ir_block_add_param(f, join, node->type, AS_NONE);

            // Finish the original block with two tests and resume its tail at the join
            while (node->next) {
                IrInst *tail = node->next;

                ir_block_remove(b, tail);
                ir_block_append(join, tail);

                if (tail->result != IR_VAL_NONE) {
                    f->values[tail->result].def_block = join->id;
                }
            }

            ir_func_replace_all_uses(f, node->result, result);
            ir_block_remove(b, node);
            equal = ir_build_const(f, b, node->type, bits.equal)->result;
            is_equal = ir_build_cmp(f, b, IR_CMP_EQ, bits.left, bits.right)->result;
            ir_build_cond_br(f, b, is_equal, join->id, &equal, 1, order->id, NULL, 0);
            less = ir_build_const(f, order, node->type, bits.less)->result;
            greater = ir_build_const(f, order, node->type, bits.greater)->result;
            is_less = ir_build_cmp(f, order, bits.order < 0 ? IR_CMP_SLT : IR_CMP_ULT,
                                   bits.left, bits.right)->result;
            ir_build_cond_br(f, order, is_less, join->id, &less, 1, join->id, &greater, 1);
            changed = 1;
            break;
        }
    }

    return changed;
}


static int fold_guarded_negation(IrFunc *f, IrBlock *block)
{
    IrInst *branch = block->last;
    const IrInst *cmp;
    IrBlock *zero_arm;
    IrBlock *neg_arm;
    const IrInst *zero_exit;
    const IrInst *neg_exit;
    IrInst *neg;
    IrValId input;
    uint64_t zero;
    int equal;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return 0;
    }

    cmp = f->values[branch->ops[0]].def_inst;

    if (!cmp || cmp->op != IR_CMP || (cmp->u.cmp.pred != IR_CMP_EQ && cmp->u.cmp.pred != IR_CMP_NE) ||
        !is_const_val(f, cmp->ops[1], &zero) || zero) {
        return 0;
    }

    input = cmp->ops[0];
    equal = cmp->u.cmp.pred == IR_CMP_EQ;
    zero_arm = f->blocks[equal ? branch->u.cond_br.true_target : branch->u.cond_br.false_target];
    neg_arm = f->blocks[equal ? branch->u.cond_br.false_target : branch->u.cond_br.true_target];
    zero_exit = zero_arm->last;
    neg_exit = neg_arm->last;

    if (zero_arm == neg_arm || zero_arm->pred_count != 1u || neg_arm->pred_count != 1u ||
        !zero_exit || zero_exit->op != IR_BR || zero_exit->u.br.args.count != 1u ||
        !neg_exit || neg_exit->op != IR_BR || neg_exit->u.br.args.count != 1u ||
        zero_exit->u.br.target != neg_exit->u.br.target ||
        !is_const_val(f, zero_exit->u.br.args.items[0], &zero) || zero) {
        return 0;
    }

    neg = f->values[neg_exit->u.br.args.items[0]].def_inst;

    if (!neg || neg->block_id != neg_arm->id || !ir_type_is_int(neg->type) ||
        neg->type != f->values[input].type || f->values[neg->result].use_count != 1u ||
        !((neg->op == IR_NEG && neg->ops[0] == input) ||
          (neg->op == IR_SUB && neg->ops[1] == input &&
           is_const_val(f, neg->ops[0], &zero) && !zero))) {
        return 0;
    }

    for (const IrInst *scan = zero_arm->first; scan != zero_exit; scan = scan->next) {
        if (scan->op != IR_CONST && scan->op != IR_NOP) {
            return 0;
        }
    }

    for (const IrInst *scan = neg_arm->first; scan != neg_exit; scan = scan->next) {
        if (scan != neg && scan->op != IR_CONST && scan->op != IR_NOP) {
            return 0;
        }
    }

    // Negating zero already gives the value from the zero arm
    ir_block_remove(neg_arm, neg);
    ir_block_remove(block, branch);
    neg->op = IR_NEG;
    neg->ops[0] = input;
    neg->op_count = 1u;
    ir_block_append(block, neg);
    f->values[neg->result].def_block = block->id;
    ir_build_br(f, block, neg_exit->u.br.target, &neg->result, 1u);
    return 1;
}

static const IrInst *stack_byte_test(const IrFunc *f, const IrInst *cmp, uint16_t *byte)
{
    const IrInst *load = f->values[cmp->ops[0]].def_inst;
    const IrInst *address;
    uint64_t literal;

    if (!load || load->op != IR_LOAD || load->block_id != cmp->block_id ||
        (load->type != IR_I8 && load->type != IR_U8) ||
        f->values[cmp->ops[1]].type != load->type ||
        load->u.mem.access_bytes != 1u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        f->values[load->result].use_count != 1u || !is_const_val(f, cmp->ops[1], &literal)) {
        return NULL;
    }

    address = f->values[load->ops[0]].def_inst;

    if (!address || address->op != IR_SLOT_ADDR) {
        return NULL;
    }

    for (const IrInst *scan = load->next; scan && scan != cmp; scan = scan->next) {
        if (scan->op != IR_CONST && scan->op != IR_NOP) {
            return NULL;
        }
    }

    *byte = (uint8_t)literal;
    return load;
}

static int pack_stack_byte_test(IrFunc *f, IrBlock *block)
{
    IrInst *branch = block->last;
    const IrInst *first;
    const IrInst *second;
    const IrInst *left;
    const IrInst *right;
    IrBlock *next;
    IrBlockId exit_id;
    const IrValList *short_args;
    const IrValList *next_args;
    uint64_t short_value;
    uint16_t low, high;
    IrValId pointer, word, literal, result;
    int equal;

    if (!branch || branch->op != IR_COND_BR) {
        return 0;
    }

    first = f->values[branch->ops[0]].def_inst;

    if (!first || first->op != IR_CMP || first->block_id != block->id ||
        f->values[first->result].use_count != 1u ||
        (first->u.cmp.pred != IR_CMP_EQ && first->u.cmp.pred != IR_CMP_NE)) {
        return 0;
    }

    for (const IrInst *scan = first->next; scan != branch; scan = scan->next) {
        if (scan->op != IR_CONST && scan->op != IR_NOP) {
            return 0;
        }
    }

    equal = first->u.cmp.pred == IR_CMP_EQ;
    next = f->blocks[equal ? branch->u.cond_br.true_target : branch->u.cond_br.false_target];
    exit_id = equal ? branch->u.cond_br.false_target : branch->u.cond_br.true_target;
    short_args = equal ? &branch->u.cond_br.false_args : &branch->u.cond_br.true_args;
    next_args = equal ? &branch->u.cond_br.true_args : &branch->u.cond_br.false_args;

    if (next->id == block->id || next->id == exit_id || next->pred_count != 1u ||
        next_args->count || short_args->count != 1u ||
        !is_const_val(f, short_args->items[0], &short_value) || short_value != (uint64_t)!equal ||
        !next->last || next->last->op != IR_BR || next->last->u.br.target != exit_id ||
        next->last->u.br.args.count != 1u) {
        return 0;
    }

    second = f->values[next->last->u.br.args.items[0]].def_inst;

    if (!second || second->op != IR_CMP || second->block_id != next->id ||
        second->u.cmp.pred != first->u.cmp.pred) {
        return 0;
    }

    left = stack_byte_test(f, first, &low);
    right = stack_byte_test(f, second, &high);

    if (!left || !right) {
        return 0;
    }

    for (const IrInst *scan = next->first; scan != next->last; scan = scan->next) {
        if (scan != second && scan != right && scan != f->values[right->ops[0]].def_inst &&
            scan->op != IR_CONST && scan->op != IR_NOP) {
            return 0;
        }
    }

    left = f->values[left->ops[0]].def_inst;
    right = f->values[right->ops[0]].def_inst;

    if (left->u.slot.offset > right->u.slot.offset) {
        const IrInst *swap = left;
        uint16_t byte = low;

        left = right;
        right = swap;
        low = high;
        high = byte;
    }

    if (left->u.slot.slot_id != right->u.slot.slot_id ||
        left->u.slot.offset < 0 || (int64_t)left->u.slot.offset + 1 != right->u.slot.offset ||
        (uint32_t)right->u.slot.offset >= f->slots[left->u.slot.slot_id].size) {
        return 0;
    }

    ir_block_remove(block, branch);
    pointer = ir_build_slot_addr(f, block, left->u.slot.slot_id, left->u.slot.offset)->result;
    word = ir_build_load(f, block, IR_U16, AS_NONE, pointer, AS_STACK, 0, 2u)->result;
    literal = ir_build_const(f, block, IR_U16, low | (high << 8))->result;
    result = ir_build_cmp(f, block, first->u.cmp.pred, word, literal)->result;
    ir_build_br(f, block, exit_id, &result, 1u);
    return 1;
}

// Save one sum across a call instead of saving both incoming register arguments
static void combine_entry_arguments(IrFunc *f, const Parser *p)
{
    IrBlock *entry = f->blocks[0];
    IrInst *call = NULL;
    IrInst *inst;
    IrValId args[2] = {IR_VAL_NONE, IR_VAL_NONE};

    if (!p || p->no_body_optimizations || !f->symbol || f->symbol->param_count < 2 ||
        !ast_register_parameter(p, 0, f->symbol->params[0]) ||
        !ast_register_parameter(p, 1, f->symbol->params[1])) {
        return;
    }

    for (inst = entry->first; inst; inst = inst->next) {
        if (inst->op == IR_INLINE_ASM) {
            return;
        }

        if (!call) {
            if (inst->op == IR_PARAM && inst->u.param.index < 2u) {
                args[inst->u.param.index] = inst->result;
            } else if (inst->op == IR_CALL) {
                call = inst;
            }

            continue;
        }

        if (inst->op != IR_ADD || !ir_type_is_int(inst->type) || ir_type_bytes(inst->type) != 2u) {
            continue;
        }

        if (((inst->ops[0] == args[0] && inst->ops[1] == args[1]) ||
             (inst->ops[0] == args[1] && inst->ops[1] == args[0])) &&
            f->values[inst->ops[0]].use_count == 1u && f->values[inst->ops[1]].use_count == 1u) {
            ir_block_remove(entry, inst);
            ir_block_insert_before(entry, call, inst);
            return;
        }
    }
}

static int forward_tested_load_from_edges(IrFunc *f, IrBlock *block)
{
    const IrInst *branch = block->last;
    IrInst *load = block->first;
    const IrInst *test;
    IrInst *incoming[2];
    IrValId stored[2];
    IrValId value;

    if (block->id == 0 || block->pred_count != 2u || !branch || branch->op != IR_COND_BR ||
        !load || load->op != IR_LOAD || !ir_type_is_int(load->type) ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !load->u.mem.access_bytes || load->u.mem.access_bytes != ir_type_bytes(load->type) ||
        load->u.mem.access_bytes > 2u) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;

    if (!test || test->block_id != block->id || (test->op != IR_CMP && test->op != IR_BOOL) ||
        !ir_inst_uses_value(test, load->result)) {
        return 0;
    }

    // Each edge already has the tested memory value in SSA form
    for (unsigned i = 0; i < 2u; ++i) {
        IrInst *edge = f->blocks[block->preds[i]]->last;
        const IrInst *store;

        if (!edge || edge->op != IR_BR || edge->u.br.target != block->id) {
            return 0;
        }

        store = edge->prev;

        if (!store || store->op != IR_STORE || store->ops[0] != load->ops[0] ||
            store->u.mem.access_bytes != load->u.mem.access_bytes ||
            (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
            f->values[store->ops[1]].type != load->type ||
            f->values[store->ops[1]].addr_space != load->addr_space) {
            return 0;
        }

        incoming[i] = edge;
        stored[i] = store->ops[1];
    }

    value = ir_block_add_param(f, block, load->type, load->addr_space);

    for (unsigned i = 0; i < 2u; ++i) {
        ir_vallist_push(f, &incoming[i]->u.br.args, stored[i]);
    }

    ir_func_replace_all_uses(f, load->result, value);
    ir_block_remove(block, load);
    return 1;
}

int ir_forward_tested_loads(IrFunc *f)
{
    int changed = 0;

    if (f->block_count <= 1u) {
        return 0;
    }

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        changed |= forward_tested_load_from_edges(f, f->blocks[i]);
    }

    return changed;
}

static int observes_loop_store(GvnCtx *gc, const IrInst *inst, const IrInst *store)
{
    switch (inst->op) {
    case IR_LOAD:
        return (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
               mem_access_may_alias(gc, inst->ops[0], inst->u.mem.access_bytes ? inst->u.mem.access_bytes
                                                                            : (uint8_t)ir_type_bytes(inst->type),
                                    store->ops[0], store->u.mem.access_bytes);
    case IR_STORE:
        return (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0u;
    case IR_SLOT_LOAD:
        return (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) != 0u;
    case IR_BITFIELD_GET:
        return 1;
    case IR_INLINE_MARK:
        return 0;
    default:
        return ir_op_has_side_effect(inst->op);
    }
}

// A store has no reader in this loop, and the only way out overwrites it
static int drop_loop_stores_overwritten_at_exit(GvnCtx *gc)
{
    IrFunc *f = gc->f;
    int changed = 0;

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *loop = f->blocks[i];
        const IrInst *branch = loop->last;
        IrBlock *exit;

        if (!branch || branch->op != IR_COND_BR ||
            (branch->u.cond_br.true_target == i) == (branch->u.cond_br.false_target == i)) {
            continue;
        }

        exit = f->blocks[branch->u.cond_br.true_target == i ? branch->u.cond_br.false_target
                                                            : branch->u.cond_br.true_target];

        for (IrInst *store = loop->first; store != branch;) {
            IrInst *next = store->next;
            const IrInst *scan;
            const IrInst *address;

            if (store->op == IR_STORE && store->u.mem.access_bytes &&
                !(store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                address = f->values[store->ops[0]].def_inst;

                if (address && address->op == IR_SYM_ADDR && address->u.sym.sym &&
                    !address->u.sym.is_func_adapter) {
                    for (scan = loop->first; scan != branch; scan = scan->next) {
                        if (observes_loop_store(gc, scan, store)) {
                            break;
                        }
                    }

                    if (scan == branch) {
                        for (scan = exit->first; scan; scan = scan->next) {
                            if (observes_loop_store(gc, scan, store)) {
                                break;
                            }

                            if (scan->op == IR_STORE && scan->ops[0] == store->ops[0] &&
                                scan->u.mem.access_bytes == store->u.mem.access_bytes) {
                                ir_block_remove(loop, store);
                                changed = 1;
                                break;
                            }
                        }
                    }
                }
            }

            store = next;
        }
    }

    return changed;
}

static int specialize_two_pred_shifts(IrFunc *f)
{
    int changed = 0;

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        if (b->pred_count != 2u || b->loop_depth != 0u) {
            continue;
        }

        IrBlock *p0 = f->blocks[b->preds[0]];
        IrBlock *p1 = f->blocks[b->preds[1]];

        if (!p0->last || p0->last->op != IR_BR || p0->last->u.br.target != b->id ||
            !p1->last || p1->last->op != IR_BR || p1->last->u.br.target != b->id ||
            p0 == b || p1 == b) {
            continue;
        }

        for (IrInst *inst = b->first; inst; ) {
            IrInst *next = inst->next;

            if ((inst->op == IR_SHL || inst->op == IR_LSHR || inst->op == IR_ASHR) &&
                inst->op_count == 2u && ir_type_bytes(inst->type) == 2u) {
                IrValId lhs = inst->ops[0];
                IrValId rhs = inst->ops[1];
                const IrValue *rv = (rhs < f->value_count) ? &f->values[rhs] : NULL;

                if (rv && rv->is_param && rv->def_block == b->id && rv->use_count == 1u) {
                    uint32_t pi = rv->def_param_index;
                    uint64_t c0 = 0;
                    uint64_t c1 = 0;

                    if (pi < p0->last->u.br.args.count && pi < p1->last->u.br.args.count &&
                        is_const_val(f, p0->last->u.br.args.items[pi], &c0) && c0 < 16u &&
                        is_const_val(f, p1->last->u.br.args.items[pi], &c1) && c1 < 16u) {
                        const IrValue *lv = (lhs < f->value_count) ? &f->values[lhs] : NULL;
                        int lhs_ok = lv && (lv->is_param
                            ? (lv->def_block != b->id)
                            : (lv->def_inst && (lv->def_inst->op == IR_CONST ||
                               lv->def_block != b->id)));

                        if (lhs_ok) {
                            IrInst *k0 = insert_const_before(f, p0, p0->last, f->values[rhs].type, c0);
                            IrInst *s0 = ir_inst_create(f, inst->op, inst->type, AS_NONE);
                            IrInst *k1 = insert_const_before(f, p1, p1->last, f->values[rhs].type, c1);
                            IrInst *s1 = ir_inst_create(f, inst->op, inst->type, AS_NONE);
                            IrValId merged = ir_block_add_param(f, b, inst->type, AS_NONE);

                            s0->op_count = 2u;
                            s0->ops[0] = lhs;
                            s0->ops[1] = k0->result;
                            ir_block_insert_before(p0, p0->last, s0);
                            f->values[s0->result].def_block = p0->id;

                            s1->op_count = 2u;
                            s1->ops[0] = lhs;
                            s1->ops[1] = k1->result;
                            ir_block_insert_before(p1, p1->last, s1);
                            f->values[s1->result].def_block = p1->id;

                            ir_vallist_push(f, &p0->last->u.br.args, s0->result);
                            ir_vallist_push(f, &p1->last->u.br.args, s1->result);
                            ir_func_replace_all_uses(f, inst->result, merged);
                            ir_block_remove(b, inst);
                            changed = 1;
                        }
                    }
                }
            }

            inst = next;
        }
    }

    return changed;
}

int ir_gvn_optimize(IrFunc *f, const Parser *p)
{
    GvnCtx gc;
    uint32_t nb;
    uint32_t i;
    int alg_changed = 0;
    int uses_dirty = 0;

    if (!f || f->block_count == 0) {
        return 0;
    }

    // Run algebraic/address simplification and short-circuit jump threading until settled
    ir_func_recompute_uses(f);

    for (i = 0; i < 4u; ++i) {
        int step = 0;

        if (simplify_algebraic(f, p, !p || !p->no_strength_reduction)) {
            step = 1;
            alg_changed = 1;
            ir_func_recompute_uses(f);
            uses_dirty = 0;
        }

        if (thread_phi_cond_br(f)) {
            step = 1;
            alg_changed = 1;
            uses_dirty = 0;
        }

        if (!step) {
            break;
        }
    }

    if (uses_dirty) {
        ir_func_recompute_uses(f);
        uses_dirty = 0;
    }

    combine_entry_arguments(f, p);

    if (!p || !p->no_strength_reduction) {
        int interval_changed = 0;

        if (!f->cfg_valid) {
            ir_func_rebuild_cfg(f);
        }

        if (uses_dirty) {
            ir_func_recompute_uses(f);
            uses_dirty = 0;
        }

        for (i = 0; i < f->block_count; ++i) {
            if (fold_word_interval(f, f->blocks[i]) || fold_saturating_subtract(f, f->blocks[i])) {
                alg_changed = 1;
                interval_changed = 1;
                uses_dirty = 1;
            }
        }

        if (interval_changed || !f->cfg_valid) {
            ir_func_rebuild_cfg(f);
        }

        for (i = 0; i < f->block_count; ++i) {
            IrBlock *block = f->blocks[i];
            IrInst *inst = block->first;

            while (block->param_count && inst) {
                IrInst *next = inst->next;

                if (fold_constant_phi_offset(f, block, inst)) {
                    alg_changed = 1;
                    ir_func_recompute_uses(f);
                    uses_dirty = 0;
                }

                inst = next;
            }
        }

        for (i = 0; i < f->block_count; ++i) {
            IrBlock *block = f->blocks[i];
            IrInst *inst = block->first;

            while (inst) {
                IrInst *next = inst->next;

                if (reuse_param_of_op(f, block, inst)) {
                    alg_changed = 1;
                    ir_func_recompute_uses(f);
                    uses_dirty = 0;
                }

                inst = next;
            }
        }
    }

    if (fold_bit_collector_diamonds(f)) {
        alg_changed = 1;
        ir_func_recompute_uses(f);
        uses_dirty = 0;
    }

    if (hoist_common_arm_prefixes(f)) {
        alg_changed = 1;
        ir_func_recompute_uses(f);
        uses_dirty = 0;
    }

    ir_func_compute_doms(f);
    nb = f->block_count;

    if (p && !p->no_body_optimizations && !p->no_strength_reduction) {
        if (uses_dirty) {
            ir_func_recompute_uses(f);
            uses_dirty = 0;
        }

        for (i = 0; i < nb; ++i) {
            IrBlock *block = f->blocks[i];
            int rewrote;

            if (!block->reachable) {
                continue;
            }

            rewrote = combine_byte_checks(f, p, block) || select_range_check(f, block);

            if (!rewrote && test_word_equality_first(f, block)) {
                test_later_word_equalities(f, i, nb);
                rewrote = 1;
            }

            if (rewrote) {
                ir_cfg_simplify(f);
                ir_func_compute_doms(f);
                nb = f->block_count;
                alg_changed = 1;
                uses_dirty = 1;
                break;
            }
        }
    }

    if (!p || (!p->no_copy_selection && !p->no_body_optimizations)) {
        if (uses_dirty) {
            ir_func_recompute_uses(f);
            uses_dirty = 0;
        }

        for (i = 0; i < nb; ++i) {
            IrBlock *block = f->blocks[i];
            IrInst *inst = block->first;

            while (inst) {
                IrInst *next = inst->next;

                if (inst->op == IR_MEMCPY && (forward_local_result(f, block, inst) ||
                    project_local_snapshot(f, block, inst))) {
                    alg_changed = 1;
                    ir_func_recompute_uses(f);
                    uses_dirty = 0;
                }

                inst = next;
            }
        }
    }

    memset(&gc, 0, sizeof gc);
    memset(gc.buckets, 0xFF, sizeof gc.buckets);
    gc.f = f;
    gc.p = p;
    gc.dom_first_child = malloc(nb * sizeof *gc.dom_first_child);
    gc.dom_next_sibling = malloc(nb * sizeof *gc.dom_next_sibling);

    if (!gc.dom_first_child || !gc.dom_next_sibling) {
        fputs("zicc: out of memory in ir_gvn_optimize\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (i = 0; i < nb; ++i) {
        gc.dom_first_child[i] = IR_BLOCK_NONE;
        gc.dom_next_sibling[i] = IR_BLOCK_NONE;
    }

    // Build dominator tree child lists in RPO order
    for (i = 1; i < f->rpo_count; ++i) {
        IrBlockId bid = f->rpo_order[i];
        IrBlockId parent = f->blocks[bid]->idom;

        if (parent != IR_BLOCK_NONE && parent != bid) {
            gc.dom_next_sibling[bid] = gc.dom_first_child[parent];
            gc.dom_first_child[parent] = bid;
        }
    }

    gc.remap_count = f->value_count;
    gc.remap = malloc((gc.remap_count ? gc.remap_count : 1u) * sizeof *gc.remap);

    if (!gc.remap) {
        fputs("zicc: out of memory in ir_gvn_optimize\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (i = 0; i < gc.remap_count; ++i) {
        gc.remap[i] = i;
    }

    gvn_walk_dom(&gc, 0);

    if (gc.any_remapped) {
        ir_func_apply_remap(f, gc.remap, gc.remap_count);
    }

    free(gc.remap);
    gc.remap = NULL;
    gc.remap_count = 0;

    if ((!p || !p->no_body_optimizations) && group_byte_stores(&gc)) {
        alg_changed = 1;
    }

    free(gc.stack);
    free(gc.rom_loads);
    free(gc.mem_loads);
    free(gc.dom_first_child);
    free(gc.dom_next_sibling);

    if (gc.changed) {
        ir_func_recompute_uses(f);
        simplify_algebraic(f, p, !p || !p->no_strength_reduction);
    }

    if ((!p || !p->no_body_optimizations) && fold_comparison_masks(f)) {
        ir_dce(f);
        alg_changed = 1;
    }

    if (bias_signed_cmp_keys(f)) {
        alg_changed = 1;
    }

    if (bias_negative_near_ptrs(f)) {
        alg_changed = 1;
        ir_func_recompute_uses(f);
    }

    if (merge_extreme_sentinels(f)) {
        alg_changed = 1;
    }

    if ((!p || !p->no_body_optimizations) && relax_extreme_updates(f)) {
        alg_changed = 1;
    }

    if (merge_adjacent_same_cond_ifs(f)) {
        alg_changed = 1;
    }

    if (merge_same_cond_value_diamonds(f)) {
        alg_changed = 1;
    }

    if (!p || !p->no_strength_reduction) {
        if (!f->cfg_valid) {
            ir_func_rebuild_cfg(f);
        }

        ir_func_recompute_uses(f);

        for (i = 0; i < f->block_count; ++i) {
            if (fold_guarded_negation(f, f->blocks[i]) || pack_stack_byte_test(f, f->blocks[i])) {
                alg_changed = 1;
                break;
            }
        }
    }

    if (sink_pure_to_cold_block(f)) {
        alg_changed = 1;
    }

    if (sink_load_to_consumer(f, !p || !p->no_strength_reduction)) {
        alg_changed = 1;
    }

    if (p && !p->no_store_fusion && fuse_byte_stores(f, p)) {
        alg_changed = 1;
    }

    // Local dead store elimination: drop earlier non-volatile stores overwritten in the same block
    {
        typedef struct {
            const Symbol *sym;
            IrSlotId slot;
            int32_t offset;
            uint8_t bytes;
        } KilledStore;

        for (i = 0; i < f->block_count; ++i) {
            IrBlock *b = f->blocks[i];
            IrInst *inst = b->last;
            KilledStore killed[16];
            uint32_t kcount = 0;

            while (inst) {
                IrInst *prev = inst->prev;

                if (inst->op == IR_STORE && !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    const Symbol *sym = NULL;
                    IrSlotId slot = IR_SLOT_NONE;
                    int32_t off = 0;
                    IrValId pv = inst->ops[0];
                    const IrInst *pd = (pv < f->value_count && !f->values[pv].is_param)
                                           ? f->values[pv].def_inst
                                           : NULL;

                    while (pd && pd->op == IR_PTR_ADD && pd->op_count == 1u) {
                        off += pd->u.ptr_add.imm_offset;
                        pv = pd->ops[0];
                        pd = (pv < f->value_count && !f->values[pv].is_param)
                                 ? f->values[pv].def_inst
                                 : NULL;
                    }

                    if (pd && pd->op == IR_SYM_ADDR && pd->u.sym.sym) {
                        sym = pd->u.sym.sym;
                        off += pd->u.sym.offset;
                    } else if (pd && pd->op == IR_SLOT_ADDR) {
                        slot = pd->u.slot.slot_id;
                        off += pd->u.slot.offset;
                    }

                    if (sym || slot != IR_SLOT_NONE) {
                        int is_dead = 0;
                        uint32_t k;

                        for (k = 0; k < kcount; ++k) {
                            if (killed[k].sym == sym && killed[k].slot == slot &&
                                killed[k].offset == off &&
                                killed[k].bytes == inst->u.mem.access_bytes) {
                                is_dead = 1;
                                break;
                            }
                        }

                        if (is_dead) {
                            ir_block_remove(b, inst);
                            alg_changed = 1;
                            inst = prev;
                            continue;
                        }

                        if (kcount < 16u) {
                            killed[kcount].sym = sym;
                            killed[kcount].slot = slot;
                            killed[kcount].offset = off;
                            killed[kcount].bytes = inst->u.mem.access_bytes;
                            ++kcount;
                        }
                    } else {
                        kcount = 0;
                    }
                } else if (inst->op == IR_LOAD || inst->op == IR_CALL || inst->op == IR_MEMCPY ||
                           inst->op == IR_MEMSET || inst->op == IR_INLINE_ASM ||
                           inst->op == IR_SLOT_LOAD || inst->op == IR_BITFIELD_GET ||
                           inst->op == IR_BITFIELD_SET ||
                           (inst->op == IR_STORE &&
                            (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
                    kcount = 0;
                }

                inst = prev;
            }
        }
    }

    if (!p || (!p->no_value_reuse && !p->no_body_optimizations)) {
        alg_changed |= drop_loop_stores_overwritten_at_exit(&gc);
        alg_changed |= specialize_two_pred_shifts(f);
    }

    if (alg_changed || gc.changed) {
        ir_dce(f);
    }

    if ((!p || !p->no_body_optimizations) && simplify_private_local_accesses(f)) {
        ir_dce(f);
        alg_changed = 1;
    }

    return alg_changed || gc.changed;
}
