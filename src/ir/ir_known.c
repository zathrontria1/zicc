// Unified SCCP, known-bits, and value-range optimization pass on ZIR

#include "ir_backend.h"
#include "../headers/float_constants.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    LAT_UNDEF = 0,
    LAT_CONST = 1,
    LAT_KNOWN = 2
} LatKind;

typedef struct {
    LatKind kind;
    uint64_t cval;
    uint32_t zero_mask; // bits proven 0 (within low 32 bits)
    uint32_t one_mask; // bits proven 1 (within low 32 bits)
    int64_t smin;
    int64_t smax;
    uint64_t umin;
    uint64_t umax;
    uint8_t widen_hits;
} LatVal;

static uint64_t type_u_mask(IrType t)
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

static uint32_t type_mask32(IrType t)
{
    uint32_t bits = ir_type_bits(t);

    if (bits >= 32u) {
        return 0xFFFFFFFFu;
    }

    if (bits == 0) {
        return 0u;
    }

    return (1u << bits) - 1u;
}

static int is_known_nonneg(IrType t, const LatVal *v)
{
    uint32_t bits = ir_type_bits(t);

    if (bits == 0 || v->kind == LAT_UNDEF) {
        return 0;
    }

    if (v->kind == LAT_CONST) {
        return ((v->cval >> (bits - 1u)) & 1ULL) == 0ULL;
    }

    if (ir_type_is_signed(t) && v->smin >= 0) {
        return 1;
    }

    if (bits <= 32u && (v->zero_mask & (1u << (bits - 1u))) != 0u) {
        return 1;
    }

    if (bits < 64u && v->umax < (1ULL << (bits - 1u))) {
        return 1;
    }

    return 0;
}

static int64_t sign_extend_n(uint64_t v, uint32_t bits)
{
    if (bits == 0 || bits >= 64u) {
        return (int64_t)v;
    }

    {
        uint64_t mask = (1ULL << bits) - 1ULL;
        uint64_t sign = 1ULL << (bits - 1u);

        v &= mask;

        if (v & sign) {
            v |= ~mask;
        }

        return (int64_t)v;
    }
}

static LatVal lat_undef(void)
{
    LatVal r;

    memset(&r, 0, sizeof r);
    r.kind = LAT_UNDEF;
    return r;
}

static LatVal lat_const(IrType t, uint64_t raw)
{
    LatVal r;
    uint64_t mask = type_u_mask(t);
    uint64_t u = raw & mask;
    uint32_t bits = ir_type_bits(t);
    uint32_t m32 = type_mask32(t);
    uint32_t lo = (uint32_t)(u & m32);

    memset(&r, 0, sizeof r);
    r.kind = LAT_CONST;
    r.cval = u;
    r.one_mask = lo;
    r.zero_mask = (~lo) & 0xFFFFFFFFu;
    r.umin = u;
    r.umax = u;

    if (ir_type_is_signed(t)) {
        int64_t sv = sign_extend_n(u, bits);

        r.smin = sv;
        r.smax = sv;
    } else {
        r.smin = (bits < 64u) ? (int64_t)u : INT64_MIN;
        r.smax = (bits < 64u) ? (int64_t)u : INT64_MAX;
    }

    return r;
}

static LatVal lat_full_type(IrType t)
{
    LatVal r;
    uint32_t bits = ir_type_bits(t);
    uint32_t m32 = type_mask32(t);

    memset(&r, 0, sizeof r);
    r.kind = LAT_KNOWN;
    r.one_mask = 0u;
    r.zero_mask = (~m32) & 0xFFFFFFFFu;
    r.umin = 0ULL;
    r.umax = type_u_mask(t);

    if (bits == 1u) {
        r.smin = 0;
        r.smax = 1;
    } else if (ir_type_is_signed(t)) {
        if (bits >= 64u) {
            r.smin = INT64_MIN;
            r.smax = INT64_MAX;
        } else {
            r.smin = -(1LL << (bits - 1u));
            r.smax = (1LL << (bits - 1u)) - 1LL;
        }
    } else {
        r.smin = 0;
        r.smax = (bits < 64u) ? (int64_t)r.umax : INT64_MAX;
    }

    return r;
}

static LatVal lat_signed_range(IrType type, int64_t low, int64_t high)
{
    LatVal result = lat_full_type(type);

    if (low < result.smin || high > result.smax) {
        return result;
    }

    if (low == high) {
        return lat_const(type, (uint64_t)low);
    }

    result.smin = low;
    result.smax = high;

    if (low >= 0 || high < 0) {
        result.umin = (uint64_t)low & type_u_mask(type);
        result.umax = (uint64_t)high & type_u_mask(type);
    }

    return result;
}

static int lat_equal(const LatVal *a, const LatVal *b)
{
    if (a->kind != b->kind) {
        return 0;
    }

    if (a->kind == LAT_UNDEF) {
        return 1;
    }

    if (a->kind == LAT_CONST) {
        return a->cval == b->cval;
    }

    return a->zero_mask == b->zero_mask && a->one_mask == b->one_mask &&
           a->smin == b->smin && a->smax == b->smax &&
           a->umin == b->umin && a->umax == b->umax;
}

static LatVal lat_join(IrType t, LatVal a, LatVal b)
{
    LatVal r;
    uint32_t m32 = type_mask32(t);

    if (a.kind == LAT_UNDEF) {
        return b;
    }

    if (b.kind == LAT_UNDEF) {
        return a;
    }

    if (a.kind == LAT_CONST && b.kind == LAT_CONST && a.cval == b.cval) {
        return a;
    }

    memset(&r, 0, sizeof r);
    r.kind = LAT_KNOWN;
    r.zero_mask = (a.zero_mask & b.zero_mask) | (~m32);
    r.one_mask = (a.one_mask & b.one_mask) & m32;
    r.smin = a.smin < b.smin ? a.smin : b.smin;
    r.smax = a.smax > b.smax ? a.smax : b.smax;
    r.umin = a.umin < b.umin ? a.umin : b.umin;
    r.umax = a.umax > b.umax ? a.umax : b.umax;

    if (ir_type_bits(t) <= 32u && r.umin == r.umax) {
        return lat_const(t, r.umin);
    }

    return r;
}

int ir_compare_constants(IrCmpPred pred, IrType op_t, uint64_t a, uint64_t b)
{
    uint32_t bits = ir_type_bits(op_t);
    uint64_t mask = type_u_mask(op_t);
    uint64_t ua = a & mask;
    uint64_t ub = b & mask;
    int64_t sa = sign_extend_n(ua, bits);
    int64_t sb = sign_extend_n(ub, bits);
    int res = 0;

    switch (pred) {
    case IR_CMP_EQ:
        res = (ua == ub);
        break;
    case IR_CMP_NE:
        res = (ua != ub);
        break;
    case IR_CMP_ULT:
        res = (ua < ub);
        break;
    case IR_CMP_ULE:
        res = (ua <= ub);
        break;
    case IR_CMP_UGT:
        res = (ua > ub);
        break;
    case IR_CMP_UGE:
        res = (ua >= ub);
        break;
    case IR_CMP_SLT:
        res = (sa < sb);
        break;
    case IR_CMP_SLE:
        res = (sa <= sb);
        break;
    case IR_CMP_SGT:
        res = (sa > sb);
        break;
    case IR_CMP_SGE:
        res = (sa >= sb);
        break;
    }

    return res;
}

static int resolve_sym_const_addr(const IrFunc *f, IrValId ptr, const LatVal *vals,
                                  uint32_t value_count, const Symbol **out_sym, int64_t *out_off)
{
    int64_t off = 0;
    IrValId cur = ptr;
    int steps = 0;

    while (cur != IR_VAL_NONE && cur < f->value_count && steps < 8) {
        const IrValue *v = &f->values[cur];
        const IrInst *d;

        ++steps;

        if (v->is_param || !v->def_inst) {
            return 0;
        }

        d = v->def_inst;

        if (d->op == IR_SYM_ADDR && !d->u.sym.is_func_adapter && d->u.sym.sym) {
            *out_sym = d->u.sym.sym;
            *out_off = off + (int64_t)d->u.sym.offset;
            return 1;
        }

        if (d->op == IR_NEAR_TO_FAR || d->op == IR_FAR_TO_NEAR) {
            cur = d->ops[0];
            continue;
        }

        if (d->op == IR_PTR_ADD) {
            off += (int64_t)d->u.ptr_add.imm_offset;

            if (d->op_count == 2u) {
                IrValId idx = d->ops[1];
                IrType index_type;
                uint64_t bits;
                int64_t iv;

                if (idx >= f->value_count) {
                    return 0;
                }

                // A rewrite can add an address index after the value table was built
                if (idx < value_count && vals[idx].kind == LAT_CONST) {
                    bits = vals[idx].cval;
                } else if (!ir_const_integer(f, idx, &bits)) {
                    return 0;
                }

                index_type = f->values[idx].type;
                if (ir_type_is_signed(index_type)) {
                    iv = sign_extend_n(bits, ir_type_bits(index_type));
                } else {
                    iv = (int64_t)(bits & type_u_mask(index_type));
                }

                off += iv * (int64_t)d->u.ptr_add.scale;
            }

            cur = d->ops[0];
            continue;
        }

        return 0;
    }

    return 0;
}

// An entry load still sees the startup value until a write could reach its object
static int main_entry_keeps_initializer(const IrFunc *f, const IrInst *load,
                                       const Symbol *symbol, const LatVal *vals, uint32_t value_count)
{
    const IrBlock *entry = f->blocks[0];

    if (load->block_id != entry->id || entry->pred_count || !f->ast_func ||
        !f->ast_func->symbol || strcmp(f->ast_func->symbol->name, "main") != 0) {
        return 0;
    }

    for (const IrInst *scan = entry->first; scan && scan != load; scan = scan->next) {
        const Symbol *written = NULL;
        int64_t offset = 0;

        if (scan->op == IR_CALL || scan->op == IR_INLINE_ASM || scan->op == IR_MEMCPY ||
            scan->op == IR_MEMSET || scan->op == IR_BITFIELD_SET ||
            scan->op == IR_ADJACENT_BYTE_PASS || scan->op == IR_VA_START) {
            return 0;
        }

        if (scan->op != IR_STORE) {
            continue;
        }

        if (scan->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
            return 0;
        }

        if (!resolve_sym_const_addr(f, scan->ops[0], vals, value_count, &written, &offset)) {
            const IrValue *address = &f->values[scan->ops[0]];

            if (!address->is_param && address->def_inst && address->def_inst->op == IR_SLOT_ADDR) {
                continue;
            }

            return 0;
        }

        if ((written->storage ? written->storage : written) == symbol) {
            return 0;
        }
    }

    return 1;
}

static int eval_rom_load(const IrFunc *f, const Parser *p, const IrInst *inst,
                         const LatVal *vals, uint64_t *out_val)
{
    const Symbol *sym = NULL;
    int64_t off = 0;
    uint32_t bytes;
    uint32_t width;
    uint64_t v = 0;
    uint32_t i;

    if (!p || inst->op != IR_LOAD || (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    bytes = inst->u.mem.access_bytes ? inst->u.mem.access_bytes : ir_type_bytes(inst->type);

    if ((bytes != 1u && bytes != 2u && bytes != 4u && bytes != 8u) ||
        (!ir_type_is_int(inst->type) && inst->type != IR_F32)) {
        return 0;
    }

    if (!resolve_sym_const_addr(f, inst->ops[0], vals, f->value_count, &sym, &off)) {
        // Also fold constant reads from immutable string literals (e.g. "\377"[0])
        IrValId cur = inst->ops[0];
        int64_t soff = 0;
        int steps = 0;

        while (cur != IR_VAL_NONE && cur < f->value_count && steps < 8) {
            const IrValue *sv = &f->values[cur];
            const IrInst *d;

            ++steps;

            if (sv->is_param || !sv->def_inst) {
                break;
            }

            d = sv->def_inst;

            if (d->op == IR_SYM_ADDR && !d->u.sym.is_func_adapter && d->u.sym.str) {
                const String *str = d->u.sym.str;

                soff += (int64_t)d->u.sym.offset;

                if (soff >= 0 && str->bytes && (uint64_t)soff + bytes <= (uint64_t)str->size) {
                    for (i = 0; i < bytes; ++i) {
                        v |= ((uint64_t)str->bytes[(uint32_t)soff + i]) << (i * 8u);
                    }

                    *out_val = v;
                    return 1;
                }

                break;
            }

            if (d->op == IR_NEAR_TO_FAR || d->op == IR_FAR_TO_NEAR) {
                cur = d->ops[0];
                continue;
            }

            if (d->op == IR_PTR_ADD) {
                soff += (int64_t)d->u.ptr_add.imm_offset;

                if (d->op_count == 2u) {
                    IrValId idx = d->ops[1];
                    int64_t iv;

                    if (idx >= f->value_count || vals[idx].kind != LAT_CONST) {
                        break;
                    }

                    if (ir_type_is_signed(f->values[idx].type)) {
                        iv = sign_extend_n(vals[idx].cval, ir_type_bits(f->values[idx].type));
                    } else {
                        iv = (int64_t)(vals[idx].cval & type_u_mask(f->values[idx].type));
                    }

                    soff += iv * (int64_t)d->u.ptr_add.scale;
                }

                cur = d->ops[0];
                continue;
            }

            break;
        }

        return 0;
    }

    if (sym->storage) {
        sym = sym->storage;
    }

    if (!sym->defined || sym->relocations || sym->runtime_ram || ast_volatile_type(sym->type)) {
        return 0;
    }

    if (!ast_object_constant(sym->type)) {
        // A global that main has not written still holds its startup value
        const IrBlock *entry;
        const IrInst *scan;

        if (!f->ast_func || !f->ast_func->symbol ||
            strcmp(f->ast_func->symbol->name, "main") != 0) {
            return 0;
        }

        entry = f->blocks[0];

        if (entry->pred_count != 0u) {
            return 0;
        }

        if (inst->block_id == 0u) {
            if (!main_entry_keeps_initializer(f, inst, sym, vals, f->value_count)) {
                return 0;
            }
        } else {
            // Outside the entry block, prove it is never written anywhere in main
            if (sym->address_taken) {
                return 0;
            }

            for (uint32_t bi = 0; bi < f->block_count; ++bi) {
                for (scan = f->blocks[bi]->first; scan; scan = scan->next) {
                    if (scan->op == IR_CALL) {
                        const char *cname = scan->u.call.callee ? scan->u.call.callee->asm_name
                                                                : scan->u.call.callee_name;

                        if (!cname ||
                            (strcmp(cname, "abort") != 0 && strcmp(cname, "exit") != 0 &&
                             strcmp(cname, "__builtin_abort") != 0 && strcmp(cname, "_Exit") != 0)) {
                            return 0;
                        }
                    } else if (scan->op == IR_STORE || scan->op == IR_MEMCPY || scan->op == IR_MEMSET) {
                        const Symbol *dst_sym = NULL;
                        int64_t dst_off = 0;

                        if (!resolve_sym_const_addr(f, scan->ops[0], vals, f->value_count, &dst_sym, &dst_off)) {
                            const IrInst *dst_def = f->values[scan->ops[0]].is_param
                                                        ? NULL
                                                        : f->values[scan->ops[0]].def_inst;

                            if (dst_def && dst_def->op == IR_SLOT_ADDR) {
                                continue;
                            }

                            return 0;
                        }

                        if (dst_sym->storage) {
                            dst_sym = dst_sym->storage;
                        }

                        if (dst_sym == sym) {
                            return 0;
                        }
                    }
                }
            }
        }
    } else if (!sym->initializer) {
        return 0;
    }

    width = ast_type_width(p, sym->type);

    if (off < 0 || (uint64_t)off + bytes > (uint64_t)width) {
        return 0;
    }

    if (sym->initializer) {
        for (i = 0; i < bytes; ++i) {
            v |= ((uint64_t)sym->initializer[(uint32_t)off + i]) << (i * 8u);
        }
    }

    *out_val = v;
    return 1;
}

// Join the immutable values a bounded index can select
static LatVal eval_indexed_rom_load(const IrFunc *f, const Parser *p, const IrInst *load,
                                    const LatVal *vals)
{
    const IrInst *address = f->values[load->ops[0]].def_inst;
    const Symbol *symbol = NULL;
    const LatVal *index;
    LatVal result = lat_undef();
    int64_t base = 0;
    int64_t first, last;
    uint32_t stride, width, bytes;

    if (!p || !address || address->op != IR_PTR_ADD || address->op_count != 2u ||
        address->addr_space != AS_ROM || !ir_type_is_int(load->type) ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return lat_full_type(load->type);
    }

    index = &vals[address->ops[1]];
    stride = address->u.ptr_add.scale;
    bytes = load->u.mem.access_bytes ? load->u.mem.access_bytes : ir_type_bytes(load->type);

    if (index->kind != LAT_KNOWN || index->umax > UINT16_MAX ||
        index->umax < index->umin || index->umax - index->umin >= 256u ||
        (ir_type_is_signed(f->values[address->ops[1]].type) && index->smin < 0) ||
        !stride || (bytes != 1u && bytes != 2u && bytes != 4u) ||
        !resolve_sym_const_addr(f, address->ops[0], vals, f->value_count, &symbol, &base)) {
        return lat_full_type(load->type);
    }

    if (symbol->storage) {
        symbol = symbol->storage;
    }

    if (!symbol->defined || !symbol->initializer || symbol->relocations || symbol->runtime_ram ||
        !ast_object_constant(symbol->type)) {
        return lat_full_type(load->type);
    }

    width = ast_type_width(p, symbol->type);
    base += address->u.ptr_add.imm_offset;
    first = base + (int64_t)index->umin * stride;
    last = base + (int64_t)index->umax * stride;

    if (first < 0 || last + bytes > width || last + bytes > 0x1000000) {
        return lat_full_type(load->type);
    }

    for (int64_t off = first; off <= last; off += stride) {
        uint64_t value = 0;

        for (uint32_t i = 0; i < bytes; ++i) {
            value |= (uint64_t)symbol->initializer[off + i] << (8u * i);
        }

        result = lat_join(load->type, result, lat_const(load->type, value));
    }

    return result;
}

// A private pointer stays constant if its readers can only write into a different object
static int main_keeps_private_pointer(const IrFunc *f, const Parser *p, const LatVal *vals,
                                      uint32_t value_count, const Symbol *object, const Relocation *rel)
{
    const Symbol *target = rel->symbol;

    if (!object->internal || object->address_taken || target == object || rel->addend < 0 ||
        !f->ast_func || !f->ast_func->symbol || strcmp(f->ast_func->symbol->name, "main") != 0 ||
        f->blocks[0]->pred_count) {
        return 0;
    }

    for (uint32_t i = 0; i < f->block_count; ++i) {
        for (const IrInst *inst = f->blocks[i]->first; inst; inst = inst->next) {
            const Symbol *written = NULL;
            const IrInst *pointer;
            int64_t offset = 0;

            if (inst->op == IR_CALL) {
                if (!inst->u.call.callee || strcmp(inst->u.call.callee->asm_name, "__builtin_abort") != 0 ||
                    inst->u.call.callee->defined) {
                    return 0;
                }
                continue;
            }

            if (inst->op == IR_INLINE_ASM || inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
                inst->op == IR_BITFIELD_SET || inst->op == IR_ADJACENT_BYTE_PASS ||
                inst->op == IR_VA_START) {
                return 0;
            }

            if (inst->op != IR_STORE) {
                continue;
            }

            if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                return 0;
            }

            if (resolve_sym_const_addr(f, inst->ops[0], vals, value_count, &written, &offset)) {
                if ((written->storage ? written->storage : written) == object) {
                    return 0;
                }
                continue;
            }

            pointer = f->values[inst->ops[0]].def_inst;

            if (!pointer || pointer->op != IR_LOAD || pointer->type != IR_PTR16 ||
                pointer->u.mem.access_bytes != 2u || (pointer->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                !resolve_sym_const_addr(f, pointer->ops[0], vals, value_count, &written, &offset) ||
                (written->storage ? written->storage : written) != object ||
                offset != rel->offset || !inst->u.mem.access_bytes ||
                (uint64_t)rel->addend + inst->u.mem.access_bytes > ast_type_width(p, target->type)) {
                return 0;
            }
        }
    }

    return 1;
}

static int fold_initialized_near_pointer(IrFunc *f, IrInst *load, const Parser *p,
                                         const LatVal *vals, uint32_t value_count)
{
    const IrInst *address;
    const Symbol *object;
    int32_t offset;

    if (!p || load->op != IR_LOAD || load->type != IR_PTR16 || load->u.mem.access_bytes != 2u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    address = f->values[load->ops[0]].def_inst;

    if (!address || address->op != IR_SYM_ADDR || address->addr_space != AS_NEAR ||
        address->u.sym.is_func_adapter || !address->u.sym.sym) {
        return 0;
    }

    object = address->u.sym.sym;
    object = object->storage ? object->storage : object;
    offset = address->u.sym.offset;

    if (!object->defined || object->runtime_ram || ast_volatile_type(object->type) ||
        !object->relocations || offset < 0 || (uint64_t)offset + 2u > ast_type_width(p, object->type)) {
        return 0;
    }

    for (const Relocation *rel = object->relocations; rel; rel = rel->next) {
        Symbol *target = rel->symbol;

        if (rel->offset != (uint32_t)offset || rel->size != 2u || rel->far_value ||
            rel->integer_value || !target || target->function || target->storage || target->runtime_ram || target->type.banked ||
            target->wram || target->loram || target->dpage) {
            continue;
        }

        if (!main_entry_keeps_initializer(f, load, object, vals, value_count) &&
            !main_keeps_private_pointer(f, p, vals, value_count, object, rel)) {
            return 0;
        }

        load->op = IR_SYM_ADDR;
        load->op_count = 0;
        load->addr_space = AS_NEAR;
        memset(&load->u, 0, sizeof load->u);
        load->u.sym.sym = target;
        load->u.sym.name = target->asm_name;
        load->u.sym.offset = rel->addend;
        load->u.sym.fixed_bank = -1;
        f->values[load->result].addr_space = AS_NEAR;
        return 1;
    }

    return 0;
}

// A pointer stored in ROM can carry its linker symbol directly into the next access
static int fold_rom_pointer(IrFunc *f, IrInst *load, const Parser *p)
{
    const IrInst *address;
    const Symbol *table;
    int32_t offset;

    if (!p || load->op != IR_LOAD || load->type != IR_PTR24 || load->u.mem.access_bytes != 4u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
        return 0;
    }

    address = f->values[load->ops[0]].def_inst;

    if (!address || address->op != IR_SYM_ADDR || address->addr_space != AS_ROM ||
        address->u.sym.is_func_adapter || !address->u.sym.sym) {
        return 0;
    }

    table = address->u.sym.sym;
    offset = address->u.sym.offset;
    table = table->storage ? table->storage : table;

    if (!table->defined || table->runtime_ram || !ast_object_constant(table->type) ||
        offset < 0 || (uint64_t)offset + 4u > ast_type_width(p, table->type)) {
        return 0;
    }

    for (const Relocation *rel = table->relocations; rel; rel = rel->next) {
        Symbol *target = rel->symbol;

        if (rel->offset != (uint32_t)offset || rel->size != 4u || !rel->far_value || rel->integer_value ||
            !target) {
            continue;
        }

        if (target->function) {
            if (rel->addend != 0) {
                continue;
            }

            load->op = IR_SYM_ADDR;
            load->op_count = 0;
            load->addr_space = AS_ROM;
            memset(&load->u, 0, sizeof load->u);
            load->u.sym.sym = target;
            load->u.sym.name = target->asm_name;
            load->u.sym.is_func_adapter = 1;
            load->u.sym.fixed_bank = -1;
            f->values[load->result].addr_space = AS_ROM;
            return 1;
        }

        if (target->storage || target->runtime_ram || !target->type.banked ||
            target->wram || target->loram || target->dpage) {
            continue;
        }

        load->op = IR_SYM_ADDR;
        load->op_count = 0;
        load->addr_space = AS_ROM;
        memset(&load->u, 0, sizeof load->u);
        load->u.sym.sym = target;
        load->u.sym.name = target->asm_name;
        load->u.sym.offset = rel->addend;
        load->u.sym.fixed_bank = -1;
        f->values[load->result].addr_space = AS_ROM;
        return 1;
    }

    return 0;
}

static LatVal guarded_range(const IrFunc *f, IrValId value, IrBlockId use_block, const LatVal *vals);

static LatVal unsigned_remainder_range(IrType type, LatVal dividend, LatVal divisor)
{
    LatVal result = lat_full_type(type);

    if (dividend.kind == LAT_UNDEF || divisor.kind == LAT_UNDEF) {
        return lat_undef();
    }

    if (dividend.kind == LAT_CONST && divisor.kind == LAT_CONST && divisor.cval != 0) {
        return lat_const(type, (dividend.cval % divisor.cval) & type_u_mask(type));
    }

    if (divisor.umax > 0 && ir_type_bits(type) <= 32u) {
        uint64_t bound = divisor.umax - 1u;

        if (dividend.umax < bound) {
            bound = dividend.umax;
        }

        result.umin = 0;
        result.umax = bound;
        result.smin = 0;
        result.smax = (int64_t)bound;

        if (bound <= UINT32_MAX) {
            uint32_t possible_bits = (uint32_t)bound;

            possible_bits |= possible_bits >> 1;
            possible_bits |= possible_bits >> 2;
            possible_bits |= possible_bits >> 4;
            possible_bits |= possible_bits >> 8;
            possible_bits |= possible_bits >> 16;
            result.zero_mask |= ~possible_bits;
        }
    }

    return result;
}

static LatVal eval_inst_raw(const IrFunc *f, const Parser *p, const IrInst *inst,
                            const LatVal *vals, int allow_ipa)
{
    IrType t = inst->type;
    uint32_t bits = ir_type_bits(t);
    uint64_t mask = type_u_mask(t);
    uint32_t m32 = type_mask32(t);

    if (t == IR_VOID) {
        return lat_undef();
    }

    if ((ir_type_is_float(t) && inst->op != IR_FADD && inst->op != IR_FSUB &&
         inst->op != IR_FMUL && inst->op != IR_FDIV && inst->op != IR_LOAD &&
         inst->op != IR_ITOF && inst->op != IR_FNEG && inst->op != IR_SELECT) ||
        (ir_type_is_ptr(t) && (inst->op == IR_LOAD || inst->op == IR_PARAM))) {
        if (inst->op == IR_CONST) {
            return lat_const(t, inst->u.imm.u64);
        }

        return lat_full_type(t);
    }

    switch (inst->op) {
    case IR_CONST:
        return lat_const(t, inst->u.imm.u64);
    case IR_UNDEF:
        return lat_full_type(t);
    case IR_PARAM: {
        uint32_t idx = inst->u.param.index;

        if (allow_ipa && f->ast_func && idx < 16u && f->ast_func->ipa_known_valid[idx]) {
            const KnownValue *kv = &f->ast_func->ipa_known[idx];

            if (kv->valid) {
                LatVal r = lat_full_type(t);

                if (kv->min == kv->max) {
                    return lat_const(t, (uint64_t)(uint32_t)kv->min);
                }

                if (kv->min > r.smin) {
                    r.smin = kv->min;
                }

                if (kv->max < r.smax) {
                    r.smax = kv->max;
                }

                if (r.smin >= 0) {
                    r.umin = (uint64_t)r.smin;
                    r.umax = (uint64_t)r.smax;
                }

                r.zero_mask |= kv->zero;
                r.one_mask |= (kv->one & m32);
                return r;
            }
        }

        return lat_full_type(t);
    }
    case IR_LOAD: {
        uint64_t rv = 0;

        if (eval_rom_load(f, p, inst, vals, &rv)) {
            return lat_const(t, rv);
        }

        return eval_indexed_rom_load(f, p, inst, vals);
    }
    case IR_SLOT_LOAD:
    case IR_CALL:
        return lat_full_type(t);
    case IR_NEG: {
        LatVal a = vals[inst->ops[0]];

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            return lat_const(t, (0ULL - a.cval) & mask);
        }

        if (ir_type_is_signed(t) && a.smin != INT64_MIN) {
            return lat_signed_range(t, -a.smax, -a.smin);
        }

        return lat_full_type(t);
    }
    case IR_NOT: {
        LatVal a = vals[inst->ops[0]];

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            return lat_const(t, (~a.cval) & mask);
        }

        {
            LatVal r = lat_full_type(t);

            r.one_mask = a.zero_mask & m32;
            r.zero_mask = (a.one_mask & m32) | (~m32);
            return r;
        }
    }
    case IR_POPCOUNT8: {
        LatVal a = vals[inst->ops[0]];

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            uint32_t byte = (uint8_t)a.cval;
            uint32_t count = 0;

            for (; byte; byte >>= 1) {
                count += byte & 1u;
            }

            return lat_const(t, count);
        }

        return lat_signed_range(t, 0, 8);
    }
    case IR_ADD: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval + b.cval) & mask);
        }

        {
            LatVal r = lat_full_type(t);

            if (bits <= 32u && a.umax <= mask && b.umax <= mask &&
                a.umax + b.umax <= mask) {
                r.umin = a.umin + b.umin;
                r.umax = a.umax + b.umax;

                if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }
            }

            if (bits <= 32u && ir_type_is_signed(t) &&
                f->values[inst->ops[0]].type == t && f->values[inst->ops[1]].type == t) {
                int64_t min = a.smin + b.smin;
                int64_t max = a.smax + b.smax;
                LatVal full = lat_full_type(t);

                if (min >= full.smin && max <= full.smax) {
                    r.smin = min;
                    r.smax = max;
                }
            }

            // If low bits of both operands are 0, low bits of sum are 0
            {
                uint32_t low_zeros = 0u;
                uint32_t bit = 1u;

                while (bit && (a.zero_mask & bit) && (b.zero_mask & bit)) {
                    low_zeros |= bit;
                    bit <<= 1;
                }

                r.zero_mask |= low_zeros;
            }

            return r;
        }
    }
    case IR_PTR_DIFF:
    case IR_SUB: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval - b.cval) & mask);
        }

        if (inst->ops[0] == inst->ops[1]) {
            return lat_const(t, 0ULL);
        }

        // A pointer in the same array can range from its first element to one past its end
        if (inst->op == IR_PTR_DIFF) {
            const IrInst *base = f->values[inst->ops[1]].def_inst;
            unsigned size = 0;

            if (base && base->op == IR_SYM_ADDR && base->u.sym.sym && p && !base->u.sym.offset) {
                size = ast_type_width(p, base->u.sym.sym->type);
            } else if (base && base->op == IR_SLOT_ADDR && !base->u.slot.offset) {
                size = f->slots[base->u.slot.slot_id].size;
            }

            if (size && size <= INT16_MAX) {
                LatVal range = lat_full_type(t);

                range.umin = 0;
                range.umax = size;
                range.smin = 0;
                range.smax = size;
                return range;
            }
        }

        LatVal r = lat_full_type(t);

        if (inst->op == IR_SUB && bits <= 32u && a.umax <= mask && b.umax <= a.umin) {
            r.umin = a.umin - b.umax;
            r.umax = a.umax - b.umin;

            if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
                r.smin = (int64_t)r.umin;
                r.smax = (int64_t)r.umax;
            }
        }

        if (inst->op == IR_SUB && bits <= 32u && ir_type_is_signed(t) &&
            f->values[inst->ops[0]].type == t && f->values[inst->ops[1]].type == t) {
            int64_t min = a.smin - b.smax;
            int64_t max = a.smax - b.smin;

            if (min >= r.smin && max <= r.smax) {
                r.smin = min;
                r.smax = max;
            }
        }

        return r;
    }
    case IR_USUB_SAT: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];
        LatVal r = lat_full_type(t);

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, a.cval > b.cval ? a.cval - b.cval : 0);
        }

        r.umin = a.umin > b.umax ? a.umin - b.umax : 0;
        r.umax = a.umax > b.umin ? a.umax - b.umin : 0;

        if (r.umin == r.umax) {
            return lat_const(t, r.umin);
        }

        if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
            r.smin = (int64_t)r.umin;
            r.smax = (int64_t)r.umax;
        }

        return r;
    }
    case IR_MUL: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval * b.cval) & mask);
        }

        if ((a.kind == LAT_CONST && a.cval == 0ULL) ||
            (b.kind == LAT_CONST && b.cval == 0ULL)) {
            return lat_const(t, 0ULL);
        }

        if (bits <= 32u && ir_type_is_signed(t)) {
            int64_t products[] = {a.smin * b.smin, a.smin * b.smax,
                                  a.smax * b.smin, a.smax * b.smax};
            int64_t low = products[0], high = products[0];

            for (uint32_t i = 1; i < 4u; ++i) {
                if (products[i] < low)
                    low = products[i];

                if (products[i] > high)
                    high = products[i];
            }

            LatVal signed_range = lat_signed_range(t, low, high);
            LatVal full_range = lat_full_type(t);

            if (signed_range.smin > full_range.smin || signed_range.smax < full_range.smax) {
                return signed_range;
            }
        }

        {
            LatVal r = lat_full_type(t);

            if (bits <= 32u && a.umax <= 0xFFFFu && b.umax <= 0xFFFFu) {
                uint64_t prod = a.umax * b.umax;

                if (prod <= mask) {
                    r.umin = a.umin * b.umin;
                    r.umax = prod;

                    if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
                        r.smin = (int64_t)r.umin;
                        r.smax = (int64_t)r.umax;
                    }
                }
            }

            return r;
        }
    }
    case IR_UDIV: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST && b.cval != 0ULL) {
            return lat_const(t, (a.cval / b.cval) & mask);
        }

        {
            LatVal r = lat_full_type(t);

            if (b.umin > 0ULL && bits <= 32u) {
                r.umin = a.umin / b.umax;
                r.umax = a.umax / b.umin;
                r.smin = (int64_t)r.umin;
                r.smax = (int64_t)r.umax;
            }

            return r;
        }
    }
    case IR_SDIV: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            int64_t sa = sign_extend_n(a.cval, bits);
            int64_t sb = sign_extend_n(b.cval, bits);

            if (sb != 0 && !(sa == INT64_MIN && sb == -1)) {
                return lat_const(t, (uint64_t)(sa / sb) & mask);
            }
        }

        if (b.kind == LAT_CONST && ir_type_is_signed(t)) {
            int64_t divisor = sign_extend_n(b.cval, bits);

            if (divisor > 0) {
                return lat_signed_range(t, a.smin / divisor, a.smax / divisor);
            }

            if (divisor < 0 && !(divisor == -1 && a.smin == INT64_MIN)) {
                return lat_signed_range(t, a.smax / divisor, a.smin / divisor);
            }
        }

        return lat_full_type(t);
    }
    case IR_UMOD:
        return unsigned_remainder_range(t, vals[inst->ops[0]], vals[inst->ops[1]]);
    case IR_SMOD: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            int64_t sa = sign_extend_n(a.cval, bits);
            int64_t sb = sign_extend_n(b.cval, bits);

            if (sb != 0 && !(sa == INT64_MIN && sb == -1)) {
                return lat_const(t, (uint64_t)(sa % sb) & mask);
            }
        }

        return lat_full_type(t);
    }
    case IR_DIVMOD_REM: {
        IrValId div_id = inst->ops[0];
        const IrInst *div_inst;

        if (div_id < f->value_count && !f->values[div_id].is_param) {
            div_inst = f->values[div_id].def_inst;

            if (div_inst && (div_inst->op == IR_UDIV || div_inst->op == IR_SDIV) &&
                div_inst->op_count == 2u) {
                LatVal a = vals[div_inst->ops[0]];
                LatVal b = vals[div_inst->ops[1]];

                if (div_inst->op == IR_UDIV) {
                    // The paired remainder executes under the same guard as the division
                    b = guarded_range(f, div_inst->ops[1], inst->block_id, vals);
                    return unsigned_remainder_range(t, a, b);
                }

                if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
                    return lat_undef();
                }

                if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
                    int64_t sa = sign_extend_n(a.cval, bits);
                    int64_t sb = sign_extend_n(b.cval, bits);

                    if (sb != 0 && !(sa == INT64_MIN && sb == -1)) {
                        return lat_const(t, (uint64_t)(sa % sb) & mask);
                    }
                }
            }
        }

        return lat_full_type(t);
    }
    case IR_AND: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval & b.cval) & mask);
        }

        if ((a.kind == LAT_CONST && a.cval == 0ULL) ||
            (b.kind == LAT_CONST && b.cval == 0ULL)) {
            return lat_const(t, 0ULL);
        }

        {
            LatVal r = lat_full_type(t);

            r.zero_mask = (a.zero_mask | b.zero_mask | (~m32));
            r.one_mask = (a.one_mask & b.one_mask) & m32;

            if (bits <= 32u) {
                uint32_t max_possible = (~r.zero_mask) & m32;

                r.umin = r.one_mask;
                r.umax = max_possible;

                if (a.umax < r.umax) {
                    r.umax = a.umax;
                }

                if (b.umax < r.umax) {
                    r.umax = b.umax;
                }

                if (!ir_type_is_signed(t) || !(max_possible & (1u << (bits - 1u)))) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }

                if (r.umin == r.umax) {
                    return lat_const(t, r.umin);
                }
            }

            return r;
        }
    }
    case IR_OR: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval | b.cval) & mask);
        }

        {
            LatVal r = lat_full_type(t);

            r.zero_mask = (a.zero_mask & b.zero_mask) | (~m32);
            r.one_mask = (a.one_mask | b.one_mask) & m32;

            if (bits <= 32u) {
                uint32_t max_possible = (~r.zero_mask) & m32;

                r.umin = r.one_mask;
                r.umax = max_possible;

                if (!ir_type_is_signed(t) || !(max_possible & (1u << (bits - 1u)))) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }

                if (r.umin == r.umax) {
                    return lat_const(t, r.umin);
                }
            }

            return r;
        }
    }
    case IR_XOR: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(t, (a.cval ^ b.cval) & mask);
        }

        if (inst->ops[0] == inst->ops[1]) {
            return lat_const(t, 0ULL);
        }

        {
            LatVal r = lat_full_type(t);

            r.zero_mask = ((a.zero_mask & b.zero_mask) | (a.one_mask & b.one_mask)) | (~m32);
            r.one_mask = ((a.zero_mask & b.one_mask) | (a.one_mask & b.zero_mask)) & m32;

            if (bits <= 32u) {
                uint32_t max_possible = (~r.zero_mask) & m32;

                r.umin = r.one_mask;
                r.umax = max_possible;

                // Preserve tight unsigned bounds across sign-bit biasing (x ^ 0x8000)
                if (b.kind == LAT_CONST && b.cval == (1ULL << (bits - 1u))) {
                    uint64_t sbit = b.cval;

                    if (a.umax < sbit) {
                        if (a.umin + sbit > r.umin) {
                            r.umin = a.umin + sbit;
                        }

                        if (a.umax + sbit < r.umax) {
                            r.umax = a.umax + sbit;
                        }
                    } else if (a.umin >= sbit) {
                        if (a.umin - sbit > r.umin) {
                            r.umin = a.umin - sbit;
                        }

                        if (a.umax - sbit < r.umax) {
                            r.umax = a.umax - sbit;
                        }
                    }
                }

                if (!ir_type_is_signed(t) || !(r.umax & (1ULL << (bits - 1u)))) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }
            }

            return r;
        }
    }
    case IR_SHL: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST && b.cval < bits) {
            return lat_const(t, (a.cval << b.cval) & mask);
        }

        if (b.kind == LAT_CONST && b.cval < bits && bits <= 32u) {
            uint32_t sh = (uint32_t)b.cval;
            LatVal r = lat_full_type(t);
            uint32_t low_zero = sh ? ((1u << sh) - 1u) : 0u;

            r.zero_mask = ((a.zero_mask << sh) | low_zero) | (~m32);
            r.one_mask = (a.one_mask << sh) & m32;

            if (a.umax <= (mask >> sh)) {
                r.umin = a.umin << sh;
                r.umax = a.umax << sh;

                if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }
            }

            return r;
        }

        return lat_full_type(t);
    }
    case IR_LSHR:
    case IR_ASHR: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];
        int arithmetic = inst->op == IR_ASHR;

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST && b.kind == LAT_CONST && b.cval < bits) {
            if (arithmetic) {
                return lat_const(t, (uint64_t)(sign_extend_n(a.cval, bits) >> b.cval) & mask);
            }

            return lat_const(t, (a.cval >> b.cval) & mask);
        }

        if (b.kind == LAT_CONST && b.cval < bits && bits <= 32u &&
            (!arithmetic || (f->values[inst->ops[0]].type == t && is_known_nonneg(t, &a)))) {
            uint32_t sh = (uint32_t)b.cval;
            LatVal r = lat_full_type(t);
            uint32_t hi_zero = sh ? ~((1u << (bits - sh)) - 1u) : 0u;

            r.zero_mask = ((a.zero_mask >> sh) | hi_zero) | (~m32);
            r.one_mask = (a.one_mask >> sh) & m32;
            r.umin = a.umin >> sh;
            r.umax = a.umax >> sh;

            if (r.umax <= (uint64_t)r.smax) {
                r.smin = (int64_t)r.umin;
                r.smax = (int64_t)r.umax;
            }

            return r;
        }

        return lat_full_type(t);
    }
    case IR_SLOT_ADDR:
    case IR_SYM_ADDR: {
        LatVal r = lat_full_type(t);
        uint32_t end = 65536u;
        uint32_t size = 0;
        int32_t off = 0;

        if (t == IR_PTR16 && inst->op == IR_SLOT_ADDR) {
            size = f->slots[inst->u.slot.slot_id].size;
            off = inst->u.slot.offset;
            end = 0x2000u;
        } else if (t == IR_PTR16 && p && inst->u.sym.sym) {
            size = ast_type_width(p, inst->u.sym.sym->type);
            off = inst->u.sym.offset;

            if (inst->addr_space == AS_DP) {
                end = 0x100u;
            } else if (inst->addr_space == AS_LORAM) {
                end = 0x2000u;
            }
        }

        // A near object fits in one bank and its first byte has a nonzero address
        if (size && size < end && off >= 0 && (uint32_t)off < size) {
            r.umin = 1u + (uint32_t)off;
            r.umax = end - size + (uint32_t)off;
            r.smin = (int64_t)r.umin;
            r.smax = (int64_t)r.umax;
        }

        return r;
    }
    case IR_PTR_ADD: {
        LatVal base = vals[inst->ops[0]];
        LatVal index = inst->op_count == 2u ? vals[inst->ops[1]] : lat_const(IR_U16, 0);
        LatVal r = lat_full_type(t);
        int64_t offset = inst->u.ptr_add.imm_offset;
        uint32_t scale = inst->u.ptr_add.scale;
        int64_t low;
        int64_t high;

        if (base.kind == LAT_UNDEF || index.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (t == IR_PTR16 && base.kind == LAT_CONST && inst->op_count == 1u) {
            return lat_const(t, (base.cval + (uint64_t)offset) & UINT16_MAX);
        }

        if (t != IR_PTR16 || index.umax > UINT16_MAX) {
            return r;
        }

        low = (int64_t)base.umin + (int64_t)index.umin * scale + offset;
        high = (int64_t)base.umax + (int64_t)index.umax * scale + offset;

        // A near address wraps at 64 KiB. Keep bounds only inside one 16-bit window
        if (low >= 0 && high <= UINT16_MAX) {
            r.umin = (uint32_t)low;
            r.umax = (uint32_t)high;
            r.smin = low;
            r.smax = high;
        }

        return r;
    }
    case IR_NEAR_TO_FAR: {
        LatVal a = vals[inst->ops[0]];
        LatVal r = lat_full_type(t);
        const uint32_t bank = 0x7e0000u;

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            return lat_const(t, a.cval ? bank + a.cval : 0);
        }

        // Null stays zero. Every other near address gets the WRAM bank
        r.zero_mask = (a.zero_mask & UINT16_MAX) | ~(bank | UINT16_MAX);
        r.one_mask = a.one_mask & UINT16_MAX;
        r.umax = bank + a.umax;
        r.smax = (int64_t)r.umax;

        if (a.umin || r.one_mask) {
            r.umin = bank + a.umin;
            r.smin = (int64_t)r.umin;
            r.one_mask |= bank;
        }

        return r;
    }
    case IR_ZEXT: {
        LatVal a = vals[inst->ops[0]];
        IrType st = f->values[inst->ops[0]].type;
        uint32_t sm32 = type_mask32(st);

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            return lat_const(t, a.cval & type_u_mask(st));
        }

        {
            LatVal r = lat_full_type(t);

            r.zero_mask = (a.zero_mask | (~sm32)) | (~m32);
            r.one_mask = (a.one_mask & sm32) & m32;

            if (ir_type_bits(st) <= 32u && bits <= 32u) {
                r.umin = a.umin & type_u_mask(st);
                r.umax = a.umax & type_u_mask(st);

                if (r.umax <= (uint64_t)r.smax) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }
            }

            return r;
        }
    }
    case IR_SEXT: {
        LatVal a = vals[inst->ops[0]];
        IrType st = f->values[inst->ops[0]].type;
        uint32_t sbits = ir_type_bits(st);

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            int64_t sv = sign_extend_n(a.cval, sbits);

            return lat_const(t, (uint64_t)sv & mask);
        }

        {
            LatVal r = lat_full_type(t);

            if (sbits <= 32u && bits <= 32u) {
                uint32_t ssign = 1u << (sbits - 1u);

                if (a.zero_mask & ssign) {
                    // Source sign bit is known 0 -> identical to zero extension
                    uint32_t sm32 = type_mask32(st);

                    r.zero_mask = (a.zero_mask | (~sm32)) | (~m32);
                    r.one_mask = (a.one_mask & sm32) & m32;
                }

                if (ir_type_is_signed(st)) {
                    r.smin = a.smin;
                    r.smax = a.smax;
                } else if (a.zero_mask & ssign) {
                    r.smin = (int64_t)(a.umin & type_u_mask(st));
                    r.smax = (int64_t)(a.umax & type_u_mask(st));
                } else if (a.one_mask & ssign) {
                    r.smin = sign_extend_n(a.umin, sbits);
                    r.smax = sign_extend_n(a.umax, sbits);
                } else if (sbits < bits) {
                    r.smin = -(int64_t)(1ull << (sbits - 1u));
                    r.smax = (int64_t)((1ull << (sbits - 1u)) - 1ull);
                }
            }

            // Negative values wrap to the top of an unsigned destination's range
            if (!ir_type_is_signed(t) && r.smin < 0 && bits <= 32u) {
                if (r.smax < 0) {
                    r.smin = (int64_t)((uint64_t)r.smin & mask);
                    r.smax = (int64_t)((uint64_t)r.smax & mask);
                } else {
                    r.smin = 0;
                    r.smax = (int64_t)mask;
                }
            }

            return r;
        }
    }
    case IR_PTR_TO_INT:
    case IR_INT_TO_PTR:
    case IR_FAR_TO_NEAR:
    case IR_TRUNC: {
        LatVal a = vals[inst->ops[0]];

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (a.kind == LAT_CONST) {
            return lat_const(t, a.cval & mask);
        }

        {
            LatVal r = lat_full_type(t);

            r.zero_mask = a.zero_mask | (~m32);
            r.one_mask = a.one_mask & m32;

            if (bits <= 32u && a.umax <= mask) {
                r.umin = a.umin;
                r.umax = a.umax;

                if (!ir_type_is_signed(t) || r.umax <= (uint64_t)r.smax) {
                    r.smin = (int64_t)r.umin;
                    r.smax = (int64_t)r.umax;
                }
            }

            return r;
        }
    }
    case IR_BOOL: {
        LatVal a = vals[inst->ops[0]];
        IrType st = f->values[inst->ops[0]].type;

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if ((ir_type_is_int(st) || ir_type_is_ptr(st)) && a.kind == LAT_CONST) {
            return lat_const(IR_I1, (a.cval & type_u_mask(st)) != 0ULL ? 1ULL : 0ULL);
        }

        if ((ir_type_is_int(st) || ir_type_is_ptr(st)) &&
            (a.umin || (a.one_mask & type_mask32(st)))) {
            return lat_const(IR_I1, 1ULL);
        }

        if (st == IR_F32 && a.kind == LAT_CONST) {
            uint32_t ua = (uint32_t)a.cval;
            uint32_t ea = (ua >> 23) & 0xFFu;

            if (!(ea == 0xFFu && (ua & 0x7FFFFFu) != 0u)) {
                return lat_const(IR_I1, (ua & 0x7FFFFFFFu) != 0u ? 1ULL : 0ULL);
            }
        }

        return lat_full_type(IR_I1);
    }
    case IR_CMP: {
        IrType op_t = f->values[inst->ops[0]].type;
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (ir_type_is_int(op_t) && a.kind == LAT_CONST && b.kind == LAT_CONST) {
            return lat_const(IR_I1, ir_compare_constants(inst->u.cmp.pred, op_t, a.cval, b.cval));
        }

        // Loop induction can compare the low words of two addresses from the same symbol
        if (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE) {
            IrValId left = inst->ops[0];
            IrValId right = inst->ops[1];
            const IrInst *d0 = f->values[left].is_param ? NULL : f->values[left].def_inst;
            const IrInst *d1 = f->values[right].is_param ? NULL : f->values[right].def_inst;
            const Symbol *s0 = NULL, *s1 = NULL;
            int64_t o0 = 0, o1 = 0;
            int low_words = (op_t == IR_U16 || op_t == IR_I16) && d0 && d1 &&
                d0->op == IR_PTR_TO_INT && d1->op == IR_PTR_TO_INT &&
                f->values[d0->ops[0]].type == IR_PTR16 && f->values[d1->ops[0]].type == IR_PTR16;

            if (low_words) {
                left = d0->ops[0];
                right = d1->ops[0];
            }

            if ((ir_type_is_ptr(op_t) || low_words) &&
                resolve_sym_const_addr(f, left, vals, f->value_count, &s0, &o0) &&
                resolve_sym_const_addr(f, right, vals, f->value_count, &s1, &o1) && s0 == s1) {
                uint64_t eq = low_words ? (uint16_t)o0 == (uint16_t)o1 : o0 == o1;

                return lat_const(IR_I1, inst->u.cmp.pred == IR_CMP_EQ ? eq : (eq ^ 1ULL));
            }

            if (ir_type_is_ptr(op_t) && d0 && d1 && d0->op == IR_SLOT_ADDR && d1->op == IR_SLOT_ADDR &&
                d0->u.slot.slot_id == d1->u.slot.slot_id) {
                uint64_t eq = (d0->u.slot.offset == d1->u.slot.offset) ? 1ULL : 0ULL;

                return lat_const(IR_I1, inst->u.cmp.pred == IR_CMP_EQ ? eq : (eq ^ 1ULL));
            }
        }

        if (op_t == IR_F32 && a.kind == LAT_CONST && b.kind == LAT_CONST) {
            uint32_t ua = (uint32_t)a.cval;
            uint32_t ub = (uint32_t)b.cval;
            uint32_t ea = (ua >> 23) & 0xFFu;
            uint32_t eb = (ub >> 23) & 0xFFu;

            if (!(ea == 0xFFu && (ua & 0x7FFFFFu) != 0u) &&
                !(eb == 0xFFu && (ub & 0x7FFFFFu) != 0u)) {
                float fa, fb;
                uint64_t cmp_res = 0;

                memcpy(&fa, &ua, 4);
                memcpy(&fb, &ub, 4);

                switch (inst->u.cmp.pred) {
                case IR_CMP_EQ:
                    cmp_res = (fa == fb);
                    break;
                case IR_CMP_NE:
                    cmp_res = (fa != fb);
                    break;
                case IR_CMP_SLT:
                case IR_CMP_ULT:
                    cmp_res = (fa < fb);
                    break;
                case IR_CMP_SLE:
                case IR_CMP_ULE:
                    cmp_res = (fa <= fb);
                    break;
                case IR_CMP_SGT:
                case IR_CMP_UGT:
                    cmp_res = (fa > fb);
                    break;
                case IR_CMP_SGE:
                case IR_CMP_UGE:
                    cmp_res = (fa >= fb);
                    break;
                default:
                    return lat_full_type(IR_I1);
                }

                return lat_const(IR_I1, cmp_res);
            }
        }

        // Non-overlapping range or known-bit proofs for integer comparisons
        if (ir_type_is_int(op_t) && ir_type_bits(op_t) <= 32u) {
            uint32_t cm32 = type_mask32(op_t);

            switch (inst->u.cmp.pred) {
            case IR_CMP_EQ:
            case IR_CMP_NE:
                if (a.umax < b.umin || b.umax < a.umin ||
                    a.smax < b.smin || b.smax < a.smin ||
                    ((a.one_mask & b.zero_mask) & cm32) != 0u ||
                    ((a.zero_mask & b.one_mask) & cm32) != 0u) {
                    return lat_const(IR_I1, inst->u.cmp.pred == IR_CMP_NE);
                }

                break;
            case IR_CMP_ULT:
                if (a.umax < b.umin) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.umin >= b.umax) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_ULE:
                if (a.umax <= b.umin) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.umin > b.umax) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_UGT:
                if (a.umin > b.umax) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.umax <= b.umin) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_UGE:
                if (a.umin >= b.umax) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.umax < b.umin) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_SLT:
                if (a.smax < b.smin) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.smin >= b.smax) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_SLE:
                if (a.smax <= b.smin) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.smin > b.smax) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_SGT:
                if (a.smin > b.smax) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.smax <= b.smin) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            case IR_CMP_SGE:
                if (a.smin >= b.smax) {
                    return lat_const(IR_I1, 1ULL);
                }

                if (a.smax < b.smin) {
                    return lat_const(IR_I1, 0ULL);
                }

                break;
            default:
                break;
            }
        }

        return lat_full_type(IR_I1);
    }
    case IR_SELECT: {
        LatVal c = vals[inst->ops[0]];
        LatVal tv = vals[inst->ops[1]];
        LatVal fv = vals[inst->ops[2]];

        if (c.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (c.kind == LAT_CONST) {
            return (c.cval & 1ULL) ? tv : fv;
        }

        return lat_join(t, tv, fv);
    }
    case IR_FADD:
    case IR_FSUB:
    case IR_FMUL:
    case IR_FDIV: {
        LatVal a = vals[inst->ops[0]];
        LatVal b = vals[inst->ops[1]];

        if (a.kind == LAT_UNDEF || b.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (t == IR_F32 && a.kind == LAT_CONST && b.kind == LAT_CONST) {
            uint32_t ua = (uint32_t)a.cval;
            uint32_t ub = (uint32_t)b.cval;
            uint32_t ea = (ua >> 23) & 0xFFu;
            uint32_t eb = (ub >> 23) & 0xFFu;

            if (ea != 0xFFu && eb != 0xFFu &&
                !(ea == 0u && (ua & 0x7FFFFFu) != 0u) &&
                !(eb == 0u && (ub & 0x7FFFFFu) != 0u) &&
                !(inst->op == IR_FDIV && (ub & 0x7FFFFFFFu) == 0u)) {
                float fa, fb, fr;
                uint32_t ur, er;

                memcpy(&fa, &ua, 4);
                memcpy(&fb, &ub, 4);

                if (inst->op == IR_FADD) {
                    fr = fa + fb;
                } else if (inst->op == IR_FSUB) {
                    fr = fa - fb;
                } else if (inst->op == IR_FMUL) {
                    fr = fa * fb;
                } else {
                    fr = fa / fb;
                }

                memcpy(&ur, &fr, 4);
                er = (ur >> 23) & 0xFFu;

                if (er != 0xFFu && !(er == 0u && (ur & 0x7FFFFFu) != 0u)) {
                    return lat_const(IR_F32, ur);
                }
            } else if (inst->op == IR_FDIV && ea != 0xFFu &&
                       (ua & 0x7FFFFFFFu) != 0u && (ub & 0x7FFFFFFFu) == 0u) {
                uint32_t inf_bits = ((ua ^ ub) & 0x80000000u) | 0x7F800000u;

                return lat_const(IR_F32, inf_bits);
            } else if (inst->op == IR_FDIV && (ua & 0x7FFFFFFFu) == 0u &&
                       (ub & 0x7FFFFFFFu) == 0u) {
                return lat_const(IR_F32, 0x7FC00000u);
            }
        }

        return lat_full_type(t);
    }
    case IR_FNEG: {
        LatVal a = vals[inst->ops[0]];

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (t == IR_F32 && a.kind == LAT_CONST) {
            return lat_const(IR_F32, ((uint32_t)a.cval) ^ 0x80000000u);
        }

        return lat_full_type(t);
    }
    case IR_FTOI: {
        LatVal a = vals[inst->ops[0]];
        IrType st = f->values[inst->ops[0]].type;

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (st == IR_F32 && a.kind == LAT_CONST && ir_type_is_int(t) && bits == 64u) {
            uint64_t raw;

            if (exact_binary32_wide_integer((uint32_t)a.cval, !ir_type_is_signed(t), &raw)) {
                return lat_const(t, raw);
            }
        }

        if (st == IR_F32 && a.kind == LAT_CONST && ir_type_is_int(t) && ir_type_bits(t) <= 32u) {
            uint32_t ua = (uint32_t)a.cval;
            uint32_t ea = (ua >> 23) & 0xFFu;

            if (ea != 0xFFu && !(ea == 0u && (ua & 0x7FFFFFu) != 0u)) {
                float fa;

                memcpy(&fa, &ua, 4);

                if (ir_type_is_signed(t)) {
                    int64_t lo = -(1LL << (bits - 1u));
                    int64_t hi = (1LL << (bits - 1u)) - 1LL;

                    if (fa >= (float)lo && fa < (float)(hi + 1LL)) {
                        int64_t iv = (int64_t)fa;

                        if (iv >= lo && iv <= hi) {
                            return lat_const(t, ((uint64_t)iv) & mask);
                        }
                    }
                } else {
                    if (fa >= 0.0f && fa < (float)(1ULL << bits)) {
                        uint64_t uv = (uint64_t)fa;

                        if (uv <= mask) {
                            return lat_const(t, uv & mask);
                        }
                    }
                }
            }
        }

        return lat_full_type(t);
    }
    case IR_ITOF: {
        LatVal a = vals[inst->ops[0]];
        IrType st = f->values[inst->ops[0]].type;

        if (a.kind == LAT_UNDEF) {
            return lat_undef();
        }

        if (t == IR_F32 && a.kind == LAT_CONST && ir_type_is_int(st) && ir_type_bits(st) == 64u) {
            Binary32Endpoints ends = binary32_integer_endpoints(a.cval, !ir_type_is_signed(st));

            // Rounding and exception flags remain runtime work for inexact conversions
            if (ends.toward_zero == ends.away_from_zero) {
                return lat_const(t, ends.toward_zero);
            }
        }

        if (t == IR_F32 && a.kind == LAT_CONST && ir_type_is_int(st) && ir_type_bits(st) <= 32u) {
            uint32_t sbits = ir_type_bits(st);
            float fr;
            uint32_t ur;

            if (ir_type_is_signed(st)) {
                fr = (float)sign_extend_n(a.cval, sbits);
            } else {
                fr = (float)(a.cval & type_u_mask(st));
            }

            memcpy(&ur, &fr, 4);
            return lat_const(IR_F32, ur);
        }

        return lat_full_type(t);
    }
    default:
        return lat_full_type(t);
    }
}

// Let the signed range, unsigned range and known bits share what each one proves
static LatVal lat_tighten(IrType t, LatVal r)
{
    uint32_t bits = ir_type_bits(t);
    uint32_t m32 = type_mask32(t);
    uint64_t sign = 0;
    uint64_t possible;

    if (r.kind != LAT_KNOWN || !ir_type_is_int(t) || bits < 2u || bits > 32u) {
        return r;
    }

    sign = 1ULL << (bits - 1u);

    // Unsigned types keep both pairs in the unsigned view, so they always agree
    if (!ir_type_is_signed(t) || r.smin >= 0) {
        if (r.smin >= 0 && (uint64_t)r.smin > r.umin) {
            r.umin = (uint64_t)r.smin;
        }

        if (r.smax >= 0 && (uint64_t)r.smax < r.umax) {
            r.umax = (uint64_t)r.smax;
        }
    }

    if (!ir_type_is_signed(t) || r.umax < sign) {
        if ((int64_t)r.umin > r.smin) {
            r.smin = (int64_t)r.umin;
        }

        if ((int64_t)r.umax < r.smax) {
            r.smax = (int64_t)r.umax;
        }
    }

    // Bits that can never be one cap the unsigned range
    possible = (uint64_t)((~r.zero_mask) & m32);

    if (possible < r.umax) {
        r.umax = possible;
    }

    if ((uint64_t)(r.one_mask & m32) > r.umin) {
        r.umin = r.one_mask & m32;
    }

    // Bits above the top of the unsigned range are zero
    if (r.umax <= m32) {
        uint32_t top = (uint32_t)r.umax;

        top |= top >> 1;
        top |= top >> 2;
        top |= top >> 4;
        top |= top >> 8;
        top |= top >> 16;
        r.zero_mask |= m32 & ~top;
    }

    if (r.umin > r.umax || r.smin > r.smax) {
        return r;
    }

    if (r.umin == r.umax) {
        return lat_const(t, r.umin);
    }

    return r;
}

static LatVal eval_inst(const IrFunc *f, const Parser *p, const IrInst *inst,
                        const LatVal *vals, int allow_ipa)
{
    return lat_tighten(inst->type, eval_inst_raw(f, p, inst, vals, allow_ipa));
}

static LatVal edge_range(const IrFunc *f, const IrInst *compare, int taken, IrValId arg,
                         const LatVal *values)
{
    IrType type = f->values[arg].type;
    LatVal bounds = lat_full_type(type);
    const IrValue *limit;
    uint64_t bottom, top;
    IrCmpPred pred;
    int strict_upper;

    if (!compare || !ir_type_is_int(type) || ir_type_bits(type) > 32u) {
        return bounds;
    }

    if (compare->op == IR_BOOL && compare->ops[0] == arg && !ir_type_is_signed(type)) {
        bounds.umin = bounds.smin = taken != 0;
        if (!taken) {
            bounds.umax = bounds.smax = 0;
        }

        return bounds;
    }

    if (compare->op != IR_CMP) {
        return bounds;
    }

    if (compare->ops[0] != arg) {
        const IrValue *lhs_v = &f->values[compare->ops[0]];
        const IrInst *lhs_def = lhs_v->is_param ? NULL : lhs_v->def_inst;

        if (!lhs_def || (lhs_def->op != IR_ZEXT && lhs_def->op != IR_SEXT) ||
            lhs_def->op_count != 1u || lhs_def->ops[0] != arg ||
            ir_type_bits(lhs_v->type) != ir_type_bits(type)) {
            return bounds;
        }
    }

    pred = compare->u.cmp.pred;
    limit = &f->values[compare->ops[1]];

    // Keep a decrementing unsigned counter above zero on its back edge
    if ((pred == IR_CMP_EQ || pred == IR_CMP_NE) && !ir_type_is_signed(type) &&
        limit->def_inst && limit->def_inst->op == IR_CONST && !limit->def_inst->u.imm.u64) {
        int nonzero = taken == (pred == IR_CMP_NE);

        bounds.umin = bounds.smin = nonzero;
        if (!nonzero) {
            bounds.umax = bounds.smax = 0;
        }

        return bounds;
    }

    if (pred == IR_CMP_SLT || pred == IR_CMP_SLE || pred == IR_CMP_SGT || pred == IR_CMP_SGE) {
        int64_t sbot, stop;

        if (!ir_type_is_signed(type)) {
            return bounds;
        }

        if (limit->def_inst && limit->def_inst->op == IR_CONST) {
            sbot = stop = sign_extend_n(limit->def_inst->u.imm.u64, ir_type_bits(type));
        } else if (values && values[compare->ops[1]].kind != LAT_UNDEF) {
            sbot = values[compare->ops[1]].smin;
            stop = values[compare->ops[1]].smax;
        } else if (!values && limit->known.valid && limit->known.signed_valid) {
            sbot = limit->known.min;
            stop = limit->known.max;
        } else {
            return bounds;
        }

        strict_upper = pred == IR_CMP_SLT || pred == IR_CMP_SGE;

        if (taken == (pred == IR_CMP_SLT || pred == IR_CMP_SLE)) {
            if (stop > bounds.smin || !strict_upper) {
                bounds.smax = stop - strict_upper;
            }
        } else if (sbot < bounds.smax || strict_upper) {
            bounds.smin = sbot + !strict_upper;
        }

        if (bounds.smin >= 0) {
            bounds.umin = (uint64_t)bounds.smin;
            bounds.umax = (uint64_t)bounds.smax;
        }

        return bounds;
    }

    if (pred != IR_CMP_ULT && pred != IR_CMP_UGE && pred != IR_CMP_ULE && pred != IR_CMP_UGT) {
        return bounds;
    }

    if (limit->def_inst && limit->def_inst->op == IR_CONST) {
        bottom = top = limit->def_inst->u.imm.u64 & type_u_mask(type);
    } else if (values && values[compare->ops[1]].kind != LAT_UNDEF) {
        bottom = values[compare->ops[1]].umin;
        top = values[compare->ops[1]].umax;
    } else if (!values && limit->known.valid) {
        bottom = limit->known.umin;
        top = limit->known.umax;
    } else {
        return bounds;
    }

    strict_upper = pred == IR_CMP_ULT || pred == IR_CMP_UGE;

    if (taken == (pred == IR_CMP_ULT || pred == IR_CMP_ULE)) {
        if (top >= (unsigned)strict_upper) {
            bounds.umax = top - strict_upper;
        }
    } else if (bottom < bounds.umax || strict_upper) {
        bounds.umin = bottom + !strict_upper;
    }

    if (!ir_type_is_signed(type) || bounds.umax <= (uint64_t)bounds.smax) {
        bounds.smin = (int64_t)bounds.umin;
        bounds.smax = (int64_t)bounds.umax;
    }

    return bounds;
}

// Only a back edge can enter this block without carrying the guard's result
static int enters_through_guard(const IrFunc *f, const IrBlock *block)
{
    uint32_t i;

    for (i = 0; i < block->pred_count; ++i) {
        IrBlockId pred = block->preds[i];

        if (pred != block->idom && !ir_block_dominates(f, block->id, pred)) {
            return 0;
        }
    }

    return 1;
}

// Branches listed by the values their tests read, so a guard walk can jump straight
// to the few branches that can narrow one value instead of climbing every dominator
struct IrGuardIndex {
    uint32_t value_count;
    uint32_t *first;   // value v owns blocks[first[v]] up to blocks[first[v + 1]]
    IrBlockId *blocks; // blocks entered through such a branch, deepest first
    int stale;         // an edit may have pointed some test at a different value
};

// The values the branch into this block tests, read directly or through one cast,
// a superset of the values edge_range can learn anything about
static uint32_t guard_step_values(const IrFunc *f, const IrBlock *block, IrValId out[2])
{
    const IrInst *branch;
    const IrInst *test;
    const IrInst *cast;
    IrValId tested;
    uint32_t count = 0;

    if (block->idom == IR_BLOCK_NONE || block->idom == block->id) {
        return 0;
    }

    branch = f->blocks[block->idom]->last;

    if (!branch || branch->op != IR_COND_BR ||
        (branch->u.cond_br.true_target == block->id) == (branch->u.cond_br.false_target == block->id)) {
        return 0;
    }

    test = f->values[branch->ops[0]].def_inst;

    if (!test || (test->op != IR_CMP && test->op != IR_BOOL) || test->ops[0] >= f->value_count) {
        return 0;
    }

    tested = test->ops[0];
    out[count++] = tested;
    cast = f->values[tested].def_inst;

    if (cast && (cast->op == IR_ZEXT || cast->op == IR_SEXT || cast->op == IR_PTR_TO_INT) &&
        cast->ops[0] < f->value_count && cast->ops[0] != tested) {
        out[count++] = cast->ops[0];
    }

    return count;
}

static void guard_index_need(const void *memory)
{
    if (!memory) {
        fputs("zicc: out of memory in the guard index\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static void guard_index_free(IrGuardIndex *index)
{
    free(index->first);
    free(index->blocks);
    memset(index, 0, sizeof *index);
}

static void guard_index_build(IrGuardIndex *index, const IrFunc *f)
{
    uint32_t nb = f->block_count;
    uint32_t nv = f->value_count;
    IrBlockId *by_entry = calloc(nb + 1u, sizeof *by_entry); // block at each dominator tree entry time
    uint32_t *fill = NULL;
    uint32_t total = 0;

    guard_index_free(index);
    index->value_count = nv;
    index->first = calloc(nv + 1u, sizeof *index->first);
    guard_index_need(by_entry);
    guard_index_need(index->first);

    for (uint32_t i = 0; i <= nb; ++i) {
        by_entry[i] = IR_BLOCK_NONE;
    }

    for (uint32_t i = 0; i < nb; ++i) {
        uint32_t entry = f->blocks[i]->dom_tin;

        if (entry != 0u && entry <= nb) {
            by_entry[entry] = i;
        }
    }

    // Count first, then fill, visiting later entry times first so deeper guards come first
    for (int pass = 0; pass < 2; ++pass) {
        for (uint32_t entry = nb; entry > 0u; --entry) {
            IrValId tested[2];
            uint32_t count;

            if (by_entry[entry] == IR_BLOCK_NONE) {
                continue;
            }

            count = guard_step_values(f, f->blocks[by_entry[entry]], tested);

            for (uint32_t k = 0; k < count; ++k) {
                if (pass == 0) {
                    ++index->first[tested[k] + 1u];
                } else {
                    index->blocks[fill[tested[k]]++] = by_entry[entry];
                }
            }
        }

        if (pass == 0) {
            for (uint32_t v = 0; v < nv; ++v) {
                index->first[v + 1u] += index->first[v];
            }

            total = index->first[nv];
            index->blocks = malloc((total ? total : 1u) * sizeof *index->blocks);
            fill = malloc((nv ? nv : 1u) * sizeof *fill);
            guard_index_need(index->blocks);
            guard_index_need(fill);
            memcpy(fill, index->first, nv * sizeof *fill);
        }
    }

    free(fill);
    free(by_entry);
}

// Same dominator tree test as ir_block_dominates, matching the idom chain a guard walk climbs
static int guard_step_dominates(const IrBlock *step, const IrBlock *use)
{
    return step->dom_tin != 0u && step->dom_tin <= use->dom_tin && use->dom_tout <= step->dom_tout;
}

// Keep the parts of a range that fit both it and the branch's bounds
static LatVal narrow_to_bounds(LatVal range, LatVal bounds)
{
    LatVal narrowed = range;

    if (bounds.smin > narrowed.smin) {
        narrowed.smin = bounds.smin;
    }

    if (bounds.smax < narrowed.smax) {
        narrowed.smax = bounds.smax;
    }

    if (bounds.umin > narrowed.umin) {
        narrowed.umin = bounds.umin;
    }

    if (bounds.umax < narrowed.umax) {
        narrowed.umax = bounds.umax;
    }

    // A non-negative signed range is also its own unsigned range
    if (narrowed.smin >= 0) {
        if ((uint64_t)narrowed.smin > narrowed.umin) {
            narrowed.umin = (uint64_t)narrowed.smin;
        }

        if ((uint64_t)narrowed.smax < narrowed.umax) {
            narrowed.umax = (uint64_t)narrowed.smax;
        }
    }

    // An empty range means the use is unreachable, so keep the plain facts
    if (narrowed.smin <= narrowed.smax && narrowed.umin <= narrowed.umax) {
        return narrowed;
    }

    return range;
}

// A branch that does not test the value only offers the type's own limits. Once
// those limits change nothing, every such branch can be skipped
static int range_fits_type(LatVal range, IrType type)
{
    LatVal limited = narrow_to_bounds(range, lat_full_type(type));

    return limited.smin == range.smin && limited.smax == range.smax &&
           limited.umin == range.umin && limited.umax == range.umax;
}

// Narrow by the branch that leads into this block from its immediate dominator
static LatVal narrow_by_guard_step(const IrFunc *f, const IrBlock *block, IrValId value,
                                   const LatVal *vals, LatVal range)
{
    const IrInst *branch = f->blocks[block->idom]->last;

    if (branch && branch->op == IR_COND_BR) {
        int on_true = branch->u.cond_br.true_target == block->id;
        int on_false = branch->u.cond_br.false_target == block->id;
        const IrInst *test = f->values[branch->ops[0]].def_inst;

        if (on_true != on_false && test && (test->op == IR_CMP || test->op == IR_BOOL) &&
            enters_through_guard(f, block)) {
            range = narrow_to_bounds(range, edge_range(f, test, on_true, value, vals));
        }
    }

    return range;
}

// Narrow a value's lattice range by the dominating branches its use must pass,
// so i + 1 under an i < 256 guard cannot wrap
static LatVal refine_guarded_range(const IrFunc *f, const IrGuardIndex *index, IrValId value,
                                   IrBlockId use_block, const LatVal *vals, LatVal range)
{
    const IrBlock *block = f->blocks[use_block];
    IrType type = f->values[value].type;

    if (range.kind != LAT_KNOWN || !ir_type_is_int(type) || ir_type_bits(type) > 32u) {
        return range;
    }

    // Visit only the branches that test this value, deepest first like the walk below
    if (index && !index->stale && f->dom_valid && value < index->value_count &&
        range_fits_type(range, type)) {
        const IrBlock *use = block;
        uint32_t k;

        block = NULL;

        for (k = index->first[value]; k < index->first[value + 1u]; ++k) {
            const IrBlock *step = f->blocks[index->blocks[k]];

            if (!guard_step_dominates(step, use)) {
                continue;
            }

            range = narrow_by_guard_step(f, step, value, vals, range);

            // Unrelated branches above this one could matter again, so climb them all
            if (!range_fits_type(range, type)) {
                block = f->blocks[step->idom];
                break;
            }
        }

        if (!block) {
            return range;
        }
    }

    while (f->dom_valid && block->idom != IR_BLOCK_NONE && block->idom != block->id) {
        range = narrow_by_guard_step(f, block, value, vals, range);
        block = f->blocks[block->idom];
    }

    return range;
}

static LatVal guarded_range(const IrFunc *f, IrValId value, IrBlockId use_block, const LatVal *vals)
{
    return refine_guarded_range(f, NULL, value, use_block, vals, vals[value]);
}

// An earlier branch like x < 0 can prove x is non-negative where it is used
static int nonneg_where_used(const IrFunc *f, IrGuardIndex *index, IrValId value, IrBlockId use_block,
                             const LatVal *vals)
{
    LatVal range;

    if (is_known_nonneg(f->values[value].type, &vals[value])) {
        return 1;
    }

    // An edit since the last build may have pointed a test at a different value
    if (index->stale && f->dom_valid) {
        guard_index_build(index, f);
    }

    range = refine_guarded_range(f, index, value, use_block, vals, vals[value]);
    return range.kind == LAT_KNOWN && is_known_nonneg(f->values[value].type, &range);
}

// Lower the upper bound by the branch that leads into this block from its immediate dominator
static uint64_t guard_step_unsigned_max(const IrFunc *f, const IrBlock *block, IrValId value,
                                        uint64_t upper)
{
    const IrValue *v = &f->values[value];
    const IrInst *branch = f->blocks[block->idom]->last;

    if (branch && branch->op == IR_COND_BR) {
        int on_true = branch->u.cond_br.true_target == block->id;
        int on_false = branch->u.cond_br.false_target == block->id;

        if (on_true != on_false && enters_through_guard(f, block)) {
            const IrInst *test = f->values[branch->ops[0]].def_inst;
            IrValId tested_value = value;

            // Pointer comparisons lower through an integer with the same bits
            if (test && test->op == IR_CMP && v->type == IR_PTR16) {
                const IrValue *lhs = &f->values[test->ops[0]];
                const IrInst *cast = lhs->def_inst;

                if (ir_type_bits(lhs->type) == 16u && cast &&
                    cast->op == IR_PTR_TO_INT && cast->ops[0] == value) {
                    tested_value = test->ops[0];
                }
            }

            LatVal bounds = edge_range(f, test, on_true, tested_value, NULL);

            if (bounds.umax < upper) {
                upper = bounds.umax;
            }
        }
    }

    return upper;
}

static uint64_t guarded_unsigned_max(const IrFunc *f, const IrGuardIndex *index, IrValId value,
                                     IrBlockId use_block)
{
    const IrValue *v = &f->values[value];
    uint64_t upper = type_u_mask(v->type);
    const IrBlock *block = f->blocks[use_block];

    if (v->known.valid && ir_type_bits(v->type) <= 32u) {
        upper = v->known.umax;
    }

    // A branch that does not test the value can only cap it at its type's mask, which changes
    // nothing once the bound is already inside it, so visit only the branches that test it
    if (index && !index->stale && f->dom_valid && value < index->value_count &&
        upper <= type_u_mask(v->type)) {
        for (uint32_t k = index->first[value]; k < index->first[value + 1u]; ++k) {
            const IrBlock *step = f->blocks[index->blocks[k]];

            if (guard_step_dominates(step, block)) {
                upper = guard_step_unsigned_max(f, step, value, upper);
            }
        }

        return upper;
    }

    while (f->dom_valid && block->idom != IR_BLOCK_NONE && block->idom != block->id) {
        upper = guard_step_unsigned_max(f, block, value, upper);
        block = f->blocks[block->idom];
    }

    return upper;
}

IrGuardIndex *ir_guard_index_create(const IrFunc *f)
{
    IrGuardIndex *index = calloc(1, sizeof *index);

    guard_index_need(index);
    guard_index_build(index, f);
    return index;
}

void ir_guard_index_destroy(IrGuardIndex *index)
{
    if (!index) {
        return;
    }

    guard_index_free(index);
    free(index);
}

// Same as ir_unsigned_max_at, but jumps to the branches that test the value. The index must
// come from the current dominator tree, with no operand or branch edits since it was built
uint64_t ir_unsigned_max_with_guards(const IrFunc *f, const IrGuardIndex *guards, IrValId value,
                                     IrBlockId use_block)
{
    uint64_t upper = guarded_unsigned_max(f, guards, value, use_block);
    const IrInst *cast = f->values[value].def_inst;

    // The unsigned value before a zero extension obeys the same upper bound
    while (cast && cast->op == IR_ZEXT) {
        uint64_t inner = guarded_unsigned_max(f, guards, cast->ops[0], use_block);

        if (inner < upper) {
            upper = inner;
        }

        cast = f->values[cast->ops[0]].def_inst;
    }

    return upper;
}

uint64_t ir_unsigned_max_at(const IrFunc *f, IrValId value, IrBlockId use_block)
{
    return ir_unsigned_max_with_guards(f, NULL, value, use_block);
}

static void mark_val_use_blocks_dirty(IrValId v, uint32_t nv,
                                      const uint32_t *use_off, const IrBlockId *use_blks,
                                      uint8_t *blk_dirty)
{
    if (v >= nv) {
        return;
    }

    for (uint32_t k = use_off[v]; k < use_off[v + 1u]; ++k) {
        blk_dirty[use_blks[k]] = 1;
    }
}

static void record_edge_args(const IrFunc *f, IrBlockId src_id, IrBlockId dst_id,
                             const IrValList *args, const IrInst *compare, int taken,
                             LatVal *vals, int *changed, uint32_t nv,
                             const uint32_t *use_off, const IrBlockId *use_blks,
                             uint8_t *blk_dirty, uint8_t *val_changed)
{
    const IrBlock *dst = f->blocks[dst_id];
    uint32_t i;

    for (i = 0; i < dst->param_count && i < args->count; ++i) {
        IrValId pv = dst->params[i];
        IrValId av = args->items[i];
        LatVal cur = vals[pv];
        IrType type = f->values[pv].type;
        LatVal bounds = edge_range(f, compare, taken, av, vals);
        LatVal incoming = vals[av];
        LatVal next;

        // A separate preheader still carries bounds from the branch that entered it
        if (!compare) {
            bounds = refine_guarded_range(f, NULL, av, src_id, vals, bounds);
        }

        if (incoming.kind == LAT_UNDEF || incoming.umin > bounds.umax || incoming.umax < bounds.umin) {
            continue;
        }

        if (incoming.umin < bounds.umin) {
            incoming.umin = bounds.umin;
        }

        if (incoming.umax > bounds.umax) {
            incoming.umax = bounds.umax;
        }

        if (incoming.smin < bounds.smin) {
            incoming.smin = bounds.smin;
        }

        if (incoming.smax > bounds.smax) {
            incoming.smax = bounds.smax;
        }

        next = lat_join(type, cur, incoming);

        if (!lat_equal(&cur, &next)) {
            if (cur.kind != LAT_UNDEF && cur.widen_hits >= 2u) {
                // Jump to the branch limit instead of adding one trip per SCCP iteration
                // Only a bound that is still moving jumps, so a counter climbing from zero
                // keeps its zero floor
                LatVal full = lat_join(type, cur, bounds);

                if (next.smin < cur.smin) {
                    next.smin = full.smin;
                }

                if (next.smax > cur.smax) {
                    next.smax = full.smax;
                }

                if (next.umin < cur.umin) {
                    next.umin = full.umin;
                }

                if (next.umax > cur.umax) {
                    next.umax = full.umax;
                }

                // A signed counter that keeps its zero floor has the same unsigned range
                if (ir_type_is_signed(type) && next.smin >= 0) {
                    if ((uint64_t)next.smin > next.umin) {
                        next.umin = (uint64_t)next.smin;
                    }

                    if ((uint64_t)next.smax < next.umax) {
                        next.umax = (uint64_t)next.smax;
                    }
                }

                next.kind = LAT_KNOWN;
                next.widen_hits = cur.widen_hits;
            } else {
                next.widen_hits = (uint8_t)(cur.widen_hits + (cur.kind != LAT_UNDEF ? 1u : 0u));
            }

            if (!lat_equal(&cur, &next)) {
                vals[pv] = next;
                *changed = 1;

                if (blk_dirty) {
                    blk_dirty[dst_id] = 1;
                    mark_val_use_blocks_dirty(pv, nv, use_off, use_blks, blk_dirty);
                }

                if (val_changed && pv < nv) {
                    val_changed[pv] = 1;
                }
            }
        }
    }
}

// Every bit at or below the highest demanded bit, which is what carries can reach
static uint32_t low_bits_through(uint32_t demanded)
{
    demanded |= demanded >> 1;
    demanded |= demanded >> 2;
    demanded |= demanded >> 4;
    demanded |= demanded >> 8;
    demanded |= demanded >> 16;
    return demanded;
}

static int const_bits(const IrFunc *f, IrValId v, int32_t *out)
{
    const IrValue *val;

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 0;
    }

    val = &f->values[v];

    if (val->is_param || !val->def_inst || val->def_inst->op != IR_CONST ||
        !ir_type_is_int(val->type) || ir_type_bits(val->type) > 32u) {
        return 0;
    }

    *out = (int32_t)(uint32_t)(val->def_inst->u.imm.u64 & type_mask32(val->type));
    return 1;
}

static uint32_t value_bits(const IrFunc *f, IrValId v)
{
    IrType type = f->values[v].type;

    if (!ir_type_is_int(type) || ir_type_bits(type) > 32u) {
        return 0xFFFFFFFFu;
    }

    return type_mask32(type);
}

static int add_demand(uint32_t *demanded, IrValId v, uint32_t bits)
{
    if ((demanded[v] | bits) == demanded[v]) {
        return 0;
    }

    demanded[v] |= bits;
    return 1;
}

static int demand_edge(const IrFunc *f, uint32_t *demanded, IrBlockId target, const IrValList *args)
{
    const IrBlock *dst = f->blocks[target];
    int changed = 0;

    for (uint32_t i = 0; i < args->count; ++i) {
        uint32_t bits = i < dst->param_count ? demanded[dst->params[i]] : 0xFFFFFFFFu;

        changed |= add_demand(demanded, args->items[i], bits);
    }

    return changed;
}

// Which operand bits can change the bits that users of the result read
static uint32_t operand_demand(const IrFunc *f, const IrInst *inst, uint32_t k, uint32_t result)
{
    IrValId op = inst->ops[k];
    uint32_t all = value_bits(f, op);
    int32_t amount;

    if (inst->result == IR_VAL_NONE || value_bits(f, inst->result) == 0xFFFFFFFFu || all == 0xFFFFFFFFu) {
        return 0xFFFFFFFFu;
    }

    switch (inst->op) {
    case IR_AND:
        if (inst->ops[1 - k] < f->value_count && const_bits(f, inst->ops[1 - k], &amount)) {
            return result & (uint32_t)amount & all;
        }

        return result & all;
    case IR_OR:
    case IR_XOR:
        return result & all;
    case IR_ADD:
    case IR_SUB:
    case IR_MUL:
    case IR_NEG:
        return low_bits_through(result) & all;
    case IR_NOT:
        return result & all;
    case IR_TRUNC:
    case IR_ZEXT:
        return result & all;
    case IR_SHL:
        if (k == 0u && const_bits(f, inst->ops[1], &amount) && amount >= 0 && amount < 32) {
            return (result >> amount) & all;
        }

        return all;
    case IR_LSHR:
        if (k == 0u && const_bits(f, inst->ops[1], &amount) && amount >= 0 && amount < 32) {
            return (result << amount) & all;
        }

        return all;
    case IR_SELECT:
        return k == 0u ? all : result & all;
    default:
        return all;
    }
}

// Drop masks that only clear bits no user ever reads
static int drop_undemanded_masks(IrFunc *f)
{
    uint32_t nv = f->value_count;
    uint32_t *demanded = calloc(nv ? nv : 1u, sizeof *demanded);
    int changed = 1;
    int folded = 0;

    if (!demanded) {
        fputs("zicc: out of memory in drop_undemanded_masks\n", stderr);
        exit(EXIT_FAILURE);
    }

    while (changed) {
        changed = 0;

        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            for (const IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
                uint32_t result = inst->result != IR_VAL_NONE ? demanded[inst->result] : 0u;

                for (uint32_t k = 0; k < inst->op_count; ++k) {
                    changed |= add_demand(demanded, inst->ops[k], operand_demand(f, inst, k, result));
                }

                if (inst->op == IR_CALL) {
                    for (uint32_t k = 0; k < inst->u.call.args.count; ++k) {
                        changed |= add_demand(demanded, inst->u.call.args.items[k], 0xFFFFFFFFu);
                    }

                    if (inst->u.call.callee_val != IR_VAL_NONE) {
                        changed |= add_demand(demanded, inst->u.call.callee_val, 0xFFFFFFFFu);
                    }

                    if (inst->u.call.has_sret && inst->u.call.sret_ptr != IR_VAL_NONE) {
                        changed |= add_demand(demanded, inst->u.call.sret_ptr, 0xFFFFFFFFu);
                    }
                } else if (inst->op == IR_BR) {
                    changed |= demand_edge(f, demanded, inst->u.br.target, &inst->u.br.args);
                } else if (inst->op == IR_COND_BR) {
                    changed |= demand_edge(f, demanded, inst->u.cond_br.true_target, &inst->u.cond_br.true_args);
                    changed |= demand_edge(f, demanded, inst->u.cond_br.false_target, &inst->u.cond_br.false_args);
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            int32_t mask;

            if (inst->op != IR_AND || inst->result == IR_VAL_NONE || inst->op_count != 2u ||
                value_bits(f, inst->result) == 0xFFFFFFFFu ||
                f->values[inst->ops[0]].type != inst->type ||
                !const_bits(f, inst->ops[1], &mask)) {
                continue;
            }

            if ((demanded[inst->result] & ~(uint32_t)mask & value_bits(f, inst->result)) == 0u) {
                ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                folded = 1;
            }
        }
    }

    free(demanded);
    return folded;
}

void ir_known_optimize(IrFunc *f, const Parser *p)
{
    uint32_t nv;
    uint32_t nb;
    LatVal *vals;
    uint8_t *blk_exec;
    int changed = 1;
    uint32_t iter = 0;
    uint32_t bi;
    uint32_t vi;
    int folded_any = 0;

    if (!f || f->block_count == 0) {
        return;
    }

    if (p && p->no_known_values) {
        return;
    }

    if (drop_undemanded_masks(f)) {
        ir_dce(f);
    }

    ir_func_rebuild_cfg(f);
    nv = f->value_count;
    nb = f->block_count;
    vals = calloc(nv ? nv : 1u, sizeof *vals);
    blk_exec = calloc(nb ? nb : 1u, sizeof *blk_exec);

    if (!vals || !blk_exec) {
        fputs("zicc: out of memory in ir_known_optimize\n", stderr);
        exit(EXIT_FAILURE);
    }

    blk_exec[0] = 1;

    // Guarded ranges walk the dominator tree while the dataflow runs
    ir_func_compute_doms(f);

    // Build compact value -> use-blocks CSR for worklist dataflow
    {
        uint32_t *use_off = calloc(nv + 1u, sizeof *use_off);
        uint32_t *use_cur = calloc(nv ? nv : 1u, sizeof *use_cur);
        uint8_t *blk_dirty = calloc(nb ? nb : 1u, sizeof *blk_dirty);
        uint8_t *guard_dirty = calloc(nb ? nb : 1u, sizeof *guard_dirty);
        uint8_t *val_changed = calloc(nv ? nv : 1u, sizeof *val_changed);
        uint8_t *prev_val_changed = calloc(nv ? nv : 1u, sizeof *prev_val_changed);
        IrBlockId *use_blks = NULL;
        uint32_t total_uses = 0;
        uint32_t max_iters = nb * 4u + 64u;

        if (!use_off || !use_cur || !blk_dirty || !guard_dirty || !val_changed || !prev_val_changed) {
            fputs("zicc: out of memory in ir_known_optimize\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (uint32_t r = 0; r < f->rpo_count; ++r) {
            IrBlockId bid = f->rpo_order[r];
            const IrBlock *b = f->blocks[bid];

            for (const IrInst *inst = b->first; inst; inst = inst->next) {
                for (uint8_t k = 0; k < inst->op_count; ++k) {
                    if (inst->ops[k] < nv) {
                        ++use_off[inst->ops[k] + 1u];
                    }
                }

                if (inst->op == IR_LOAD && inst->op_count >= 1u) {
                    IrValId cur = inst->ops[0];

                    for (int depth = 0; depth < 16 && cur < nv; ++depth) {
                        const IrInst *d = f->values[cur].def_inst;

                        if (!d) {
                            break;
                        }

                        if (d->op == IR_PTR_ADD) {
                            if (d->op_count == 2u && d->ops[1] < nv) {
                                ++use_off[d->ops[1] + 1u];
                            }

                            cur = d->ops[0];
                        } else if (d->op == IR_NEAR_TO_FAR || d->op == IR_FAR_TO_NEAR) {
                            cur = d->ops[0];
                        } else {
                            break;
                        }
                    }
                } else if (inst->op == IR_DIVMOD_REM && inst->op_count >= 1u && inst->ops[0] < nv) {
                    const IrInst *div_inst = f->values[inst->ops[0]].def_inst;

                    if (div_inst) {
                        for (uint8_t k = 0; k < div_inst->op_count; ++k) {
                            if (div_inst->ops[k] < nv) {
                                ++use_off[div_inst->ops[k] + 1u];
                            }
                        }
                    }
                } else if (inst->op == IR_BR) {
                    for (uint32_t a = 0; a < inst->u.br.args.count; ++a) {
                        if (inst->u.br.args.items[a] < nv) {
                            ++use_off[inst->u.br.args.items[a] + 1u];
                        }
                    }
                } else if (inst->op == IR_COND_BR) {
                    const IrInst *test = inst->ops[0] < nv ? f->values[inst->ops[0]].def_inst : NULL;

                    if (test && (test->op == IR_CMP || test->op == IR_BOOL)) {
                        for (uint8_t k = 0; k < test->op_count; ++k) {
                            if (test->ops[k] < nv) {
                                ++use_off[test->ops[k] + 1u];
                            }
                        }
                    }

                    for (uint32_t a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                        if (inst->u.cond_br.true_args.items[a] < nv) {
                            ++use_off[inst->u.cond_br.true_args.items[a] + 1u];
                        }
                    }

                    for (uint32_t a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                        if (inst->u.cond_br.false_args.items[a] < nv) {
                            ++use_off[inst->u.cond_br.false_args.items[a] + 1u];
                        }
                    }
                }
            }
        }

        for (uint32_t v = 0; v < nv; ++v) {
            use_off[v + 1u] += use_off[v];
            use_cur[v] = use_off[v];
        }

        total_uses = use_off[nv];
        use_blks = malloc((total_uses ? total_uses : 1u) * sizeof *use_blks);

        if (!use_blks) {
            fputs("zicc: out of memory in ir_known_optimize\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (uint32_t r = 0; r < f->rpo_count; ++r) {
            IrBlockId bid = f->rpo_order[r];
            const IrBlock *b = f->blocks[bid];

            for (const IrInst *inst = b->first; inst; inst = inst->next) {
                for (uint8_t k = 0; k < inst->op_count; ++k) {
                    if (inst->ops[k] < nv) {
                        use_blks[use_cur[inst->ops[k]]++] = bid;
                    }
                }

                if (inst->op == IR_LOAD && inst->op_count >= 1u) {
                    IrValId cur = inst->ops[0];

                    for (int depth = 0; depth < 16 && cur < nv; ++depth) {
                        const IrInst *d = f->values[cur].def_inst;

                        if (!d) {
                            break;
                        }

                        if (d->op == IR_PTR_ADD) {
                            if (d->op_count == 2u && d->ops[1] < nv) {
                                use_blks[use_cur[d->ops[1]]++] = bid;
                            }

                            cur = d->ops[0];
                        } else if (d->op == IR_NEAR_TO_FAR || d->op == IR_FAR_TO_NEAR) {
                            cur = d->ops[0];
                        } else {
                            break;
                        }
                    }
                } else if (inst->op == IR_DIVMOD_REM && inst->op_count >= 1u && inst->ops[0] < nv) {
                    const IrInst *div_inst = f->values[inst->ops[0]].def_inst;

                    if (div_inst) {
                        for (uint8_t k = 0; k < div_inst->op_count; ++k) {
                            if (div_inst->ops[k] < nv) {
                                use_blks[use_cur[div_inst->ops[k]]++] = bid;
                            }
                        }
                    }
                } else if (inst->op == IR_BR) {
                    for (uint32_t a = 0; a < inst->u.br.args.count; ++a) {
                        if (inst->u.br.args.items[a] < nv) {
                            use_blks[use_cur[inst->u.br.args.items[a]]++] = bid;
                        }
                    }
                } else if (inst->op == IR_COND_BR) {
                    const IrInst *test = inst->ops[0] < nv ? f->values[inst->ops[0]].def_inst : NULL;

                    if (test && (test->op == IR_CMP || test->op == IR_BOOL)) {
                        for (uint8_t k = 0; k < test->op_count; ++k) {
                            if (test->ops[k] < nv) {
                                use_blks[use_cur[test->ops[k]]++] = bid;
                            }
                        }
                    }

                    for (uint32_t a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                        if (inst->u.cond_br.true_args.items[a] < nv) {
                            use_blks[use_cur[inst->u.cond_br.true_args.items[a]]++] = bid;
                        }
                    }

                    for (uint32_t a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                        if (inst->u.cond_br.false_args.items[a] < nv) {
                            use_blks[use_cur[inst->u.cond_br.false_args.items[a]]++] = bid;
                        }
                    }
                }
            }
        }

        free(use_cur);

        if (max_iters > 2048u) {
            max_iters = 2048u;
        }

        blk_dirty[0] = 1;

        while (changed && iter < max_iters) {
            uint32_t r;

            changed = 0;
            ++iter;
            memset(guard_dirty, 0, nb);

            for (r = 0; r < f->rpo_count; ++r) {
                IrBlockId bid = f->rpo_order[r];
                IrBlock *b = f->blocks[bid];
                IrInst *inst;

                if (b->idom != IR_BLOCK_NONE && b->idom != bid && guard_dirty[b->idom]) {
                    guard_dirty[bid] = 1;
                    blk_dirty[bid] = 1;
                }

                if (!blk_exec[bid] || !blk_dirty[bid]) {
                    continue;
                }

                blk_dirty[bid] = 0;

                for (inst = b->first; inst; inst = inst->next) {
                    if (inst->result != IR_VAL_NONE) {
                        int allow_ipa = !(p && p->runtime_objects);
                        LatVal next;

                        // Constant arithmetic can keep the narrower input established by a guard
                        if (inst->op == IR_NEG ||
                            ((inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_MUL ||
                              inst->op == IR_SHL || inst->op == IR_LSHR) && inst->op_count == 2u &&
                             vals[inst->ops[1]].kind == LAT_CONST && inst->ops[0] != inst->ops[1])) {
                            LatVal saved = vals[inst->ops[0]];

                            vals[inst->ops[0]] = guarded_range(f, inst->ops[0], bid, vals);
                            next = eval_inst(f, p, inst, vals, allow_ipa);
                            vals[inst->ops[0]] = saved;
                        } else {
                            next = eval_inst(f, p, inst, vals, allow_ipa);
                        }

                        if (!lat_equal(&vals[inst->result], &next)) {
                            vals[inst->result] = next;
                            changed = 1;
                            val_changed[inst->result] = 1;
                            mark_val_use_blocks_dirty(inst->result, nv, use_off, use_blks, blk_dirty);
                        }
                    }

                    if (inst->op == IR_BR) {
                        IrBlockId dst = inst->u.br.target;

                        if (!blk_exec[dst]) {
                            blk_exec[dst] = 1;
                            blk_dirty[dst] = 1;
                            changed = 1;
                        }

                        record_edge_args(f, bid, dst, &inst->u.br.args, NULL, 0, vals, &changed,
                                         nv, use_off, use_blks, blk_dirty, val_changed);
                    } else if (inst->op == IR_COND_BR) {
                        LatVal cv = vals[inst->ops[0]];
                        int take_t = 1;
                        int take_f = 1;
                        const IrInst *test = inst->ops[0] < nv ? f->values[inst->ops[0]].def_inst : NULL;

                        if (test && (test->op == IR_CMP || test->op == IR_BOOL)) {
                            for (uint8_t k = 0; k < test->op_count; ++k) {
                                if (test->ops[k] < nv &&
                                    (val_changed[test->ops[k]] || prev_val_changed[test->ops[k]])) {
                                    guard_dirty[bid] = 1;
                                    break;
                                }
                            }
                        }

                        if (cv.kind == LAT_UNDEF) {
                            take_t = 0;
                            take_f = 0;
                        } else if (cv.kind == LAT_CONST) {
                            take_t = ((cv.cval & 1ULL) != 0ULL);
                            take_f = !take_t;
                        }

                        if (take_t) {
                            IrBlockId dst = inst->u.cond_br.true_target;

                            if (!blk_exec[dst]) {
                                blk_exec[dst] = 1;
                                blk_dirty[dst] = 1;
                                changed = 1;
                            }

                            record_edge_args(f, bid, dst, &inst->u.cond_br.true_args,
                                             f->values[inst->ops[0]].def_inst, 1, vals, &changed,
                                             nv, use_off, use_blks, blk_dirty, val_changed);
                        }

                        if (take_f) {
                            IrBlockId dst = inst->u.cond_br.false_target;

                            if (!blk_exec[dst]) {
                                blk_exec[dst] = 1;
                                blk_dirty[dst] = 1;
                                changed = 1;
                            }

                            record_edge_args(f, bid, dst, &inst->u.cond_br.false_args,
                                             f->values[inst->ops[0]].def_inst, 0, vals, &changed,
                                             nv, use_off, use_blks, blk_dirty, val_changed);
                        }
                    } else if (inst->op == IR_SWITCH) {
                        LatVal sv = vals[inst->ops[0]];

                        if (sv.kind == LAT_CONST) {
                            IrBlockId dst = inst->u.sw.default_target;
                            IrType type = f->values[inst->ops[0]].type;
                            int64_t cv = ir_type_is_signed(type)
                                ? sign_extend_n(sv.cval, ir_type_bits(type))
                                : (int64_t)sv.cval;

                            for (uint32_t ci = 0; ci < inst->u.sw.case_count; ++ci) {
                                if (inst->u.sw.cases[ci].value == cv) {
                                    dst = inst->u.sw.cases[ci].target;
                                    break;
                                }
                            }

                            if (!blk_exec[dst]) {
                                blk_exec[dst] = 1;
                                blk_dirty[dst] = 1;
                                changed = 1;
                            }
                        } else if (sv.kind != LAT_UNDEF) {
                            IrBlockId def = inst->u.sw.default_target;

                            if (!blk_exec[def]) {
                                blk_exec[def] = 1;
                                blk_dirty[def] = 1;
                                changed = 1;
                            }

                            for (uint32_t ci = 0; ci < inst->u.sw.case_count; ++ci) {
                                IrBlockId dst = inst->u.sw.cases[ci].target;

                                if (!blk_exec[dst]) {
                                    blk_exec[dst] = 1;
                                    blk_dirty[dst] = 1;
                                    changed = 1;
                                }
                            }
                        }
                    }
                }
            }

            {
                uint8_t *tmp = prev_val_changed;

                prev_val_changed = val_changed;
                val_changed = tmp;
                memset(val_changed, 0, nv ? nv : 1u);
            }
        }

        free(use_off);
        free(use_blks);
        free(blk_dirty);
        free(guard_dirty);
        free(val_changed);
        free(prev_val_changed);
    }

    // Never fold or publish facts from an unconverged SCCP table
    if (changed) {
        free(vals);
        free(blk_exec);
        return;
    }

    // Store computed known-bits and range facts on every SSA value
    for (vi = 1; vi < nv; ++vi) {
        IrValue *v = &f->values[vi];

        if (vals[vi].kind == LAT_CONST || vals[vi].kind == LAT_KNOWN) {
            v->known.zero_mask = vals[vi].zero_mask;
            v->known.one_mask = vals[vi].one_mask;
            v->known.umin = (vals[vi].umin > UINT32_MAX) ? 0u : (uint32_t)vals[vi].umin;
            v->known.umax = (vals[vi].umax > UINT32_MAX) ? UINT32_MAX : (uint32_t)vals[vi].umax;

            // Keep signed range sound: never clamp an unsigned value > INT32_MAX to INT32_MAX
            if (vals[vi].smin >= INT32_MIN && vals[vi].smax <= INT32_MAX &&
                (ir_type_is_signed(v->type) || vals[vi].umax <= (uint64_t)INT32_MAX)) {
                v->known.min = (int32_t)vals[vi].smin;
                v->known.max = (int32_t)vals[vi].smax;
                v->known.signed_valid = 1;
            } else {
                v->known.min = INT32_MIN;
                v->known.max = INT32_MAX;
                v->known.signed_valid = 0;
            }

            v->known.valid = 1;
        } else {
            v->known.valid = 0;
            v->known.signed_valid = 0;
        }
    }

    // Pass 1: fold branches, selects, redundant masks, and identity casts (before creating new vals)
    IrGuardIndex guards; // every edit below that rewrites operands marks this stale so it gets rebuilt

    memset(&guards, 0, sizeof guards);
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);
    guard_index_build(&guards, f);

    for (bi = 0; bi < nb; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst;

        if (!blk_exec[bi]) {
            continue;
        }

        // Propagate the condition where every entry must take the same edge
        if (b->last && b->last->op == IR_COND_BR && b->last->ops[0] < nv &&
            vals[b->last->ops[0]].kind != LAT_CONST &&
            f->values[b->last->ops[0]].use_count > 1u) {
            IrValId cond_v = b->last->ops[0];
            IrBlockId targets[2] = {b->last->u.cond_br.true_target, b->last->u.cond_br.false_target};

            for (int ti = 0; ti < 2; ++ti) {
                IrBlockId tgt = targets[ti];
                IrBlockId other = targets[!ti];

                if (tgt < nb && tgt != bi && tgt != other &&
                    (f->blocks[tgt]->pred_count == 1u ||
                     (other < nb && other != bi && !f->blocks[other]->succ_count &&
                      ir_block_dominates(f, bi, tgt)))) {
                    IrValId cval_id = IR_VAL_NONE;

                    for (uint32_t db = 0; db < nb; ++db) {
                        if (db != bi && blk_exec[db] && ir_block_dominates(f, tgt, db)) {
                            int uses_cond = 0;

                            for (const IrInst *si = f->blocks[db]->first; si; si = si->next) {
                                if (ir_inst_uses_value(si, cond_v)) {
                                    uses_cond = 1;
                                    break;
                                }
                            }

                            if (uses_cond) {
                                if (cval_id == IR_VAL_NONE) {
                                    IrInst *ci = ir_inst_create(f, IR_CONST, IR_I1, AS_NONE);

                                    ci->u.imm.u64 = (ti == 0) ? 1ULL : 0ULL;
                                    ir_block_insert_before(f->blocks[tgt], f->blocks[tgt]->first, ci);
                                    f->values[ci->result].def_block = tgt;
                                    cval_id = ci->result;
                                }

                                ir_block_replace_uses(f->blocks[db], cond_v, cval_id);
                                guards.stale = 1;
                                folded_any = 1;
                            }
                        }
                    }
                }
            }
        }

        inst = b->first;

        while (inst) {
            IrInst *next = inst->next;

            if (fold_rom_pointer(f, inst, p) || fold_initialized_near_pointer(f, inst, p, vals, nv)) {
                folded_any = 1;
            }

            // Truncate dead code after calls to external noreturn functions (exit/abort)
            if (inst->op == IR_CALL && inst->u.call.callee_val == IR_VAL_NONE &&
                inst->next && inst->next->op != IR_UNREACHABLE) {
                const char *cname = inst->u.call.callee ? inst->u.call.callee->asm_name
                                                        : inst->u.call.callee_name;

                if (cname && (strcmp(cname, "exit") == 0 || strcmp(cname, "_Exit") == 0 ||
                              strcmp(cname, "abort") == 0 ||
                              strcmp(cname, "__builtin_abort") == 0)) {
                    int defined_in_tu = 0;

                    if (p) {
                        for (const Function *fn = p->functions; fn; fn = fn->next) {
                            if (fn->symbol && strcmp(fn->symbol->asm_name, cname) == 0) {
                                defined_in_tu = 1;
                                break;
                            }
                        }
                    }

                    if (!defined_in_tu) {
                        while (inst->next) {
                            ir_block_remove(b, inst->next);
                        }

                        ir_build_unreachable(f, b);
                        f->cfg_valid = 0;
                        f->dom_valid = 0;
                        folded_any = 1;
                        break;
                    }
                }
            }

            // Drop redundant zero stores to zero-initialized BSS globals in main()'s entry block
            if (bi == 0u && b->pred_count == 0u && inst->op == IR_STORE &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) &&
                f->ast_func && f->ast_func->symbol &&
                strcmp(f->ast_func->symbol->name, "main") == 0 &&
                inst->ops[1] < nv && vals[inst->ops[1]].kind == LAT_CONST &&
                (vals[inst->ops[1]].cval & type_u_mask(f->values[inst->ops[1]].type)) == 0ULL) {
                const Symbol *sym = NULL;
                int64_t off = 0;

                if (resolve_sym_const_addr(f, inst->ops[0], vals, nv, &sym, &off)) {
                    const Symbol *base = sym->storage ? sym->storage : sym;

                    if (base->defined && !base->initializer && !base->relocations &&
                        !base->runtime_ram && !ast_volatile_type(base->type)) {
                        int clean = 1;

                        for (const IrInst *scan = b->first; scan && scan != inst; scan = scan->next) {
                            if (scan->op == IR_CALL || scan->op == IR_MEMCPY || scan->op == IR_MEMSET) {
                                clean = 0;
                                break;
                            }

                            if (scan->op == IR_STORE) {
                                const Symbol *ds = NULL;
                                int64_t doff = 0;

                                if (!resolve_sym_const_addr(f, scan->ops[0], vals, nv, &ds, &doff)) {
                                    const IrInst *dd = f->values[scan->ops[0]].is_param
                                                           ? NULL
                                                           : f->values[scan->ops[0]].def_inst;

                                    if (!dd || dd->op != IR_SLOT_ADDR) {
                                        clean = 0;
                                        break;
                                    }
                                } else {
                                    if (ds->storage) {
                                        ds = ds->storage;
                                    }

                                    if (ds == base) {
                                        clean = 0;
                                        break;
                                    }
                                }
                            }
                        }

                        if (clean) {
                            ir_block_remove(b, inst);
                            folded_any = 1;
                            inst = next;
                            continue;
                        }
                    }
                }
            }

            // Eliminate calls to proven pure no-op or constant-return same-TU callees
            if (p && !p->runtime_objects && inst->op == IR_CALL && inst->u.call.callee &&
                inst->u.call.callee_val == IR_VAL_NONE && inst->u.call.sret_ptr == IR_VAL_NONE) {
                const Function *cf = NULL;

                for (const Function *fn = p->functions; fn; fn = fn->next) {
                    if (fn->symbol == inst->u.call.callee) {
                        cf = fn;
                        break;
                    }
                }

                if (cf && cf->ipa_pure_const == 1u && inst->result == IR_VAL_NONE) {
                    ir_block_remove(b, inst);
                    folded_any = 1;
                    inst = next;
                    continue;
                }

                if (cf && cf->ipa_pure_const == 2u) {
                    if (inst->result != IR_VAL_NONE && ir_type_is_int(inst->type)) {
                        IrInst *ci = ir_inst_create(f, IR_CONST, inst->type, AS_NONE);

                        ci->u.imm.u64 = cf->ipa_const_ret & type_u_mask(inst->type);
                        ir_block_insert_before(b, inst, ci);
                        f->values[ci->result].def_block = bi;
                        ir_func_replace_all_uses(f, inst->result, ci->result);
                        guards.stale = 1;
                        ir_block_remove(b, inst);
                        folded_any = 1;
                        inst = next;
                        continue;
                    } else if (inst->result == IR_VAL_NONE) {
                        ir_block_remove(b, inst);
                        folded_any = 1;
                        inst = next;
                        continue;
                    }
                }
            }

            // Fold constant-condition branch into unconditional IR_BR
            if (inst->op == IR_COND_BR && inst->ops[0] < nv &&
                vals[inst->ops[0]].kind == LAT_CONST) {
                int take_t = ((vals[inst->ops[0]].cval & 1ULL) != 0ULL);
                IrBlockId target = take_t ? inst->u.cond_br.true_target
                                          : inst->u.cond_br.false_target;
                IrValList args = take_t ? inst->u.cond_br.true_args
                                        : inst->u.cond_br.false_args;

                inst->op = IR_BR;
                inst->op_count = 0;
                inst->u.br.target = target;
                inst->u.br.args = args;
                f->cfg_valid = 0;
                f->dom_valid = 0;
                folded_any = 1;
                inst = next;
                continue;
            }

            // Eliminate redundant IR_AND when all masked-off bits are already known zero
            if (inst->op == IR_AND && ir_type_bits(inst->type) <= 32u &&
                inst->ops[0] < nv && inst->ops[1] < nv &&
                vals[inst->ops[1]].kind == LAT_CONST) {
                uint32_t m32 = type_mask32(inst->type);
                uint32_t keep = (uint32_t)vals[inst->ops[1]].cval & m32;

                if ((vals[inst->ops[0]].zero_mask | keep) == 0xFFFFFFFFu) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    guards.stale = 1;
                    folded_any = 1;
                    inst = next;
                    continue;
                }
            }

            // Eliminate redundant IR_OR when all OR'd bits are already known one
            if (inst->op == IR_OR && ir_type_bits(inst->type) <= 32u &&
                inst->ops[0] < nv && inst->ops[1] < nv &&
                vals[inst->ops[1]].kind == LAT_CONST) {
                uint32_t set_bits = (uint32_t)vals[inst->ops[1]].cval & type_mask32(inst->type);

                if ((vals[inst->ops[0]].one_mask & set_bits) == set_bits) {
                    ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                    guards.stale = 1;
                    folded_any = 1;
                    inst = next;
                    continue;
                }
            }

            // Simplify IR_SELECT with known constant condition
            if (inst->op == IR_SELECT && inst->ops[0] < nv &&
                vals[inst->ops[0]].kind == LAT_CONST) {
                IrValId chosen = (vals[inst->ops[0]].cval & 1ULL) ? inst->ops[1] : inst->ops[2];

                ir_func_replace_all_uses(f, inst->result, chosen);
                guards.stale = 1;
                folded_any = 1;
                inst = next;
                continue;
            }

            // Strengthen signed div/mod/ashr/cmp to unsigned when operands are proven non-negative
            if ((inst->op == IR_SDIV || inst->op == IR_SMOD) &&
                inst->ops[0] < nv && inst->ops[1] < nv &&
                is_known_nonneg(inst->type, &vals[inst->ops[0]]) &&
                is_known_nonneg(inst->type, &vals[inst->ops[1]])) {
                inst->op = (inst->op == IR_SDIV) ? IR_UDIV : IR_UMOD;
                folded_any = 1;
            } else if (inst->op == IR_SEXT && inst->ops[0] < nv &&
                       is_known_nonneg(f->values[inst->ops[0]].type, &vals[inst->ops[0]])) {
                inst->op = IR_ZEXT;
                folded_any = 1;
            } else if (inst->op == IR_ASHR && inst->ops[0] < nv &&
                       is_known_nonneg(inst->type, &vals[inst->ops[0]])) {
                inst->op = IR_LSHR;
                folded_any = 1;
            } else if (inst->op == IR_CMP && inst->ops[0] < nv && inst->ops[1] < nv &&
                       ir_type_is_int(f->values[inst->ops[0]].type) &&
                       nonneg_where_used(f, &guards, inst->ops[0], inst->block_id, vals) &&
                       nonneg_where_used(f, &guards, inst->ops[1], inst->block_id, vals)) {
                if (inst->u.cmp.pred == IR_CMP_SLT) {
                    inst->u.cmp.pred = IR_CMP_ULT;
                    folded_any = 1;
                } else if (inst->u.cmp.pred == IR_CMP_SLE) {
                    inst->u.cmp.pred = IR_CMP_ULE;
                    folded_any = 1;
                } else if (inst->u.cmp.pred == IR_CMP_SGT) {
                    inst->u.cmp.pred = IR_CMP_UGT;
                    folded_any = 1;
                } else if (inst->u.cmp.pred == IR_CMP_SGE) {
                    inst->u.cmp.pred = IR_CMP_UGE;
                    folded_any = 1;
                }
            }

            // Simplify IR_ZEXT/IR_SEXT when source and dest have same type
            if ((inst->op == IR_ZEXT || inst->op == IR_SEXT) &&
                f->values[inst->ops[0]].type == inst->type) {
                ir_func_replace_all_uses(f, inst->result, inst->ops[0]);
                guards.stale = 1;
                folded_any = 1;
                inst = next;
                continue;
            }

            // Subtracting from an all-ones mask that covers every possible bit never borrows
            if (inst->op == IR_SUB && ir_type_is_int(inst->type) && ir_type_bits(inst->type) <= 32u &&
                inst->ops[0] < nv && inst->ops[1] < nv &&
                vals[inst->ops[0]].kind == LAT_CONST && vals[inst->ops[1]].kind != LAT_UNDEF) {
                uint32_t m32 = type_mask32(inst->type);
                uint32_t constant = (uint32_t)vals[inst->ops[0]].cval & m32;
                uint32_t possible = (~vals[inst->ops[1]].zero_mask) & m32;

                if ((possible & ~constant) == 0u) {
                    IrValId lhs = inst->ops[0];

                    inst->op = IR_XOR;
                    inst->ops[0] = inst->ops[1];
                    inst->ops[1] = lhs;
                    guards.stale = 1;
                    folded_any = 1;
                }
            }

            // Widening back a value that the truncate never cut gives the original value
            if (inst->op == IR_ZEXT && inst->ops[0] < nv) {
                const IrInst *narrow = f->values[inst->ops[0]].def_inst;

                if (narrow && narrow->op == IR_TRUNC && narrow->ops[0] < nv &&
                    ir_type_bits(f->values[narrow->ops[0]].type) == ir_type_bits(inst->type) &&
                    ir_type_is_int(f->values[narrow->ops[0]].type) &&
                    ir_type_is_int(inst->type) && ir_type_bits(inst->type) <= 32u &&
                    vals[narrow->ops[0]].kind != LAT_UNDEF &&
                    vals[narrow->ops[0]].umax <= type_u_mask(narrow->type)) {
                    // A signedness change of the same width stays a plain copy
                    if (f->values[narrow->ops[0]].type == inst->type) {
                        ir_func_replace_all_uses(f, inst->result, narrow->ops[0]);
                        guards.stale = 1;
                        folded_any = 1;
                        inst = next;
                        continue;
                    }

                    inst->ops[0] = narrow->ops[0];
                    guards.stale = 1;
                    folded_any = 1;
                }
            }

            // Compare the wide value when truncating it to the compared width cuts nothing
            if (inst->op == IR_CMP && inst->ops[0] < nv && inst->ops[1] < nv &&
                (inst->u.cmp.pred == IR_CMP_EQ || inst->u.cmp.pred == IR_CMP_NE ||
                 inst->u.cmp.pred == IR_CMP_ULT || inst->u.cmp.pred == IR_CMP_ULE ||
                 inst->u.cmp.pred == IR_CMP_UGT || inst->u.cmp.pred == IR_CMP_UGE)) {
                const IrInst *narrow = f->values[inst->ops[0]].def_inst;
                IrValId wide = narrow && narrow->op == IR_TRUNC ? narrow->ops[0] : IR_VAL_NONE;

                if (wide != IR_VAL_NONE && wide < nv && vals[wide].kind != LAT_UNDEF &&
                    ir_type_is_int(f->values[wide].type) && ir_type_bits(f->values[wide].type) <= 32u &&
                    vals[wide].umax <= type_u_mask(narrow->type) &&
                    vals[inst->ops[1]].kind == LAT_CONST) {
                    IrInst *constant = ir_inst_create(f, IR_CONST, f->values[wide].type, AS_NONE);

                    constant->u.imm.u64 = vals[inst->ops[1]].cval & type_u_mask(narrow->type);
                    ir_block_insert_before(b, inst, constant);
                    f->values[constant->result].def_block = bi;
                    inst->ops[0] = wide;
                    inst->ops[1] = constant->result;
                    guards.stale = 1;
                    folded_any = 1;
                }
            }

            inst = next;
        }
    }

    guard_index_free(&guards);

    // Pass 2: materialize remaining pure constant-folded instructions as IR_CONST
    {
        IrValId *remap = malloc((nv ? nv : 1u) * sizeof *remap);
        int any_remapped = 0;

        if (!remap) {
            fputs("zicc: out of memory in ir_known_optimize\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (vi = 0; vi < nv; ++vi) {
            remap[vi] = vi;
        }

        for (bi = 0; bi < nb; ++bi) {
            IrBlock *b = f->blocks[bi];
            IrInst *inst;

            if (!blk_exec[bi]) {
                continue;
            }

            // Distinct predecessors can compute the same constant without sharing an SSA definition
            for (vi = 0; vi < b->param_count; ++vi) {
                IrValId param = b->params[vi];
                IrType type = f->values[param].type;

                if (vals[param].kind == LAT_CONST && (ir_type_is_int(type) || type == IR_F32)) {
                    IrInst *constant = ir_inst_create(f, IR_CONST, type, AS_NONE);

                    constant->u.imm.u64 = vals[param].cval;
                    ir_block_insert_before(b, b->first, constant);
                    f->values[constant->result].def_block = b->id;
                    f->values[constant->result].known = f->values[param].known;
                    remap[param] = constant->result;
                    any_remapped = 1;
                    folded_any = 1;
                }
            }

            inst = b->first;

            while (inst) {
                IrInst *next = inst->next;

                if (inst->result != IR_VAL_NONE && inst->result < nv &&
                    inst->op != IR_CONST && inst->op != IR_PARAM &&
                    !ir_op_has_side_effect(inst->op) &&
                    !(inst->op == IR_LOAD && (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) &&
                    (ir_type_is_int(inst->type) || inst->type == IR_F32) &&
                    vals[inst->result].kind == LAT_CONST) {
                    // Keep a div alive if its paired IR_DIVMOD_REM is not also constant-folded
                    if ((inst->op == IR_UDIV || inst->op == IR_SDIV) &&
                        inst->next && inst->next->op == IR_DIVMOD_REM &&
                        inst->next->ops[0] == inst->result &&
                        (inst->next->result >= nv || vals[inst->next->result].kind != LAT_CONST)) {
                        inst = next;
                        continue;
                    }

                    {
                        IrInst *c = ir_inst_create(f, IR_CONST, inst->type, AS_NONE);

                        c->u.imm.u64 = vals[inst->result].cval;
                        ir_block_insert_before(b, inst, c);
                        f->values[c->result].def_block = b->id;
                        f->values[c->result].known = f->values[inst->result].known;
                        remap[inst->result] = c->result;
                        any_remapped = 1;
                        folded_any = 1;
                    }
                }

                inst = next;
            }
        }

        if (any_remapped) {
            ir_func_apply_remap(f, remap, nv);
        }

        free(remap);
    }

    free(vals);
    free(blk_exec);

    if (folded_any) {
        ir_dce(f);
    }
}

// Track (base_val, byte_offset) for unmodified field loads in inert-path analysis
typedef struct {
    uint8_t valid;
    IrValId base;
    int32_t offset;
} FieldOrigin;

static int ptr_to_field_origin(const IrFunc *f, IrValId ptr, FieldOrigin *out)
{
    int64_t off = 0;
    IrValId cur = ptr;
    int steps = 0;

    while (cur != IR_VAL_NONE && cur < f->value_count && steps < 8) {
        const IrValue *v = &f->values[cur];

        ++steps;

        if (!v->is_param && v->def_inst && v->def_inst->op == IR_PTR_ADD &&
            v->def_inst->op_count == 1u) {
            off += (int64_t)v->def_inst->u.ptr_add.imm_offset;
            cur = v->def_inst->ops[0];
            continue;
        }

        if (!v->is_param && v->def_inst &&
            (v->def_inst->op == IR_NEAR_TO_FAR || v->def_inst->op == IR_FAR_TO_NEAR)) {
            cur = v->def_inst->ops[0];
            continue;
        }

        if (off >= -32768 && off <= 32767) {
            out->valid = 1;
            out->base = cur;
            out->offset = (int32_t)off;
            return 1;
        }

        return 0;
    }

    return 0;
}

static const Symbol *find_func_symbol_by_name(const Parser *p, const char *name)
{
    const Function *fn;

    if (!p || !name) {
        return NULL;
    }

    for (fn = p->functions; fn; fn = fn->next) {
        if (fn->symbol && fn->symbol->asm_name && !strcmp(fn->symbol->asm_name, name)) {
            return fn->symbol;
        }
    }

    return NULL;
}

static int try_prove_inert_path(const IrFunc *f, const Parser *p,
                                const IrValId *zero_vals, uint32_t zero_count,
                                const Symbol *mask_sym, int64_t mask_off, uint16_t mask_bits,
                                int *out_has_ret_val, uint64_t *out_ret_val)
{
    uint32_t nv = f->value_count;
    uint32_t nb = f->block_count;
    LatVal *vals;
    FieldOrigin *origins;
    uint8_t *blk_exec;
    uint32_t bi;
    uint32_t i;
    int changed = 1;
    uint32_t iter = 0;
    int saw_ret = 0;
    int has_ret_val = 0;
    uint64_t ret_val = 0;
    int ok = 1;

    vals = calloc(nv ? nv : 1u, sizeof *vals);
    origins = calloc(nv ? nv : 1u, sizeof *origins);
    blk_exec = calloc(nb ? nb : 1u, sizeof *blk_exec);

    if (!vals || !origins || !blk_exec) {
        free(vals);
        free(origins);
        free(blk_exec);
        return 0;
    }

    blk_exec[0] = 1;

    while (changed && iter < 48u) {
        uint32_t r;

        changed = 0;
        ++iter;

        for (r = 0; r < f->rpo_count; ++r) {
            IrBlockId bid = f->rpo_order[r];
            const IrBlock *b = f->blocks[bid];
            const IrInst *inst;

            if (!blk_exec[bid]) {
                continue;
            }

            for (inst = b->first; inst; inst = inst->next) {
                if (inst->result != IR_VAL_NONE) {
                    LatVal next;
                    int forced = 0;

                    for (i = 0; i < zero_count; ++i) {
                        if (inst->result == zero_vals[i]) {
                            next = lat_const(inst->type, 0ULL);
                            forced = 1;
                            break;
                        }
                    }

                    if (!forced && mask_sym && inst->op == IR_LOAD &&
                        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0 &&
                        ir_type_bytes(inst->type) == 2u) {
                        const Symbol *lsym = NULL;
                        int64_t loff = 0;

                        if (resolve_sym_const_addr(f, inst->ops[0], vals, nv, &lsym, &loff) &&
                            lsym == mask_sym && loff == mask_off) {
                            next = lat_full_type(inst->type);
                            next.zero_mask |= mask_bits;
                            forced = 1;
                        }
                    }

                    if (!forced) {
                        int allow_ipa = !(p && p->runtime_objects);

                        next = eval_inst(f, p, inst, vals, allow_ipa);
                    }

                    if (!lat_equal(&vals[inst->result], &next)) {
                        vals[inst->result] = next;
                        changed = 1;
                    }

                    // Propagate field load provenance through identity arithmetic (e.g. o->x + 0)
                    if (inst->op == IR_LOAD &&
                        (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0) {
                        FieldOrigin fo = {0};

                        if (ptr_to_field_origin(f, inst->ops[0], &fo)) {
                            origins[inst->result] = fo;
                        }
                    } else if ((inst->op == IR_ADD || inst->op == IR_SUB || inst->op == IR_OR) &&
                               inst->op_count == 2u) {
                        if (vals[inst->ops[1]].kind == LAT_CONST && vals[inst->ops[1]].cval == 0 &&
                            origins[inst->ops[0]].valid) {
                            origins[inst->result] = origins[inst->ops[0]];
                        } else if (inst->op != IR_SUB && vals[inst->ops[0]].kind == LAT_CONST &&
                                   vals[inst->ops[0]].cval == 0 && origins[inst->ops[1]].valid) {
                            origins[inst->result] = origins[inst->ops[1]];
                        }
                    } else if ((inst->op == IR_ZEXT || inst->op == IR_SEXT || inst->op == IR_TRUNC) &&
                               inst->op_count == 1u &&
                               ir_type_bytes(inst->type) == ir_type_bytes(f->values[inst->ops[0]].type) &&
                               origins[inst->ops[0]].valid) {
                        origins[inst->result] = origins[inst->ops[0]];
                    }
                }

                if (inst->op == IR_BR) {
                    IrBlockId dst = inst->u.br.target;

                    if (!blk_exec[dst]) {
                        blk_exec[dst] = 1;
                        changed = 1;
                    }

                    record_edge_args(f, bid, dst, &inst->u.br.args, NULL, 0, vals, &changed,
                                     0u, NULL, NULL, NULL, NULL);

                    for (i = 0; i < f->blocks[dst]->param_count && i < inst->u.br.args.count; ++i) {
                        IrValId pv = f->blocks[dst]->params[i];
                        IrValId av = inst->u.br.args.items[i];

                        if (!origins[pv].valid && origins[av].valid) {
                            origins[pv] = origins[av];
                        }
                    }
                } else if (inst->op == IR_COND_BR) {
                    LatVal cv = vals[inst->ops[0]];
                    int take_t = 1;
                    int take_f = 1;

                    if (cv.kind == LAT_UNDEF) {
                        take_t = 0;
                        take_f = 0;
                    } else if (cv.kind == LAT_CONST) {
                        take_t = ((cv.cval & 1ULL) != 0ULL);
                        take_f = !take_t;
                    }

                    if (take_t) {
                        IrBlockId dst = inst->u.cond_br.true_target;

                        if (!blk_exec[dst]) {
                            blk_exec[dst] = 1;
                            changed = 1;
                        }

                        record_edge_args(f, bid, dst, &inst->u.cond_br.true_args,
                                         f->values[inst->ops[0]].def_inst, 1, vals, &changed,
                                         0u, NULL, NULL, NULL, NULL);

                        for (i = 0; i < f->blocks[dst]->param_count &&
                                    i < inst->u.cond_br.true_args.count; ++i) {
                            IrValId pv = f->blocks[dst]->params[i];
                            IrValId av = inst->u.cond_br.true_args.items[i];

                            if (!origins[pv].valid && origins[av].valid) {
                                origins[pv] = origins[av];
                            }
                        }
                    }

                    if (take_f) {
                        IrBlockId dst = inst->u.cond_br.false_target;

                        if (!blk_exec[dst]) {
                            blk_exec[dst] = 1;
                            changed = 1;
                        }

                        record_edge_args(f, bid, dst, &inst->u.cond_br.false_args,
                                         f->values[inst->ops[0]].def_inst, 0, vals, &changed,
                                         0u, NULL, NULL, NULL, NULL);

                        for (i = 0; i < f->blocks[dst]->param_count &&
                                    i < inst->u.cond_br.false_args.count; ++i) {
                            IrValId pv = f->blocks[dst]->params[i];
                            IrValId av = inst->u.cond_br.false_args.items[i];

                            if (!origins[pv].valid && origins[av].valid) {
                                origins[pv] = origins[av];
                            }
                        }
                    }
                }
            }
        }
    }

    // Verify every reachable block performs zero observable side effects and returns one constant
    for (bi = 0; bi < nb && ok; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;

        if (!blk_exec[bi]) {
            continue;
        }

        // Reject loops on the assumed early-exit path (guarantee termination)
        if (b->loop_depth > 0) {
            ok = 0;
            break;
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_ASM || inst->op == IR_MEMCPY || inst->op == IR_MEMSET ||
                inst->op == IR_SWITCH) {
                ok = 0;
                break;
            }

            if ((inst->op == IR_LOAD && (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) ||
                (inst->op == IR_SLOT_LOAD && (inst->u.slot.mem_flags & IR_MEM_VOLATILE)) ||
                (inst->op == IR_SLOT_STORE && (inst->u.slot.mem_flags & IR_MEM_VOLATILE))) {
                ok = 0;
                break;
            }

            if (inst->op == IR_STORE) {
                FieldOrigin dst_fo = {0};
                FieldOrigin src_fo;

                if (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) {
                    ok = 0;
                    break;
                }

                if (!ptr_to_field_origin(f, inst->ops[0], &dst_fo)) {
                    ok = 0;
                    break;
                }

                src_fo = origins[inst->ops[1]];

                if (!src_fo.valid || src_fo.base != dst_fo.base || src_fo.offset != dst_fo.offset) {
                    ok = 0;
                    break;
                }
            } else if (inst->op == IR_CALL) {
                const Symbol *csym;

                if (inst->u.call.callee_val != IR_VAL_NONE || inst->u.call.has_sret ||
                    inst->u.call.args.count < 3u ||
                    (inst->result != IR_VAL_NONE && f->values[inst->result].use_count > 0u)) {
                    ok = 0;
                    break;
                }

                csym = find_func_symbol_by_name(p, inst->u.call.callee_name);

                if (!csym || !csym->zero_arguments_inert) {
                    ok = 0;
                    break;
                }

                if (vals[inst->u.call.args.items[1]].kind != LAT_CONST ||
                    vals[inst->u.call.args.items[1]].cval != 0ULL ||
                    vals[inst->u.call.args.items[2]].kind != LAT_CONST ||
                    vals[inst->u.call.args.items[2]].cval != 0ULL) {
                    ok = 0;
                    break;
                }
            } else if (inst->op == IR_RET) {
                if (inst->op_count == 0) {
                    if (saw_ret && has_ret_val) {
                        ok = 0;
                        break;
                    }

                    saw_ret = 1;
                    has_ret_val = 0;
                } else {
                    LatVal rv = vals[inst->ops[0]];

                    if (rv.kind != LAT_CONST) {
                        ok = 0;
                        break;
                    }

                    if (!saw_ret) {
                        saw_ret = 1;
                        has_ret_val = 1;
                        ret_val = rv.cval;
                    } else if (!has_ret_val || ret_val != rv.cval) {
                        ok = 0;
                        break;
                    }
                }
            }
        }
    }

    free(vals);
    free(origins);
    free(blk_exec);

    if (!ok || !saw_ret) {
        return 0;
    }

    *out_has_ret_val = has_ret_val;
    *out_ret_val = ret_val;
    return 1;
}

static IrBlock *split_entry_after_params(IrFunc *f)
{
    IrBlock *entry = f->blocks[0];
    IrBlock *body = ir_func_add_block(f, "guard_body");
    IrInst *inst = entry->first;

    while (inst) {
        IrInst *next = inst->next;

        if (inst->op != IR_PARAM) {
            ir_block_remove(entry, inst);
            ir_block_append(body, inst);

            if (inst->result != IR_VAL_NONE) {
                f->values[inst->result].def_block = body->id;
            }
        }

        inst = next;
    }

    return body;
}

void ir_early_exit_optimize(IrFunc *f, const Parser *p)
{
    uint32_t bi;
    uint32_t total_insts = 0;
    IrValId params[3] = {IR_VAL_NONE, IR_VAL_NONE, IR_VAL_NONE};
    IrInst *inst;

    if (!f || !p || !f->symbol || f->is_interrupt || f->symbol->variadic ||
        f->block_count < 2u || p->no_body_optimizations || p->no_strength_reduction) {
        return;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        total_insts += f->blocks[bi]->inst_count;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst->op == IR_INLINE_MARK) {
                return;
            }
        }
    }

    if (total_insts < 10u) {
        return;
    }

    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    for (inst = f->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == IR_PARAM && inst->u.param.index > 0u && inst->u.param.index < 3u) {
            params[inst->u.param.index] = inst->result;
        }
    }

    // 1. Zero-argument inert proof (e.g. obj_move(o, dx, dy, ...) when dx == 0 && dy == 0)
    // The first parameter can be a fixed object after private argument propagation
    if (f->ret_type == IR_VOID && params[1] && params[2] && f->symbol->param_count > 0 &&
        f->symbol->params[0].pointers && !ast_far_pointer(f->symbol->params[0]) &&
        ir_type_is_int(f->values[params[1]].type) && ir_type_bytes(f->values[params[1]].type) == 2u &&
        ir_type_is_int(f->values[params[2]].type) && ir_type_bytes(f->values[params[2]].type) == 2u) {
        IrValId zeros[2];
        int has_rv = 0;
        uint64_t rv = 0;

        zeros[0] = params[1];
        zeros[1] = params[2];

        if (try_prove_inert_path(f, p, zeros, 2u, NULL, 0, 0, &has_rv, &rv) && !has_rv) {
            IrBlock *entry = f->blocks[0];
            IrBlock *body = split_entry_after_params(f);
            IrBlock *chk2 = ir_func_add_block(f, "guard_p2");
            IrBlock *early = ir_func_add_block(f, "guard_ret");
            IrInst *z1 = ir_build_const(f, entry, f->values[params[1]].type, 0ULL);
            IrInst *c1 = ir_build_cmp(f, entry, IR_CMP_EQ, params[1], z1->result);
            IrInst *br1 = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
            IrInst *z2 = ir_build_const(f, chk2, f->values[params[2]].type, 0ULL);
            IrInst *c2 = ir_build_cmp(f, chk2, IR_CMP_EQ, params[2], z2->result);
            IrInst *br2 = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
            IrInst *ret = ir_inst_create(f, IR_RET, IR_VOID, AS_NONE);

            f->symbol->zero_arguments_inert = 1;

            br1->ops[0] = c1->result;
            br1->op_count = 1u;
            br1->u.cond_br.true_target = chk2->id;
            br1->u.cond_br.false_target = body->id;
            ir_block_append(entry, br1);

            br2->ops[0] = c2->result;
            br2->op_count = 1u;
            br2->u.cond_br.true_target = early->id;
            br2->u.cond_br.false_target = body->id;
            ir_block_append(chk2, br2);

            ir_block_append(early, ret);
            ir_func_rebuild_cfg(f);
            return;
        }
    }

    // 2. Masked static/DP input inert proof (e.g. func_player_move when (s_input[0] & 0x0F00) == 0)
    if (ir_type_is_int(f->ret_type) && ir_type_bytes(f->ret_type) <= 2u) {
        const Symbol *mask_sym = NULL;
        int64_t mask_off = 0;
        IrAddrSpace mask_as = AS_NEAR;
        uint16_t mask_bits = 0;

        for (bi = 0; bi < f->block_count; ++bi) {
            for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
                if (inst->op == IR_AND && ir_type_bytes(inst->type) == 2u &&
                    !f->values[inst->ops[1]].is_param && f->values[inst->ops[1]].def_inst &&
                    f->values[inst->ops[1]].def_inst->op == IR_CONST) {
                    uint64_t bits = f->values[inst->ops[1]].def_inst->u.imm.u64 & 0xFFFFULL;
                    uint32_t shift = 0;
                    IrValId src = inst->ops[0];
                    const IrValue *sv = &f->values[src];

                    if (bits == 0ULL) {
                        continue;
                    }

                    if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_LSHR &&
                        !f->values[sv->def_inst->ops[1]].is_param &&
                        f->values[sv->def_inst->ops[1]].def_inst &&
                        f->values[sv->def_inst->ops[1]].def_inst->op == IR_CONST) {
                        uint64_t sc = f->values[sv->def_inst->ops[1]].def_inst->u.imm.u64;

                        if (sc < 16ULL) {
                            shift = (uint32_t)sc;
                            src = sv->def_inst->ops[0];
                            sv = &f->values[src];
                        }
                    }

                    if (!sv->is_param && sv->def_inst && sv->def_inst->op == IR_LOAD &&
                        (sv->def_inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) == 0 &&
                        ir_type_bytes(sv->def_inst->type) == 2u) {
                        const IrValue *pv = &f->values[sv->def_inst->ops[0]];

                        if (!pv->is_param && pv->def_inst && pv->def_inst->op == IR_SYM_ADDR &&
                            pv->def_inst->u.sym.sym && !pv->def_inst->u.sym.sym->owner &&
                            !pv->def_inst->u.sym.sym->type.banked &&
                            !ast_object_volatile(pv->def_inst->u.sym.sym->type)) {
                            const Symbol *s = pv->def_inst->u.sym.sym;
                            int64_t off = pv->def_inst->u.sym.offset;

                            if (!mask_sym) {
                                mask_sym = s;
                                mask_off = off;
                                mask_as = pv->def_inst->addr_space;
                            }

                            if (s == mask_sym && off == mask_off && bits <= (0xFFFFULL >> shift)) {
                                mask_bits |= (uint16_t)(bits << shift);
                            }
                        }
                    }
                }
            }
        }

        if (mask_sym && mask_bits != 0u) {
            int has_rv = 0;
            uint64_t rv = 0;

            if (try_prove_inert_path(f, p, NULL, 0, mask_sym, mask_off, mask_bits,
                                     &has_rv, &rv) && has_rv) {
                IrBlock *entry = f->blocks[0];
                IrBlock *body = split_entry_after_params(f);
                IrBlock *early = ir_func_add_block(f, "guard_ret");
                IrInst *sym = ir_inst_create(f, IR_SYM_ADDR, IR_PTR16, mask_as);
                IrInst *ld;
                IrInst *mc;
                IrInst *and_i;
                IrInst *zc;
                IrInst *cmp;
                IrInst *br;
                IrInst *rc;
                IrInst *ret;

                sym->u.sym.sym = (Symbol *)mask_sym;
                sym->u.sym.name = mask_sym->asm_name;
                sym->u.sym.offset = (int32_t)mask_off;
                sym->u.sym.fixed_bank = -1;
                ir_block_append(entry, sym);
                f->values[sym->result].def_block = entry->id;

                ld = ir_build_load(f, entry, IR_U16, AS_NONE, sym->result, mask_as, IR_MEM_NONE, 2u);
                mc = ir_build_const(f, entry, IR_U16, (uint64_t)mask_bits);
                and_i = ir_build_binary(f, entry, IR_AND, IR_U16, ld->result, mc->result);
                zc = ir_build_const(f, entry, IR_U16, 0ULL);
                cmp = ir_build_cmp(f, entry, IR_CMP_EQ, and_i->result, zc->result);
                br = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
                br->ops[0] = cmp->result;
                br->op_count = 1u;
                br->u.cond_br.true_target = early->id;
                br->u.cond_br.false_target = body->id;
                ir_block_append(entry, br);

                rc = ir_build_const(f, early, f->ret_type, rv);
                ret = ir_inst_create(f, IR_RET, IR_VOID, AS_NONE);
                ret->ops[0] = rc->result;
                ret->op_count = 1u;
                ir_block_append(early, ret);

                ir_func_rebuild_cfg(f);
            }
        }
    }
}
