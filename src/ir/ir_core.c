// Core ZIR memory pool, constructors, CFG builder, and dominator tree

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

enum { IR_SLAB_DEFAULT_SIZE = 16384 };

static void *xcalloc(size_t count, size_t size)
{
    void *ptr = calloc(count, size);

    if (!ptr) {
        fputs("zicc: out of memory in IR pool\n", stderr);
        exit(EXIT_FAILURE);
    }

    return ptr;
}

void ir_pool_init(IrPool *pool)
{
    pool->head = NULL;
    pool->total_allocated = 0;
}

void *ir_pool_alloc(IrPool *pool, size_t size, size_t align)
{
    size_t mask;
    size_t aligned;
    IrSlab *slab;
    void *result;

    if (align < 8) {
        align = 8;
    }

    mask = align - 1;
    slab = pool->head;

    if (slab) {
        aligned = (slab->used + mask) & ~mask;

        if (aligned + size <= slab->capacity) {
            // Slabs start zeroed and used only moves forward
            result = slab->data + aligned;
            slab->used = aligned + size;
            pool->total_allocated += size;
            return result;
        }
    }

    {
        size_t cap = IR_SLAB_DEFAULT_SIZE;

        if (size + align > cap) {
            cap = size + align;
        }

        slab = xcalloc(1, sizeof *slab + cap);
        slab->next = pool->head;
        slab->capacity = cap;
        slab->used = size;
        pool->head = slab;
        pool->total_allocated += size;
        return slab->data;
    }
}

char *ir_pool_strdup(IrPool *pool, const char *text)
{
    size_t len;
    char *copy;

    if (!text) {
        return NULL;
    }

    len = strlen(text);
    copy = ir_pool_alloc(pool, len + 1, 1);
    memcpy(copy, text, len + 1);
    return copy;
}

void ir_pool_free(IrPool *pool)
{
    IrSlab *slab = pool->head;

    while (slab) {
        IrSlab *next = slab->next;

        free(slab);
        slab = next;
    }

    pool->head = NULL;
    pool->total_allocated = 0;
}

int ir_type_is_int(IrType t)
{
    return t >= IR_I1 && t <= IR_U64;
}

int ir_type_is_signed(IrType t)
{
    return t == IR_I8 || t == IR_I16 || t == IR_I32 || t == IR_I64;
}

int ir_type_is_float(IrType t)
{
    return t == IR_F32 || t == IR_F64;
}

int ir_type_is_ptr(IrType t)
{
    return t == IR_PTR16 || t == IR_PTR24;
}

uint32_t ir_type_bytes(IrType t)
{
    switch (t) {
    case IR_VOID:
        return 0;
    case IR_I1:
    case IR_I8:
    case IR_U8:
        return 1;
    case IR_I16:
    case IR_U16:
    case IR_PTR16:
        return 2;
    case IR_I32:
    case IR_U32:
    case IR_F32:
    case IR_PTR24:
        return 4;
    case IR_I64:
    case IR_U64:
    case IR_F64:
        return 8;
    default:
        return 0;
    }
}

uint32_t ir_type_bits(IrType t)
{
    if (t == IR_I1) {
        return 1;
    }

    if (t == IR_PTR24) {
        return 24;
    }

    return ir_type_bytes(t) * 8u;
}

int ir_op_is_terminator(IrOp op)
{
    return op == IR_BR || op == IR_COND_BR || op == IR_SWITCH ||
           op == IR_RET || op == IR_UNREACHABLE;
}

int ir_op_has_side_effect(IrOp op)
{
    switch (op) {
    case IR_STORE:
    case IR_SLOT_STORE:
    case IR_MEMCPY:
    case IR_MEMSET:
    case IR_BYTE_SUM:
    case IR_ADJACENT_BYTE_PASS:
    case IR_BITFIELD_SET:
    case IR_CALL:
    case IR_VA_START:
    case IR_INLINE_ASM:
    case IR_INLINE_MARK:
    case IR_BR:
    case IR_COND_BR:
    case IR_SWITCH:
    case IR_RET:
    case IR_UNREACHABLE:
        return 1;
    default:
        return 0;
    }
}

const char *ir_type_name(IrType t)
{
    switch (t) {
    case IR_VOID:
        return "void";
    case IR_I1:
        return "i1";
    case IR_I8:
        return "i8";
    case IR_U8:
        return "u8";
    case IR_I16:
        return "i16";
    case IR_U16:
        return "u16";
    case IR_I32:
        return "i32";
    case IR_U32:
        return "u32";
    case IR_I64:
        return "i64";
    case IR_U64:
        return "u64";
    case IR_F32:
        return "f32";
    case IR_F64:
        return "f64";
    case IR_PTR16:
        return "ptr16";
    case IR_PTR24:
        return "ptr24";
    default:
        return "?type";
    }
}

const char *ir_addr_space_name(IrAddrSpace as)
{
    switch (as) {
    case AS_NONE:
        return "";
    case AS_DP:
        return "dp";
    case AS_STACK:
        return "stack";
    case AS_NEAR:
        return "near";
    case AS_LORAM:
        return "loram";
    case AS_FAR:
        return "far";
    case AS_ROM:
        return "rom";
    case AS_HIRAM:
        return "hiram";
    case AS_XBANK:
        return "xbank";
    case AS_SRAM:
        return "sram";
    case AS_MMIO:
        return "mmio";
    default:
        return "?as";
    }
}

const char *ir_op_name(IrOp op)
{
    switch (op) {
    case IR_NOP:
        return "nop";
    case IR_PARAM:
        return "param";
    case IR_CONST:
        return "const";
    case IR_UNDEF:
        return "undef";
    case IR_SYM_ADDR:
        return "sym_addr";
    case IR_SLOT_ADDR:
        return "slot_addr";
    case IR_ADD:
        return "add";
    case IR_SUB:
        return "sub";
    case IR_USUB_SAT:
        return "usub_sat";
    case IR_MUL:
        return "mul";
    case IR_PACK_MUL_COEFF:
        return "pack_mul_coeff";
    case IR_PACKED_MUL:
        return "packed_mul";
    case IR_UDIV:
        return "udiv";
    case IR_SDIV:
        return "sdiv";
    case IR_UMOD:
        return "umod";
    case IR_SMOD:
        return "smod";
    case IR_AND:
        return "and";
    case IR_OR:
        return "or";
    case IR_XOR:
        return "xor";
    case IR_SHL:
        return "shl";
    case IR_LSHR:
        return "lshr";
    case IR_ASHR:
        return "ashr";
    case IR_NEG:
        return "neg";
    case IR_NOT:
        return "not";
    case IR_POPCOUNT8:
        return "popcount8";
    case IR_CRC8:
        return "crc8";
    case IR_TABLE_LOOKUP:
        return "table_lookup";
    case IR_FADD:
        return "fadd";
    case IR_FSUB:
        return "fsub";
    case IR_FMUL:
        return "fmul";
    case IR_FDIV:
        return "fdiv";
    case IR_FNEG:
        return "fneg";
    case IR_CMP:
        return "cmp";
    case IR_SELECT:
        return "select";
    case IR_ZEXT:
        return "zext";
    case IR_SEXT:
        return "sext";
    case IR_TRUNC:
        return "trunc";
    case IR_BOOL:
        return "bool";
    case IR_PTR_TO_INT:
        return "ptr_to_int";
    case IR_INT_TO_PTR:
        return "int_to_ptr";
    case IR_NEAR_TO_FAR:
        return "near_to_far";
    case IR_FAR_TO_NEAR:
        return "far_to_near";
    case IR_FTOI:
        return "ftoi";
    case IR_ITOF:
        return "itof";
    case IR_FEXT:
        return "fext";
    case IR_FTRUNC:
        return "ftrunc";
    case IR_PTR_ADD:
        return "ptr_add";
    case IR_PTR_DIFF:
        return "ptr_diff";
    case IR_LOAD:
        return "load";
    case IR_STORE:
        return "store";
    case IR_SLOT_LOAD:
        return "slot_load";
    case IR_SLOT_STORE:
        return "slot_store";
    case IR_MEMCPY:
        return "memcpy";
    case IR_MEMSET:
        return "memset";
    case IR_BYTE_SUM:
        return "byte_sum";
    case IR_ADJACENT_BYTE_PASS:
        return "adjacent_byte_pass";
    case IR_BITFIELD_GET:
        return "bitfield_get";
    case IR_BITFIELD_SET:
        return "bitfield_set";
    case IR_CALL:
        return "call";
    case IR_VA_START:
        return "va_start";
    case IR_RESULT_ADDR:
        return "result_addr";
    case IR_INLINE_ASM:
        return "inline_asm";
    case IR_INLINE_MARK:
        return "inline_mark";
    case IR_DIVMOD_REM:
        return "divmod_rem";
    case IR_BR:
        return "br";
    case IR_COND_BR:
        return "cond_br";
    case IR_SWITCH:
        return "switch";
    case IR_RET:
        return "ret";
    case IR_UNREACHABLE:
        return "unreachable";
    default:
        return "?op";
    }
}

const char *ir_cmp_pred_name(IrCmpPred pred)
{
    switch (pred) {
    case IR_CMP_EQ:
        return "eq";
    case IR_CMP_NE:
        return "ne";
    case IR_CMP_ULT:
        return "ult";
    case IR_CMP_ULE:
        return "ule";
    case IR_CMP_UGT:
        return "ugt";
    case IR_CMP_UGE:
        return "uge";
    case IR_CMP_SLT:
        return "slt";
    case IR_CMP_SLE:
        return "sle";
    case IR_CMP_SGT:
        return "sgt";
    case IR_CMP_SGE:
        return "sge";
    default:
        return "?cmp";
    }
}

IrFunc *ir_func_create(const char *name, IrType ret_type, IrAddrSpace ret_as)
{
    IrFunc *f = xcalloc(1, sizeof *f);

    ir_pool_init(&f->pool);

    if (name) {
        snprintf(f->name, sizeof f->name, "%s", name);
    }

    f->ret_type = ret_type;
    f->ret_addr_space = ret_as;

    // Reserve value ID 0 for IR_VAL_NONE
    f->value_cap = 64;
    f->values = xcalloc(f->value_cap, sizeof *f->values);
    f->value_count = 1;

    f->slot_cap = 16;
    f->slots = xcalloc(f->slot_cap, sizeof *f->slots);

    f->block_cap = 16;
    f->blocks = xcalloc(f->block_cap, sizeof *f->blocks);

    return f;
}

void ir_func_destroy(IrFunc *f)
{
    if (!f) {
        return;
    }

    free(f->slots);
    free(f->values);
    free(f->blocks);
    free(f->rpo_order);
    ir_pool_free(&f->pool);
    free(f);
}

static IrValId ir_alloc_value(IrFunc *f, IrType type, IrAddrSpace as, uint8_t is_param,
                              IrBlockId def_block, uint32_t param_index, IrInst *def_inst)
{
    IrValId id;
    IrValue *v;

    if (f->value_count == f->value_cap) {
        uint32_t new_cap = f->value_cap * 2u;
        IrValue *grown = xcalloc(new_cap, sizeof *grown);

        memcpy(grown, f->values, f->value_count * sizeof *grown);
        free(f->values);
        f->values = grown;
        f->value_cap = new_cap;
    }

    id = f->value_count++;
    v = &f->values[id];
    v->id = id;
    v->type = type;
    v->addr_space = as;
    v->is_param = is_param;
    v->def_block = def_block;
    v->def_param_index = param_index;
    v->def_inst = def_inst;
    v->use_count = 0;
    v->known.valid = 0;
    return id;
}

IrSlotId ir_func_add_slot(IrFunc *f, const char *name, uint32_t size, uint32_t align,
                          IrType scalar_type, IrAddrSpace scalar_as)
{
    IrSlotId id;
    IrSlot *slot;

    if (f->slot_count == f->slot_cap) {
        uint32_t new_cap = f->slot_cap * 2u;
        IrSlot *grown = xcalloc(new_cap, sizeof *grown);

        memcpy(grown, f->slots, f->slot_count * sizeof *grown);
        free(f->slots);
        f->slots = grown;
        f->slot_cap = new_cap;
    }

    id = f->slot_count++;
    slot = &f->slots[id];
    slot->id = id;
    slot->size = size;
    slot->align = align ? align : 1;
    slot->scalar_type = scalar_type;
    slot->scalar_addr_space = scalar_as;
    slot->param_index = -1;

    if (name && *name) {
        snprintf(slot->name, sizeof slot->name, "%s", name);
    } else {
        snprintf(slot->name, sizeof slot->name, "s%u", id);
    }

    return id;
}

IrBlock *ir_func_add_block(IrFunc *f, const char *name)
{
    IrBlock *b = ir_pool_alloc(&f->pool, sizeof *b, 8);

    if (f->block_count == f->block_cap) {
        uint32_t new_cap = f->block_cap * 2u;
        IrBlock **grown = xcalloc(new_cap, sizeof *grown);

        memcpy(grown, f->blocks, f->block_count * sizeof *grown);
        free(f->blocks);
        f->blocks = grown;
        f->block_cap = new_cap;
    }

    b->id = f->block_count++;
    b->idom = IR_BLOCK_NONE;

    if (name && *name) {
        snprintf(b->name, sizeof b->name, "%s", name);
    } else {
        snprintf(b->name, sizeof b->name, "bb%u", b->id);
    }

    f->blocks[b->id] = b;
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return b;
}

IrValId ir_block_add_param(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as)
{
    IrValId id;

    if (b->param_count == b->param_cap) {
        uint32_t new_cap = b->param_cap ? b->param_cap * 2u : 4u;
        IrValId *grown = ir_pool_alloc(&f->pool, new_cap * sizeof *grown, 8);

        if (b->param_count) {
            memcpy(grown, b->params, b->param_count * sizeof *grown);
        }

        b->params = grown;
        b->param_cap = new_cap;
    }

    id = ir_alloc_value(f, type, as, 1, b->id, b->param_count, NULL);
    b->params[b->param_count++] = id;
    return id;
}

void ir_vallist_push(IrFunc *f, IrValList *list, IrValId val)
{
    if (list->count == list->capacity) {
        uint32_t new_cap = list->capacity ? list->capacity * 2u : 4u;
        IrValId *grown = ir_pool_alloc(&f->pool, new_cap * sizeof *grown, 8);

        if (list->count) {
            memcpy(grown, list->items, list->count * sizeof *grown);
        }

        list->items = grown;
        list->capacity = new_cap;
    }

    list->items[list->count++] = val;
}

IrInst *ir_inst_create(IrFunc *f, IrOp op, IrType type, IrAddrSpace as)
{
    IrInst *inst = ir_pool_alloc(&f->pool, sizeof *inst, 8);

    inst->id = ++f->next_inst_id;
    inst->op = op;
    inst->type = type;
    inst->addr_space = as;
    inst->block_id = IR_BLOCK_NONE;

    if (type != IR_VOID) {
        inst->result = ir_alloc_value(f, type, as, 0, IR_BLOCK_NONE, 0, inst);
    }

    return inst;
}

void ir_block_append(IrBlock *b, IrInst *inst)
{
    inst->block_id = b->id;
    inst->prev = b->last;
    inst->next = NULL;

    if (b->last) {
        b->last->next = inst;
    } else {
        b->first = inst;
    }

    b->last = inst;
    ++b->inst_count;
}

void ir_block_insert_before(IrBlock *b, IrInst *pos, IrInst *inst)
{
    if (!pos) {
        ir_block_append(b, inst);
        return;
    }

    inst->block_id = b->id;
    inst->next = pos;
    inst->prev = pos->prev;

    if (pos->prev) {
        pos->prev->next = inst;
    } else {
        b->first = inst;
    }

    pos->prev = inst;
    ++b->inst_count;
}

void ir_block_remove(IrBlock *b, IrInst *inst)
{
    if (inst->prev) {
        inst->prev->next = inst->next;
    } else {
        b->first = inst->next;
    }

    if (inst->next) {
        inst->next->prev = inst->prev;
    } else {
        b->last = inst->prev;
    }

    inst->prev = NULL;
    inst->next = NULL;
    inst->block_id = IR_BLOCK_NONE;

    if (b->inst_count) {
        --b->inst_count;
    }
}

static void ir_attach_def_block(IrFunc *f, IrBlock *b, IrInst *inst)
{
    ir_block_append(b, inst);

    if (inst->result != IR_VAL_NONE) {
        f->values[inst->result].def_block = b->id;
    }
}

IrInst *ir_build_param(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as, uint32_t param_index)
{
    IrInst *inst = ir_inst_create(f, IR_PARAM, type, as);

    inst->u.param.index = param_index;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_const(IrFunc *f, IrBlock *b, IrType type, uint64_t u64)
{
    IrInst *inst = ir_inst_create(f, IR_CONST, type, AS_NONE);

    inst->u.imm.u64 = u64;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_undef(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as)
{
    IrInst *inst = ir_inst_create(f, IR_UNDEF, type, as);

    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_sym_addr(IrFunc *f, IrBlock *b, IrType ptr_type, IrAddrSpace as,
                          Symbol *sym, String *str, const char *name, int32_t offset,
                          int32_t fixed_bank)
{
    IrInst *inst = ir_inst_create(f, IR_SYM_ADDR, ptr_type, as);

    inst->u.sym.sym = sym;
    inst->u.sym.str = str;
    inst->u.sym.name = name ? ir_pool_strdup(&f->pool, name) : NULL;
    inst->u.sym.offset = offset;
    inst->u.sym.fixed_bank = fixed_bank;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_slot_addr(IrFunc *f, IrBlock *b, IrSlotId slot_id, int32_t offset)
{
    IrInst *inst = ir_inst_create(f, IR_SLOT_ADDR, IR_PTR16, AS_STACK);

    inst->u.slot.slot_id = slot_id;
    inst->u.slot.offset = offset;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_unary(IrFunc *f, IrBlock *b, IrOp op, IrType type, IrValId src)
{
    IrInst *inst = ir_inst_create(f, op, type, AS_NONE);

    inst->ops[0] = src;
    inst->op_count = 1;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_binary(IrFunc *f, IrBlock *b, IrOp op, IrType type, IrValId lhs, IrValId rhs)
{
    IrInst *inst = ir_inst_create(f, op, type, AS_NONE);

    inst->ops[0] = lhs;
    inst->ops[1] = rhs;
    inst->op_count = 2;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_cmp(IrFunc *f, IrBlock *b, IrCmpPred pred, IrValId lhs, IrValId rhs)
{
    IrInst *inst = ir_inst_create(f, IR_CMP, IR_I1, AS_NONE);

    inst->ops[0] = lhs;
    inst->ops[1] = rhs;
    inst->op_count = 2;
    inst->u.cmp.pred = pred;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_select(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as,
                        IrValId cond, IrValId tval, IrValId fval)
{
    IrInst *inst = ir_inst_create(f, IR_SELECT, type, as);

    inst->ops[0] = cond;
    inst->ops[1] = tval;
    inst->ops[2] = fval;
    inst->op_count = 3;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_cast(IrFunc *f, IrBlock *b, IrOp op, IrType dst_type, IrAddrSpace dst_as,
                      IrValId src)
{
    IrInst *inst = ir_inst_create(f, op, dst_type, dst_as);

    inst->ops[0] = src;
    inst->op_count = 1;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_ptr_add(IrFunc *f, IrBlock *b, IrType ptr_type, IrAddrSpace as,
                         IrValId base, IrValId index, int32_t imm_offset, uint32_t scale,
                         uint32_t flags)
{
    IrInst *inst = ir_inst_create(f, IR_PTR_ADD, ptr_type, as);

    inst->ops[0] = base;

    if (index != IR_VAL_NONE) {
        inst->ops[1] = index;
        inst->op_count = 2;
    } else {
        inst->op_count = 1;
    }

    inst->u.ptr_add.imm_offset = imm_offset;
    inst->u.ptr_add.scale = scale ? scale : 1;
    inst->u.ptr_add.flags = flags;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_load(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace val_as, IrValId ptr,
                      IrAddrSpace mem_as, uint32_t mem_flags, uint8_t access_bytes)
{
    IrInst *inst = ir_inst_create(f, IR_LOAD, type, val_as);

    inst->ops[0] = ptr;
    inst->op_count = 1;
    inst->u.mem.flags = mem_flags;
    inst->u.mem.access_bytes = access_bytes ? access_bytes : (uint8_t)ir_type_bytes(type);
    (void)mem_as;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_store(IrFunc *f, IrBlock *b, IrValId ptr, IrValId val,
                       IrAddrSpace mem_as, uint32_t mem_flags, uint8_t access_bytes)
{
    IrInst *inst = ir_inst_create(f, IR_STORE, IR_VOID, mem_as);

    inst->ops[0] = ptr;
    inst->ops[1] = val;
    inst->op_count = 2;
    inst->u.mem.flags = mem_flags;
    inst->u.mem.access_bytes = access_bytes;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_slot_load(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace val_as,
                           IrSlotId slot_id, int32_t offset, uint32_t mem_flags)
{
    IrInst *inst = ir_inst_create(f, IR_SLOT_LOAD, type, val_as);

    inst->u.slot.slot_id = slot_id;
    inst->u.slot.offset = offset;
    inst->u.slot.mem_flags = mem_flags;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_slot_store(IrFunc *f, IrBlock *b, IrSlotId slot_id, int32_t offset,
                            IrValId val, uint32_t mem_flags)
{
    IrInst *inst = ir_inst_create(f, IR_SLOT_STORE, IR_VOID, AS_STACK);

    inst->ops[0] = val;
    inst->op_count = 1;
    inst->u.slot.slot_id = slot_id;
    inst->u.slot.offset = offset;
    inst->u.slot.mem_flags = mem_flags;
    ir_attach_def_block(f, b, inst);
    return inst;
}

IrInst *ir_build_fixed_memcpy(IrFunc *f, IrBlock *b, IrValId dst, IrValId src,
                              IrAddrSpace dst_as, IrAddrSpace src_as, uint32_t size)
{
    IrInst *copy = ir_inst_create(f, IR_MEMCPY, IR_VOID, dst_as);

    copy->ops[0] = dst;
    copy->ops[1] = src;
    copy->op_count = 2;
    copy->u.copy.size_bytes = size;
    copy->u.copy.dst_as = dst_as;
    copy->u.copy.src_as = src_as;
    copy->u.copy.dst_bank = (dst_as == AS_NEAR || dst_as == AS_STACK || dst_as == AS_LORAM) ? 0x7E : -1;
    copy->u.copy.src_bank = (src_as == AS_NEAR || src_as == AS_STACK || src_as == AS_LORAM) ? 0x7E : -1;
    ir_block_append(b, copy);
    return copy;
}

IrInst *ir_build_br(IrFunc *f, IrBlock *b, IrBlockId target,
                    const IrValId *args, uint32_t arg_count)
{
    IrInst *inst = ir_inst_create(f, IR_BR, IR_VOID, AS_NONE);
    uint32_t i;

    inst->u.br.target = target;

    for (i = 0; i < arg_count; ++i) {
        ir_vallist_push(f, &inst->u.br.args, args[i]);
    }

    ir_attach_def_block(f, b, inst);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return inst;
}

IrInst *ir_build_cond_br(IrFunc *f, IrBlock *b, IrValId cond,
                         IrBlockId true_target, const IrValId *true_args, uint32_t true_count,
                         IrBlockId false_target, const IrValId *false_args, uint32_t false_count)
{
    IrInst *inst = ir_inst_create(f, IR_COND_BR, IR_VOID, AS_NONE);
    uint32_t i;

    inst->ops[0] = cond;
    inst->op_count = 1;
    inst->u.cond_br.true_target = true_target;
    inst->u.cond_br.false_target = false_target;

    for (i = 0; i < true_count; ++i) {
        ir_vallist_push(f, &inst->u.cond_br.true_args, true_args[i]);
    }

    for (i = 0; i < false_count; ++i) {
        ir_vallist_push(f, &inst->u.cond_br.false_args, false_args[i]);
    }

    ir_attach_def_block(f, b, inst);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return inst;
}

IrInst *ir_build_switch(IrFunc *f, IrBlock *b, IrValId val, IrBlockId default_target)
{
    IrInst *inst = ir_inst_create(f, IR_SWITCH, IR_VOID, AS_NONE);

    inst->ops[0] = val;
    inst->op_count = 1;
    inst->u.sw.default_target = default_target;
    ir_attach_def_block(f, b, inst);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return inst;
}

void ir_switch_add_case(IrFunc *f, IrInst *sw_inst, int64_t value, IrBlockId target)
{
    if (sw_inst->u.sw.case_count == sw_inst->u.sw.case_cap) {
        uint32_t new_cap = sw_inst->u.sw.case_cap ? sw_inst->u.sw.case_cap * 2u : 8u;
        IrSwitchCase *grown = ir_pool_alloc(&f->pool, new_cap * sizeof *grown, 8);

        if (sw_inst->u.sw.case_count) {
            memcpy(grown, sw_inst->u.sw.cases, sw_inst->u.sw.case_count * sizeof *grown);
        }

        sw_inst->u.sw.cases = grown;
        sw_inst->u.sw.case_cap = new_cap;
    }

    sw_inst->u.sw.cases[sw_inst->u.sw.case_count].value = value;
    sw_inst->u.sw.cases[sw_inst->u.sw.case_count].target = target;
    ++sw_inst->u.sw.case_count;
    f->cfg_valid = 0;
    f->dom_valid = 0;
}

IrInst *ir_build_ret(IrFunc *f, IrBlock *b, IrValId val)
{
    IrInst *inst = ir_inst_create(f, IR_RET, IR_VOID, AS_NONE);

    if (val != IR_VAL_NONE) {
        inst->ops[0] = val;
        inst->op_count = 1;
    }

    ir_attach_def_block(f, b, inst);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return inst;
}

IrInst *ir_build_unreachable(IrFunc *f, IrBlock *b)
{
    IrInst *inst = ir_inst_create(f, IR_UNREACHABLE, IR_VOID, AS_NONE);

    ir_attach_def_block(f, b, inst);
    f->cfg_valid = 0;
    f->dom_valid = 0;
    return inst;
}

static void ir_replace_in_list(IrValList *list, IrValId old_val, IrValId new_val)
{
    uint32_t i;

    for (i = 0; i < list->count; ++i) {
        if (list->items[i] == old_val) {
            list->items[i] = new_val;
        }
    }
}

int ir_inst_uses_value(const IrInst *inst, IrValId vid)
{
    uint32_t k;

    for (k = 0; k < inst->op_count; ++k) {
        if (inst->ops[k] == vid) {
            return 1;
        }
    }

    if (inst->op == IR_CALL) {
        for (k = 0; k < inst->u.call.args.count; ++k) {
            if (inst->u.call.args.items[k] == vid) {
                return 1;
            }
        }

        if (inst->u.call.callee_val == vid) {
            return 1;
        }

        if (inst->u.call.has_sret && inst->u.call.sret_ptr == vid) {
            return 1;
        }
    } else if (inst->op == IR_BR) {
        for (k = 0; k < inst->u.br.args.count; ++k) {
            if (inst->u.br.args.items[k] == vid) {
                return 1;
            }
        }
    } else if (inst->op == IR_COND_BR) {
        for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
            if (inst->u.cond_br.true_args.items[k] == vid) {
                return 1;
            }
        }

        for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
            if (inst->u.cond_br.false_args.items[k] == vid) {
                return 1;
            }
        }
    }

    return 0;
}

// Record one value read, listing each reading instruction once per value
static void note_value_read(IrValueReaders *vr, IrInst *inst, IrValId v, int fill)
{
    uint32_t n;

    if (v >= vr->value_count) {
        return;
    }

    // The counting pass only sizes each list, so repeats there just leave spare room
    if (!fill) {
        ++vr->count[v];
        return;
    }

    n = vr->count[v];

    if (n && vr->readers[vr->first[v] + n - 1u] == inst) {
        return;
    }

    vr->readers[vr->first[v] + n] = inst;
    vr->count[v] = n + 1u;
}

// Visit the same operands ir_inst_uses_value looks at
static void note_inst_reads(IrValueReaders *vr, IrInst *inst, int fill)
{
    uint32_t k;

    for (k = 0; k < inst->op_count; ++k) {
        note_value_read(vr, inst, inst->ops[k], fill);
    }

    if (inst->op == IR_CALL) {
        for (k = 0; k < inst->u.call.args.count; ++k) {
            note_value_read(vr, inst, inst->u.call.args.items[k], fill);
        }

        note_value_read(vr, inst, inst->u.call.callee_val, fill);

        if (inst->u.call.has_sret) {
            note_value_read(vr, inst, inst->u.call.sret_ptr, fill);
        }
    } else if (inst->op == IR_BR) {
        for (k = 0; k < inst->u.br.args.count; ++k) {
            note_value_read(vr, inst, inst->u.br.args.items[k], fill);
        }
    } else if (inst->op == IR_COND_BR) {
        for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
            note_value_read(vr, inst, inst->u.cond_br.true_args.items[k], fill);
        }

        for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
            note_value_read(vr, inst, inst->u.cond_br.false_args.items[k], fill);
        }
    }
}

void ir_value_readers_free(IrValueReaders *vr)
{
    free(vr->first);
    free(vr->count);
    free(vr->readers);
    memset(vr, 0, sizeof *vr);
}

void ir_value_readers_build(IrValueReaders *vr, const IrFunc *f)
{
    uint32_t total = 0;
    uint32_t v;
    uint32_t bi;

    ir_value_readers_free(vr);
    vr->value_count = f->value_count;
    vr->first = malloc((vr->value_count + 1u) * sizeof *vr->first);
    vr->count = calloc(vr->value_count + 1u, sizeof *vr->count);

    if (!vr->first || !vr->count) {
        fputs("zicc: out of memory in ir_value_readers_build\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            note_inst_reads(vr, inst, 0);
        }
    }

    for (v = 0; v < vr->value_count; ++v) {
        vr->first[v] = total;
        total += vr->count[v];
        vr->count[v] = 0;
    }

    vr->readers = malloc((total ? total : 1u) * sizeof *vr->readers);

    if (!vr->readers) {
        fputs("zicc: out of memory in ir_value_readers_build\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            note_inst_reads(vr, inst, 1);
        }
    }
}

void ir_block_replace_uses(IrBlock *b, IrValId old_val, IrValId new_val)
{
    IrInst *inst;

    for (inst = b->first; inst; inst = inst->next) {
        uint8_t k;

        for (k = 0; k < inst->op_count; ++k) {
            if (inst->ops[k] == old_val) {
                inst->ops[k] = new_val;
            }
        }

        if (inst->op == IR_CALL) {
            if (inst->u.call.callee_val == old_val) {
                inst->u.call.callee_val = new_val;
            }

            if (inst->u.call.sret_ptr == old_val) {
                inst->u.call.sret_ptr = new_val;
            }

            ir_replace_in_list(&inst->u.call.args, old_val, new_val);
        } else if (inst->op == IR_BR) {
            ir_replace_in_list(&inst->u.br.args, old_val, new_val);
        } else if (inst->op == IR_COND_BR) {
            ir_replace_in_list(&inst->u.cond_br.true_args, old_val, new_val);
            ir_replace_in_list(&inst->u.cond_br.false_args, old_val, new_val);
        }
    }
}

void ir_func_replace_all_uses(IrFunc *f, IrValId old_val, IrValId new_val)
{
    uint32_t bi;

    if (old_val == new_val || old_val == IR_VAL_NONE) {
        return;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        ir_block_replace_uses(f->blocks[bi], old_val, new_val);
    }
}

static IrValId ir_remap_resolve(IrValId *remap, uint32_t remap_count, IrValId v)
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

void ir_func_apply_remap(IrFunc *f, IrValId *remap, uint32_t remap_count)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];

        for (IrInst *inst = b->first; inst; inst = inst->next) {
            for (uint8_t k = 0; k < inst->op_count; ++k) {
                inst->ops[k] = ir_remap_resolve(remap, remap_count, inst->ops[k]);
            }

            if (inst->op == IR_CALL) {
                if (inst->u.call.callee_val != IR_VAL_NONE) {
                    inst->u.call.callee_val = ir_remap_resolve(remap, remap_count, inst->u.call.callee_val);
                }

                if (inst->u.call.sret_ptr != IR_VAL_NONE) {
                    inst->u.call.sret_ptr = ir_remap_resolve(remap, remap_count, inst->u.call.sret_ptr);
                }

                for (uint32_t a = 0; a < inst->u.call.args.count; ++a) {
                    inst->u.call.args.items[a] = ir_remap_resolve(remap, remap_count, inst->u.call.args.items[a]);
                }
            } else if (inst->op == IR_BR) {
                for (uint32_t a = 0; a < inst->u.br.args.count; ++a) {
                    inst->u.br.args.items[a] = ir_remap_resolve(remap, remap_count, inst->u.br.args.items[a]);
                }
            } else if (inst->op == IR_COND_BR) {
                for (uint32_t a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                    inst->u.cond_br.true_args.items[a] = ir_remap_resolve(remap, remap_count, inst->u.cond_br.true_args.items[a]);
                }

                for (uint32_t a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                    inst->u.cond_br.false_args.items[a] = ir_remap_resolve(remap, remap_count, inst->u.cond_br.false_args.items[a]);
                }
            }
        }
    }
}

static void ir_bump_use(IrFunc *f, IrValId v)
{
    if (v != IR_VAL_NONE && v < f->value_count) {
        ++f->values[v].use_count;
    }
}

void ir_func_recompute_uses(IrFunc *f)
{
    uint32_t i;

    for (i = 0; i < f->value_count; ++i) {
        f->values[i].use_count = 0;
    }

    for (i = 0; i < f->block_count; ++i) {
        IrBlock *b = f->blocks[i];
        IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            uint8_t k;
            uint32_t a;

            for (k = 0; k < inst->op_count; ++k) {
                ir_bump_use(f, inst->ops[k]);
            }

            if (inst->op == IR_CALL) {
                ir_bump_use(f, inst->u.call.callee_val);
                ir_bump_use(f, inst->u.call.sret_ptr);

                for (a = 0; a < inst->u.call.args.count; ++a) {
                    ir_bump_use(f, inst->u.call.args.items[a]);
                }
            } else if (inst->op == IR_BR) {
                for (a = 0; a < inst->u.br.args.count; ++a) {
                    ir_bump_use(f, inst->u.br.args.items[a]);
                }
            } else if (inst->op == IR_COND_BR) {
                for (a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                    ir_bump_use(f, inst->u.cond_br.true_args.items[a]);
                }

                for (a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                    ir_bump_use(f, inst->u.cond_br.false_args.items[a]);
                }
            }
        }
    }
}

static void ir_collect_succs(IrFunc *f, IrBlock *b)
{
    IrInst *term = b->last;
    uint32_t count = 0;
    IrBlockId *succs = NULL;

    if (!term) {
        b->succs = NULL;
        b->succ_count = 0;
        return;
    }

    if (term->op == IR_BR) {
        if (term->u.br.target < f->block_count) {
            succs = ir_pool_alloc(&f->pool, sizeof *succs, 4);
            succs[0] = term->u.br.target;
            count = 1;
        }
    } else if (term->op == IR_COND_BR) {
        IrBlockId t = term->u.cond_br.true_target;
        IrBlockId fl = term->u.cond_br.false_target;

        succs = ir_pool_alloc(&f->pool, 2u * sizeof *succs, 4);

        if (t < f->block_count) {
            succs[count++] = t;
        }

        if (fl < f->block_count && fl != t) {
            succs[count++] = fl;
        }
    } else if (term->op == IR_SWITCH) {
        uint32_t max_succs = term->u.sw.case_count + 1u;
        uint32_t c;

        succs = ir_pool_alloc(&f->pool, max_succs * sizeof *succs, 4);

        if (term->u.sw.default_target < f->block_count) {
            succs[count++] = term->u.sw.default_target;
        }

        for (c = 0; c < term->u.sw.case_count; ++c) {
            IrBlockId tgt = term->u.sw.cases[c].target;
            uint32_t j;
            int dup = 0;

            if (tgt >= f->block_count) {
                continue;
            }

            for (j = 0; j < count; ++j) {
                if (succs[j] == tgt) {
                    dup = 1;
                    break;
                }
            }

            if (!dup) {
                succs[count++] = tgt;
            }
        }
    }

    b->succs = succs;
    b->succ_count = count;
}

typedef struct {
    IrBlockId block;
    uint32_t next_succ;
} DfsFrame;

void ir_func_rebuild_cfg(IrFunc *f)
{
    uint32_t n = f->block_count;
    uint32_t *pred_counts;
    uint32_t *pred_pos;
    uint32_t i;

    if (n == 0) {
        f->rpo_count = 0;
        f->cfg_valid = 1;
        f->dom_valid = 0;
        return;
    }

    pred_counts = xcalloc(n, sizeof *pred_counts);
    pred_pos = xcalloc(n, sizeof *pred_pos);

    for (i = 0; i < n; ++i) {
        IrBlock *b = f->blocks[i];

        b->preds = NULL;
        b->pred_count = 0;
        b->reachable = 0;
        b->rpo_index = IR_BLOCK_NONE;
        ir_collect_succs(f, b);
    }

    // Iterative DFS from entry block 0 to compute reachability and reverse postorder
    {
        uint8_t *visited = xcalloc(n, sizeof *visited);
        DfsFrame *stack = xcalloc(n, sizeof *stack);
        IrBlockId *post = xcalloc(n, sizeof *post);
        uint32_t top = 0;
        uint32_t post_count = 0;

        visited[0] = 1;
        f->blocks[0]->reachable = 1;
        stack[top].block = 0;
        stack[top].next_succ = 0;
        ++top;

        while (top > 0) {
            DfsFrame *frame = &stack[top - 1];
            IrBlock *b = f->blocks[frame->block];

            if (frame->next_succ < b->succ_count) {
                IrBlockId s = b->succs[frame->next_succ++];

                if (!visited[s]) {
                    visited[s] = 1;
                    f->blocks[s]->reachable = 1;
                    stack[top].block = s;
                    stack[top].next_succ = 0;
                    ++top;
                }
            } else {
                post[post_count++] = frame->block;
                --top;
            }
        }

        free(f->rpo_order);
        f->rpo_order = xcalloc(post_count ? post_count : 1u, sizeof *f->rpo_order);
        f->rpo_count = post_count;

        for (i = 0; i < post_count; ++i) {
            IrBlockId bid = post[post_count - 1u - i];

            f->rpo_order[i] = bid;
            f->blocks[bid]->rpo_index = i;
        }

        free(visited);
        free(stack);
        free(post);
    }

    // Populate predecessor lists from all blocks
    for (i = 0; i < n; ++i) {
        IrBlock *b = f->blocks[i];
        uint32_t j;

        for (j = 0; j < b->succ_count; ++j) {
            ++pred_counts[b->succs[j]];
        }
    }

    for (i = 0; i < n; ++i) {
        IrBlock *b = f->blocks[i];

        b->pred_count = pred_counts[i];

        if (b->pred_count > 0) {
            b->preds = ir_pool_alloc(&f->pool, b->pred_count * sizeof *b->preds, 4);
        }
    }

    for (i = 0; i < n; ++i) {
        IrBlock *b = f->blocks[i];
        uint32_t j;

        for (j = 0; j < b->succ_count; ++j) {
            IrBlockId s = b->succs[j];

            f->blocks[s]->preds[pred_pos[s]++] = i;
        }
    }

    free(pred_counts);
    free(pred_pos);

    f->cfg_valid = 1;
    f->dom_valid = 0;
}

static IrBlockId dom_intersect(const IrFunc *f, IrBlockId b1, IrBlockId b2)
{
    while (b1 != b2) {
        while (f->blocks[b1]->rpo_index > f->blocks[b2]->rpo_index) {
            b1 = f->blocks[b1]->idom;
        }

        while (f->blocks[b2]->rpo_index > f->blocks[b1]->rpo_index) {
            b2 = f->blocks[b2]->idom;
        }
    }

    return b1;
}

void ir_func_compute_doms(IrFunc *f)
{
    uint32_t i;
    int changed = 1;

    if (!f->cfg_valid) {
        ir_func_rebuild_cfg(f);
    }

    if (f->rpo_count == 0) {
        f->dom_valid = 1;
        return;
    }

    for (i = 0; i < f->block_count; ++i) {
        f->blocks[i]->idom = IR_BLOCK_NONE;
        f->blocks[i]->dom_depth = 0;
    }

    // Cooper-Harvey-Kennedy iterative dominator algorithm
    f->blocks[0]->idom = 0;

    while (changed) {
        changed = 0;

        for (i = 1; i < f->rpo_count; ++i) {
            IrBlockId bid = f->rpo_order[i];
            IrBlock *b = f->blocks[bid];
            IrBlockId new_idom = IR_BLOCK_NONE;
            uint32_t p;

            for (p = 0; p < b->pred_count; ++p) {
                IrBlockId pid = b->preds[p];

                if (!f->blocks[pid]->reachable || f->blocks[pid]->idom == IR_BLOCK_NONE) {
                    continue;
                }

                if (new_idom == IR_BLOCK_NONE) {
                    new_idom = pid;
                } else {
                    new_idom = dom_intersect(f, pid, new_idom);
                }
            }

            if (new_idom != IR_BLOCK_NONE && b->idom != new_idom) {
                b->idom = new_idom;
                changed = 1;
            }
        }
    }

    for (i = 1; i < f->rpo_count; ++i) {
        IrBlockId bid = f->rpo_order[i];
        IrBlock *b = f->blocks[bid];

        if (b->idom != IR_BLOCK_NONE) {
            b->dom_depth = f->blocks[b->idom]->dom_depth + 1u;
        }
    }

    for (i = 0; i < f->block_count; ++i) {
        f->blocks[i]->dom_tin = 0;
        f->blocks[i]->dom_tout = 0;
    }

    // Assign DFS entry/exit timestamps on the dominator tree for O(1) dominance checks
    {
        uint32_t nb = f->block_count;
        IrBlockId *first_child = xcalloc(nb, sizeof *first_child);
        IrBlockId *next_sib = xcalloc(nb, sizeof *next_sib);
        IrBlockId *stk_blk = xcalloc(nb, sizeof *stk_blk);
        IrBlockId *stk_child = xcalloc(nb, sizeof *stk_child);
        uint32_t top = 0;
        uint32_t timer = 0;

        for (i = 0; i < nb; ++i) {
            first_child[i] = IR_BLOCK_NONE;
            next_sib[i] = IR_BLOCK_NONE;
        }

        for (i = 1; i < f->rpo_count; ++i) {
            IrBlockId bid = f->rpo_order[i];
            IrBlockId parent = f->blocks[bid]->idom;

            if (parent != IR_BLOCK_NONE && parent != bid) {
                next_sib[bid] = first_child[parent];
                first_child[parent] = bid;
            }
        }

        stk_blk[top] = 0;
        stk_child[top] = first_child[0];
        f->blocks[0]->dom_tin = ++timer;
        ++top;

        while (top > 0) {
            IrBlockId c = stk_child[top - 1u];

            if (c != IR_BLOCK_NONE) {
                stk_child[top - 1u] = next_sib[c];
                stk_blk[top] = c;
                stk_child[top] = first_child[c];
                f->blocks[c]->dom_tin = ++timer;
                ++top;
            } else {
                f->blocks[stk_blk[top - 1u]]->dom_tout = timer;
                --top;
            }
        }

        free(first_child);
        free(next_sib);
        free(stk_blk);
        free(stk_child);
    }

    f->dom_valid = 1;
}

int ir_block_dominates(const IrFunc *f, IrBlockId a, IrBlockId b)
{
    const IrBlock *ba;
    const IrBlock *bb;

    if (a >= f->block_count || b >= f->block_count) {
        return 0;
    }

    ba = f->blocks[a];
    bb = f->blocks[b];

    if (!ba->reachable || !bb->reachable) {
        return 0;
    }

    return ba->dom_tin != 0 && ba->dom_tin <= bb->dom_tin && bb->dom_tout <= ba->dom_tout;
}

// A call, inline assembly or volatile access might not hand control on to later code
int ir_inst_may_stop_control(const IrInst *inst)
{
    if (inst->op == IR_CALL || inst->op == IR_INLINE_ASM) {
        return 1;
    }

    return (inst->op == IR_LOAD || inst->op == IR_STORE) &&
           (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO));
}

// Whether block has nothing that could stop control from reaching its end
static int block_passes_through(const IrBlock *block)
{
    for (const IrInst *inst = block->first; inst; inst = inst->next) {
        if (ir_inst_may_stop_control(inst)) {
            return 0;
        }
    }

    return 1;
}

// The block every path from block's end goes on to, through a straight branch or the diamond an
// if statement without else leaves, or IR_BLOCK_NONE
IrBlockId ir_next_certain_block(const IrFunc *f, const IrBlock *block)
{
    const IrInst *term = block->last;

    if (!term) {
        return IR_BLOCK_NONE;
    }

    if (term->op == IR_BR) {
        return term->u.br.target;
    }

    if (term->op == IR_COND_BR) {
        IrBlockId targets[2] = { term->u.cond_br.true_target, term->u.cond_br.false_target };

        for (unsigned side = 0u; side < 2u; ++side) {
            IrBlockId arm = targets[side];
            IrBlockId join = targets[side ^ 1u];
            const IrBlock *arm_block = arm < f->block_count ? f->blocks[arm] : NULL;

            // The arm must fall through to the other target without stopping on the way
            if (arm_block && arm_block->last && arm_block->last->op == IR_BR &&
                arm_block->last->u.br.target == join && block_passes_through(arm_block)) {
                return join;
            }
        }
    }

    return IR_BLOCK_NONE;
}

static void remove_param_at(IrFunc *f, IrBlock *b, uint32_t pidx)
{
    uint32_t bi;
    uint32_t j;

    for (j = pidx + 1u; j < b->param_count; ++j) {
        b->params[j - 1u] = b->params[j];
        f->values[b->params[j - 1u]].def_param_index = j - 1u;
    }

    --b->param_count;

    // Remove matching argument from every incoming edge to b
    for (bi = 0; bi < f->block_count; ++bi) {
        IrInst *term = f->blocks[bi]->last;

        if (!term) {
            continue;
        }

        if (term->op == IR_BR && term->u.br.target == b->id && pidx < term->u.br.args.count) {
            for (j = pidx + 1u; j < term->u.br.args.count; ++j) {
                term->u.br.args.items[j - 1u] = term->u.br.args.items[j];
            }

            --term->u.br.args.count;
        } else if (term->op == IR_COND_BR) {
            if (term->u.cond_br.true_target == b->id && pidx < term->u.cond_br.true_args.count) {
                for (j = pidx + 1u; j < term->u.cond_br.true_args.count; ++j) {
                    term->u.cond_br.true_args.items[j - 1u] = term->u.cond_br.true_args.items[j];
                }

                --term->u.cond_br.true_args.count;
            }

            if (term->u.cond_br.false_target == b->id && pidx < term->u.cond_br.false_args.count) {
                for (j = pidx + 1u; j < term->u.cond_br.false_args.count; ++j) {
                    term->u.cond_br.false_args.items[j - 1u] = term->u.cond_br.false_args.items[j];
                }

                --term->u.cond_br.false_args.count;
            }
        }
    }
}

// Break a cycle when a loop counter only feeds its own next step
static void drop_unobserved_steps(IrFunc *f, IrBlockId target, IrValList *args)
{
    for (uint32_t i = 0; i < args->count; ++i) {
        IrValId param = f->blocks[target]->params[i];
        IrValId next = args->items[i];
        const IrInst *step = f->values[next].def_inst;

        if (f->values[param].use_count != 1u || f->values[next].use_count != 1u || !step ||
            (step->op != IR_ADD && step->op != IR_SUB && step->op != IR_PTR_ADD) ||
            step->ops[0] != param) {
            continue;
        }

        args->items[i] = param;
        ++f->values[param].use_count;
        --f->values[next].use_count;
    }
}

void ir_dce(IrFunc *f)
{
    int changed = 1;

    while (changed) {
        uint32_t bi;

        changed = 0;
        ir_func_rebuild_cfg(f);
        ir_func_recompute_uses(f);

        for (bi = 0; bi < f->block_count; ++bi) {
            IrInst *term = f->blocks[bi]->last;

            if (term && term->op == IR_BR) {
                drop_unobserved_steps(f, term->u.br.target, &term->u.br.args);
            } else if (term && term->op == IR_COND_BR) {
                drop_unobserved_steps(f, term->u.cond_br.true_target, &term->u.cond_br.true_args);
                drop_unobserved_steps(f, term->u.cond_br.false_target, &term->u.cond_br.false_args);
            }
        }

        for (bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];
            IrInst *inst;

            if (!b->reachable) {
                continue;
            }

            // Drop dead or trivial block parameters
            if (b->param_count > 0) {
                uint32_t pi = 0;

                while (pi < b->param_count) {
                    IrValId pv = b->params[pi];

                    if (f->values[pv].use_count == 0u) {
                        remove_param_at(f, b, pi);
                        changed = 1;
                        continue;
                    }

                    // Check if all reachable incoming edges pass the same value (ignoring self)
                    {
                        IrValId unique = IR_VAL_NONE;
                        int same = 1;
                        uint32_t k;

                        for (k = 0; k < f->block_count && same; ++k) {
                            IrBlock *pb = f->blocks[k];
                            IrInst *term = pb->last;

                            if (!pb->reachable || !term) {
                                continue;
                            }

                            if (term->op == IR_BR && term->u.br.target == b->id) {
                                IrValId a = term->u.br.args.items[pi];

                                if (a != pv) {
                                    if (unique == IR_VAL_NONE) {
                                        unique = a;
                                    } else if (unique != a) {
                                        same = 0;
                                    }
                                }
                            } else if (term->op == IR_COND_BR) {
                                if (term->u.cond_br.true_target == b->id) {
                                    IrValId a = term->u.cond_br.true_args.items[pi];

                                    if (a != pv) {
                                        if (unique == IR_VAL_NONE) {
                                            unique = a;
                                        } else if (unique != a) {
                                            same = 0;
                                        }
                                    }
                                }

                                if (term->u.cond_br.false_target == b->id) {
                                    IrValId a = term->u.cond_br.false_args.items[pi];

                                    if (a != pv) {
                                        if (unique == IR_VAL_NONE) {
                                            unique = a;
                                        } else if (unique != a) {
                                            same = 0;
                                        }
                                    }
                                }
                            }
                        }

                        if (same && unique != IR_VAL_NONE) {
                            ir_func_replace_all_uses(f, pv, unique);
                            remove_param_at(f, b, pi);
                            changed = 1;
                            continue;
                        }
                    }

                    ++pi;
                }
            }

            inst = b->last;

            while (inst) {
                IrInst *prev = inst->prev;
                int has_effect = ir_op_has_side_effect(inst->op) || ir_op_is_terminator(inst->op);

                if (inst->op == IR_LOAD && (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    has_effect = 1;
                }

                if (inst->op == IR_SLOT_LOAD &&
                    (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                    has_effect = 1;
                }

                if (inst->op == IR_PARAM || inst->op == IR_DIVMOD_REM) {
                    has_effect = (inst->op == IR_PARAM);
                }

                if (!has_effect && inst->result != IR_VAL_NONE &&
                    f->values[inst->result].use_count == 0u) {
                    f->values[inst->result].def_inst = NULL;
                    ir_block_remove(b, inst);
                    changed = 1;
                }

                inst = prev;
            }
        }
    }
}

// Same-width integer conversions leave the constant's bits intact
int ir_const_integer(const IrFunc *f, IrValId id, uint64_t *constant)
{
    const IrValue *value;

    if (id == IR_VAL_NONE || id >= f->value_count) {
        return 0;
    }

    value = &f->values[id];

    while (!value->is_param && value->def_inst && ir_type_is_int(value->type)) {
        const IrInst *inst = value->def_inst;
        uint32_t bits = ir_type_bits(value->type);
        const IrValue *source;

        if (inst->op == IR_CONST) {
            *constant = inst->u.imm.u64 & (bits == 64u ? UINT64_MAX : (UINT64_C(1) << bits) - 1u);
            return 1;
        }

        if (inst->op != IR_ZEXT && inst->op != IR_SEXT && inst->op != IR_TRUNC) {
            break;
        }

        source = &f->values[inst->ops[0]];

        if (ir_type_bits(source->type) != bits) {
            break;
        }

        value = source;
    }

    return 0;
}

static int cfg_const_bool(const IrFunc *f, IrValId v, int *out_val)
{
    const IrInst *inst;
    uint64_t left, right;

    if (ir_const_integer(f, v, &left)) {
        *out_val = left != 0u;
        return 1;
    }

    if (v == IR_VAL_NONE || v >= f->value_count) {
        return 0;
    }

    inst = f->values[v].def_inst;

    if (inst && inst->op == IR_CMP &&
        ir_const_integer(f, inst->ops[0], &left) && ir_const_integer(f, inst->ops[1], &right) &&
        (f->values[inst->ops[0]].def_inst->op != IR_CONST ||
         f->values[inst->ops[1]].def_inst->op != IR_CONST)) {
        // A same-width conversion can expose a constant comparison during cleanup
        *out_val = ir_compare_constants(inst->u.cmp.pred, f->values[inst->ops[0]].type, left, right);
        return 1;
    }

    return 0;
}

static int fold_constant_switch(IrFunc *f, IrInst *term)
{
    IrValId selector = term->ops[0];
    IrBlockId target = term->u.sw.default_target;
    uint64_t value;
    uint64_t mask;
    unsigned bits;

    if (!ir_const_integer(f, selector, &value)) {
        return 0;
    }

    bits = ir_type_bits(f->values[selector].type);
    mask = bits == 64 ? UINT64_MAX : (UINT64_C(1) << bits) - 1u;

    for (uint32_t i = 0; i < term->u.sw.case_count; ++i) {
        if (((uint64_t)term->u.sw.cases[i].value & mask) == value) {
            target = term->u.sw.cases[i].target;
            break;
        }
    }

    if (f->blocks[target]->param_count) {
        return 0;
    }

    term->op = IR_BR;
    term->op_count = 0;
    term->u.br.target = target;
    term->u.br.args = (IrValList){0};
    f->cfg_valid = 0;
    return 1;
}

static int vallists_equal(const IrValList *a, const IrValList *b)
{
    uint32_t i;

    if (a->count != b->count) {
        return 0;
    }

    for (i = 0; i < a->count; ++i) {
        if (a->items[i] != b->items[i]) {
            return 0;
        }
    }

    return 1;
}

static void compact_unreachable_blocks(IrFunc *f)
{
    uint32_t nb;
    IrBlockId *remap;
    uint32_t new_count = 0;
    uint32_t i;

    ir_func_rebuild_cfg(f);
    nb = f->block_count;

    if (nb == 0) {
        return;
    }

    remap = malloc(nb * sizeof *remap);

    if (!remap) {
        fputs("zicc: out of memory in compact_unreachable_blocks\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (i = 0; i < nb; ++i) {
        if (f->blocks[i]->reachable) {
            remap[i] = new_count++;
        } else {
            remap[i] = IR_BLOCK_NONE;
        }
    }

    if (new_count == nb) {
        free(remap);
        return;
    }

    // Compact block array in place
    for (i = 0; i < nb; ++i) {
        if (remap[i] != IR_BLOCK_NONE) {
            IrBlock *b = f->blocks[i];

            b->id = remap[i];
            f->blocks[remap[i]] = b;
        }
    }

    f->block_count = new_count;

    // Remap every value's def_block
    for (i = 1; i < f->value_count; ++i) {
        IrBlockId old_b = f->values[i].def_block;

        if (old_b != IR_BLOCK_NONE && old_b < nb) {
            IrBlockId nb_id = remap[old_b];

            f->values[i].def_block = nb_id;

            if (nb_id == IR_BLOCK_NONE) {
                f->values[i].def_inst = NULL;
            }
        }
    }

    // Remap block IDs inside every remaining instruction
    for (i = 0; i < new_count; ++i) {
        IrBlock *b = f->blocks[i];
        IrInst *inst;

        for (inst = b->first; inst; inst = inst->next) {
            inst->block_id = b->id;

            if (inst->op == IR_BR) {
                inst->u.br.target = remap[inst->u.br.target];
            } else if (inst->op == IR_COND_BR) {
                inst->u.cond_br.true_target = remap[inst->u.cond_br.true_target];
                inst->u.cond_br.false_target = remap[inst->u.cond_br.false_target];
            } else if (inst->op == IR_SWITCH) {
                uint32_t k;

                inst->u.sw.default_target = remap[inst->u.sw.default_target];

                for (k = 0; k < inst->u.sw.case_count; ++k) {
                    inst->u.sw.cases[k].target = remap[inst->u.sw.cases[k].target];
                }
            }
        }
    }

    free(remap);
    f->cfg_valid = 0;
    f->dom_valid = 0;
}

static int val_used_outside_block(const IrFunc *f, IrValId vid, IrBlockId bid)
{
    uint32_t bi;

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;

        if (bi == bid || !b->reachable) {
            continue;
        }

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t k;

            for (k = 0; k < inst->op_count; ++k) {
                if (inst->ops[k] == vid) {
                    return 1;
                }
            }

            if (inst->op == IR_BR) {
                for (k = 0; k < inst->u.br.args.count; ++k) {
                    if (inst->u.br.args.items[k] == vid) {
                        return 1;
                    }
                }
            } else if (inst->op == IR_COND_BR) {
                for (k = 0; k < inst->u.cond_br.true_args.count; ++k) {
                    if (inst->u.cond_br.true_args.items[k] == vid) {
                        return 1;
                    }
                }

                for (k = 0; k < inst->u.cond_br.false_args.count; ++k) {
                    if (inst->u.cond_br.false_args.items[k] == vid) {
                        return 1;
                    }
                }
            } else if (inst->op == IR_CALL) {
                if (inst->u.call.callee_val == vid) {
                    return 1;
                }

                for (k = 0; k < inst->u.call.args.count; ++k) {
                    if (inst->u.call.args.items[k] == vid) {
                        return 1;
                    }
                }
            }
        }
    }

    return 0;
}

static int block_is_phi_cond_br(const IrFunc *f, const IrBlock *dst,
                                IrBlockId *out_bt, IrBlockId *out_bf)
{
    IrValId p;

    if (!dst || dst->id == 0 || dst->param_count != 1u || !dst->first || !dst->last ||
        dst->last->op != IR_COND_BR ||
        dst->last->u.cond_br.true_args.count != 0u ||
        dst->last->u.cond_br.false_args.count != 0u ||
        dst->last->u.cond_br.true_target == dst->id ||
        dst->last->u.cond_br.false_target == dst->id) {
        return 0;
    }

    p = dst->params[0];

    if (!ir_type_is_int(f->values[p].type) || val_used_outside_block(f, p, dst->id)) {
        return 0;
    }

    if (dst->first == dst->last && dst->last->ops[0] == p) {
        *out_bt = dst->last->u.cond_br.true_target;
        *out_bf = dst->last->u.cond_br.false_target;
        return 1;
    }

    if (dst->first->op == IR_BOOL && dst->first->op_count == 1u &&
        dst->first->ops[0] == p && dst->first->next == dst->last &&
        dst->last->ops[0] == dst->first->result &&
        !val_used_outside_block(f, dst->first->result, dst->id)) {
        *out_bt = dst->last->u.cond_br.true_target;
        *out_bf = dst->last->u.cond_br.false_target;
        return 1;
    }

    return 0;
}

static int invariant_spin_test(const IrFunc *f, const IrBlock *block, const IrInst *branch)
{
    const IrValue *condition = &f->values[branch->ops[0]];
    const IrInst *test = condition->def_inst;

    if (block->first == branch) {
        return condition->def_block != block->id;
    }

    if (!test || test != block->first || test->next != branch ||
        (test->op != IR_BOOL && test->op != IR_CMP)) {
        return 0;
    }

    for (uint32_t i = 0; i < test->op_count; ++i) {
        const IrValue *argument = &f->values[test->ops[i]];

        if (argument->def_block == block->id ||
            (!ir_type_is_int(argument->type) && !ir_type_is_ptr(argument->type))) {
            return 0;
        }
    }

    return 1;
}

void ir_cfg_simplify(IrFunc *f)
{
    int changed = 1;
    int any_changed = 0;
    uint32_t iter = 0;

    if (!f || f->block_count == 0) {
        return;
    }

    compact_unreachable_blocks(f);

    while (changed && iter < 32u) {
        uint32_t bi;

        changed = 0;
        ++iter;

        if (iter > 1u) {
            ir_dce(f);
            compact_unreachable_blocks(f);
        }

        ir_func_rebuild_cfg(f);

        for (bi = 0; bi < f->block_count; ++bi) {
            IrBlock *b = f->blocks[bi];
            IrInst *term;

            if (!b->reachable || !b->last) {
                continue;
            }

            term = b->last;

            if (term->op == IR_SWITCH && fold_constant_switch(f, term)) {
                changed = 1;
                any_changed = 1;
                continue;
            }

            // 1. Invert cond_br (xor x, 1), T, F -> cond_br x, F, T
            if (term->op == IR_COND_BR) {
                const IrValue *cv = &f->values[term->ops[0]];

                if (!cv->is_param && cv->def_inst && cv->def_inst->op == IR_XOR &&
                    cv->def_inst->type == IR_I1) {
                    int cval = 0;
                    IrValId inner = IR_VAL_NONE;

                    if (cfg_const_bool(f, cv->def_inst->ops[1], &cval) && cval == 1) {
                        inner = cv->def_inst->ops[0];
                    } else if (cfg_const_bool(f, cv->def_inst->ops[0], &cval) && cval == 1) {
                        inner = cv->def_inst->ops[1];
                    }

                    if (inner != IR_VAL_NONE) {
                        IrBlockId tmp_t = term->u.cond_br.true_target;
                        IrValList tmp_a = term->u.cond_br.true_args;

                        term->ops[0] = inner;
                        term->u.cond_br.true_target = term->u.cond_br.false_target;
                        term->u.cond_br.true_args = term->u.cond_br.false_args;
                        term->u.cond_br.false_target = tmp_t;
                        term->u.cond_br.false_args = tmp_a;
                        changed = 1;
                        any_changed = 1;
                    }
                }
            }

            // A later pass can expose a constant condition after value propagation has finished
            if (term->op == IR_COND_BR) {
                int take_true = 1;
                int constant = f->values[term->ops[0]].type == IR_I1 &&
                               cfg_const_bool(f, term->ops[0], &take_true);

                if (constant || (term->u.cond_br.true_target == term->u.cond_br.false_target &&
                                 vallists_equal(&term->u.cond_br.true_args,
                                                &term->u.cond_br.false_args))) {
                    IrBlockId target = take_true ? term->u.cond_br.true_target
                                                 : term->u.cond_br.false_target;
                    IrValList args = take_true ? term->u.cond_br.true_args
                                               : term->u.cond_br.false_args;

                    term->op = IR_BR;
                    term->op_count = 0;
                    term->u.br.target = target;
                    term->u.br.args = args;
                    f->cfg_valid = 0;
                    changed = 1;
                    any_changed = 1;
                    continue;
                }

                if (!b->param_count &&
                    (term->u.cond_br.true_target == bi || term->u.cond_br.false_target == bi) &&
                    invariant_spin_test(f, b, term)) {
                    int on_true = term->u.cond_br.true_target == bi;
                    IrBlock *spin = ir_func_add_block(f, "invariant_spin");

                    // The backedge cannot change a predicate defined outside this empty loop
                    spin->loop_depth = b->loop_depth;
                    ir_build_br(f, spin, spin->id, NULL, 0u);

                    if (on_true) {
                        term->u.cond_br.true_target = spin->id;
                    } else {
                        term->u.cond_br.false_target = spin->id;
                    }

                    changed = 1;
                    any_changed = 1;
                    continue;
                }

                // Fold cond_br when both targets immediately return the same constant or void
                {
                    const IrBlock *tb = f->blocks[term->u.cond_br.true_target];
                    const IrBlock *fb = f->blocks[term->u.cond_br.false_target];

                    if (tb->param_count == 0u && fb->param_count == 0u &&
                        tb->last && tb->last->op == IR_RET &&
                        fb->last && fb->last->op == IR_RET &&
                        tb->last->op_count == fb->last->op_count) {
                        int pure_same = 1;

                        for (const IrInst *ci = tb->first; ci != tb->last; ci = ci->next) {
                            if (ci->op != IR_CONST && ci->op != IR_NOP) {
                                pure_same = 0;
                                break;
                            }
                        }

                        for (const IrInst *ci = fb->first; ci != fb->last && pure_same; ci = ci->next) {
                            if (ci->op != IR_CONST && ci->op != IR_NOP) {
                                pure_same = 0;
                                break;
                            }
                        }

                        if (pure_same && tb->last->op_count == 1u) {
                            const IrValue *tv = &f->values[tb->last->ops[0]];
                            const IrValue *fv = &f->values[fb->last->ops[0]];

                            if (tv->is_param || fv->is_param || !tv->def_inst || !fv->def_inst ||
                                tv->def_inst->op != IR_CONST || fv->def_inst->op != IR_CONST ||
                                tv->def_inst->u.imm.u64 != fv->def_inst->u.imm.u64) {
                                pure_same = 0;
                            }
                        }

                        if (pure_same) {
                            IrBlockId target = term->u.cond_br.true_target;

                            term->op = IR_BR;
                            term->op_count = 0;
                            term->u.br.target = target;
                            term->u.br.args = (IrValList){0};
                            f->cfg_valid = 0;
                            changed = 1;
                            any_changed = 1;
                            continue;
                        }
                    }
                }
            }

            // 3. Thread short-circuit phi-branch blocks: B(p) { [bool p;] cond_br p, BT, BF }
            if (term->op == IR_BR && term->u.br.args.count == 1u) {
                IrBlock *dst = f->blocks[term->u.br.target];
                IrBlockId bt = 0;
                IrBlockId bf = 0;

                if (dst->id != b->id && block_is_phi_cond_br(f, dst, &bt, &bf)) {
                    IrValId arg = term->u.br.args.items[0];
                    int cval = 0;

                    if (cfg_const_bool(f, arg, &cval)) {
                        term->u.br.target = cval ? bt : bf;
                        term->u.br.args.count = 0;
                    } else {
                        IrValId cond_arg = arg;

                        if (f->values[arg].type != IR_I1) {
                            IrInst *bi_inst = ir_inst_create(f, IR_BOOL, IR_I1, AS_NONE);

                            bi_inst->ops[0] = arg;
                            bi_inst->op_count = 1u;
                            ir_block_insert_before(b, term, bi_inst);
                            f->values[bi_inst->result].def_block = b->id;
                            cond_arg = bi_inst->result;
                        }

                        term->op = IR_COND_BR;
                        term->ops[0] = cond_arg;
                        term->op_count = 1u;
                        memset(&term->u.cond_br, 0, sizeof term->u.cond_br);
                        term->u.cond_br.true_target = bt;
                        term->u.cond_br.false_target = bf;
                    }

                    f->cfg_valid = 0;
                    changed = 1;
                    any_changed = 1;
                    continue;
                }
            }

            if (term->op == IR_COND_BR) {
                if (term->u.cond_br.true_args.count == 1u) {
                    IrBlock *dst = f->blocks[term->u.cond_br.true_target];
                    IrBlockId bt = 0;
                    IrBlockId bf = 0;
                    int cval = 0;

                    if (block_is_phi_cond_br(f, dst, &bt, &bf) &&
                        cfg_const_bool(f, term->u.cond_br.true_args.items[0], &cval)) {
                        term->u.cond_br.true_target = cval ? bt : bf;
                        term->u.cond_br.true_args.count = 0;
                        f->cfg_valid = 0;
                        changed = 1;
                        any_changed = 1;
                    }
                }

                if (term->u.cond_br.false_args.count == 1u) {
                    IrBlock *dst = f->blocks[term->u.cond_br.false_target];
                    IrBlockId bt = 0;
                    IrBlockId bf = 0;
                    int cval = 0;

                    if (block_is_phi_cond_br(f, dst, &bt, &bf) &&
                        cfg_const_bool(f, term->u.cond_br.false_args.items[0], &cval)) {
                        term->u.cond_br.false_target = cval ? bt : bf;
                        term->u.cond_br.false_args.count = 0;
                        f->cfg_valid = 0;
                        changed = 1;
                        any_changed = 1;
                    }
                }
            }

            // 4. Thread edges through empty 0-param trampoline blocks: bbX: br bbY
            if (term->op == IR_BR && term->u.br.args.count == 0u) {
                IrBlock *dst = f->blocks[term->u.br.target];

                if (dst->id != 0 && dst->id != b->id && dst->param_count == 0u &&
                    dst->first && dst->first == dst->last && dst->last->op == IR_BR &&
                    dst->last->u.br.args.count == 0u && dst->last->u.br.target != dst->id) {
                    term->u.br.target = dst->last->u.br.target;
                    f->cfg_valid = 0;
                    changed = 1;
                    any_changed = 1;
                    continue;
                }
            }

            if (term->op == IR_COND_BR) {
                if (term->u.cond_br.true_args.count == 0u) {
                    IrBlock *dst = f->blocks[term->u.cond_br.true_target];

                    if (dst->id != 0 && dst->param_count == 0u && dst->first &&
                        dst->first == dst->last && dst->last->op == IR_BR &&
                        dst->last->u.br.args.count == 0u && dst->last->u.br.target != dst->id) {
                        term->u.cond_br.true_target = dst->last->u.br.target;
                        f->cfg_valid = 0;
                        changed = 1;
                        any_changed = 1;
                    }
                }

                if (term->u.cond_br.false_args.count == 0u) {
                    IrBlock *dst = f->blocks[term->u.cond_br.false_target];

                    if (dst->id != 0 && dst->param_count == 0u && dst->first &&
                        dst->first == dst->last && dst->last->op == IR_BR &&
                        dst->last->u.br.args.count == 0u && dst->last->u.br.target != dst->id) {
                        term->u.cond_br.false_target = dst->last->u.br.target;
                        f->cfg_valid = 0;
                        changed = 1;
                        any_changed = 1;
                    }
                }
            }
        }

        // Skip a repeated memory test on an edge that already proved its outcome
        if (!changed && ir_thread_jumps(f)) {
            changed = 1;
            any_changed = 1;
        }

        // 5. Merge single-predecessor fallthrough blocks (only when CFG is fresh)
        if (!changed) {
            if (!f->cfg_valid) {
                ir_func_rebuild_cfg(f);
            }

            for (bi = 0; bi < f->block_count; ++bi) {
                IrBlock *a = f->blocks[bi];

                if (!a->reachable) {
                    continue;
                }

                while (a->last && a->last->op == IR_BR && a->last->u.br.args.count == 0u) {
                    IrBlock *b = f->blocks[a->last->u.br.target];

                    if (b->id == 0 || b->id == a->id || !b->reachable || b->param_count != 0u ||
                        b->pred_count != 1u) {
                        break;
                    }

                    ir_block_remove(a, a->last);

                    for (IrInst *inst = b->first; inst;) {
                        IrInst *next = inst->next;

                        ir_block_remove(b, inst);
                        ir_block_append(a, inst);

                        if (inst->result != IR_VAL_NONE) {
                            f->values[inst->result].def_block = a->id;
                        }

                        inst = next;
                    }

                    b->reachable = 0;
                    f->cfg_valid = 0;
                    f->dom_valid = 0;
                    changed = 1;
                    any_changed = 1;
                }
            }
        }
    }

    compact_unreachable_blocks(f);

    if (any_changed) {
        ir_dce(f);
        compact_unreachable_blocks(f);
    }
}

// Resolve a pointer value to its single underlying symbol, following loop-carried block parameters
const Symbol *ir_resolve_sym_root(const IrFunc *f, IrValId v)
{
    IrValId work[32];
    IrValId seen[32];
    uint32_t work_count = 0;
    uint32_t seen_count = 0;
    const Symbol *found = NULL;

    if (!f || v == IR_VAL_NONE || v >= f->value_count) {
        return NULL;
    }

    work[work_count++] = v;

    while (work_count > 0) {
        IrValId cur = work[--work_count];
        uint32_t depth = 0;

        while (cur != IR_VAL_NONE && cur < f->value_count && depth < 12u) {
            const IrValue *val = &f->values[cur];

            if (val->is_param) {
                const IrBlock *blk;
                uint32_t p;
                uint32_t pi;
                int already = 0;
                int found_param = 0;

                if (val->def_block == 0u || val->def_block == IR_BLOCK_NONE ||
                    val->def_block >= f->block_count) {
                    return NULL;
                }

                for (p = 0; p < seen_count; ++p) {
                    if (seen[p] == cur) {
                        already = 1;
                        break;
                    }
                }

                if (already) {
                    break;
                }

                if (seen_count >= 32u) {
                    return NULL;
                }

                seen[seen_count++] = cur;
                blk = f->blocks[val->def_block];

                if (!blk->pred_count) {
                    return NULL;
                }

                for (pi = 0; pi < blk->param_count; ++pi) {
                    if (blk->params[pi] == cur) {
                        found_param = 1;
                        break;
                    }
                }

                if (!found_param) {
                    return NULL;
                }

                for (p = 0; p < blk->pred_count; ++p) {
                    const IrBlock *pred = f->blocks[blk->preds[p]];
                    const IrInst *term = pred->last;
                    int matched_edge = 0;

                    if (!term) {
                        return NULL;
                    }

                    if (term->op == IR_BR && term->u.br.target == blk->id) {
                        if (pi >= term->u.br.args.count || work_count >= 32u) {
                            return NULL;
                        }

                        work[work_count++] = term->u.br.args.items[pi];
                        matched_edge = 1;
                    } else if (term->op == IR_COND_BR) {
                        if (term->u.cond_br.true_target == blk->id) {
                            if (pi >= term->u.cond_br.true_args.count || work_count >= 32u) {
                                return NULL;
                            }

                            work[work_count++] = term->u.cond_br.true_args.items[pi];
                            matched_edge = 1;
                        }

                        if (term->u.cond_br.false_target == blk->id) {
                            if (pi >= term->u.cond_br.false_args.count || work_count >= 32u) {
                                return NULL;
                            }

                            work[work_count++] = term->u.cond_br.false_args.items[pi];
                            matched_edge = 1;
                        }
                    }

                    if (!matched_edge) {
                        return NULL;
                    }
                }

                break;
            }

            if (!val->def_inst) {
                return NULL;
            }

            if (val->def_inst->op == IR_SYM_ADDR && val->def_inst->u.sym.sym) {
                const Symbol *sym = val->def_inst->u.sym.sym;

                if (sym->storage) {
                    sym = sym->storage;
                }

                if (!found) {
                    found = sym;
                } else if (found != sym) {
                    return NULL;
                }

                break;
            }

            if (val->def_inst->op == IR_PTR_ADD || val->def_inst->op == IR_NEAR_TO_FAR ||
                val->def_inst->op == IR_FAR_TO_NEAR) {
                cur = val->def_inst->ops[0];
                ++depth;
                continue;
            }

            return NULL;
        }

        if (depth >= 12u) {
            return NULL;
        }
    }

    return found;
}
