// Bind evaluated call arguments to a fresh copy of the callee's ZIR

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

static void copy_arguments(IrFunc *ir, IrValList *dst, const IrValList *src,
                           const IrValId *values)
{
    *dst = (IrValList){0};

    for (uint32_t i = 0; i < src->count; ++i) {
        ir_vallist_push(ir, dst, values[src->items[i]]);
    }
}

static void remap_instruction(IrFunc *ir, IrInst *copy, const IrInst *original,
                              const IrValId *values, IrBlockId block_base, IrSlotId slot_base)
{
    for (unsigned i = 0; i < copy->op_count; ++i) {
        copy->ops[i] = values[original->ops[i]];
    }

    switch (copy->op) {
    case IR_SLOT_ADDR:
    case IR_SLOT_LOAD:
    case IR_SLOT_STORE:
        copy->u.slot.slot_id += slot_base;
        break;
    case IR_SYM_ADDR:
        if (original->u.sym.name) {
            copy->u.sym.name = ir_pool_strdup(&ir->pool, original->u.sym.name);
        }

        break;
    case IR_CALL: {
        uint32_t count = original->u.call.args.count;

        if (original->u.call.callee_name) {
            copy->u.call.callee_name = ir_pool_strdup(&ir->pool, original->u.call.callee_name);
        }

        copy_arguments(ir, &copy->u.call.args, &original->u.call.args, values);
        copy->u.call.callee_val = values[original->u.call.callee_val];
        copy->u.call.sret_ptr = values[original->u.call.sret_ptr];

        if (original->u.call.arg_types) {
            size_t size = count * sizeof *copy->u.call.arg_types;

            copy->u.call.arg_types = ir_pool_alloc(&ir->pool, size, 8);
            memcpy(copy->u.call.arg_types, original->u.call.arg_types, size);
        }

        if (original->u.call.arg_sizes) {
            size_t size = count * sizeof *copy->u.call.arg_sizes;

            copy->u.call.arg_sizes = ir_pool_alloc(&ir->pool, size, 8);
            memcpy(copy->u.call.arg_sizes, original->u.call.arg_sizes, size);
        }

        break;
    }
    case IR_INLINE_MARK:
        if (original->u.inline_mark.name) {
            copy->u.inline_mark.name = ir_pool_strdup(&ir->pool, original->u.inline_mark.name);
        }

        break;
    case IR_INLINE_ASM:
        copy->u.inline_asm.asm_text = ir_pool_strdup(&ir->pool, original->u.inline_asm.asm_text);
        break;
    case IR_BR:
        copy->u.br.target += block_base;
        copy_arguments(ir, &copy->u.br.args, &original->u.br.args, values);
        break;
    case IR_COND_BR:
        copy->u.cond_br.true_target += block_base;
        copy->u.cond_br.false_target += block_base;
        copy_arguments(ir, &copy->u.cond_br.true_args, &original->u.cond_br.true_args, values);
        copy_arguments(ir, &copy->u.cond_br.false_args, &original->u.cond_br.false_args, values);
        break;
    case IR_SWITCH:
        copy->u.sw.default_target += block_base;
        copy->u.sw.cases = NULL;
        copy->u.sw.case_count = 0;
        copy->u.sw.case_cap = 0;

        for (uint32_t i = 0; i < original->u.sw.case_count; ++i) {
            const IrSwitchCase *arm = &original->u.sw.cases[i];

            ir_switch_add_case(ir, copy, arm->value, block_base + arm->target);
        }

        break;
    default:
        break;
    }
}

static IrBlock *expand_call(IrFunc *ir, IrBlock *block, IrInst *call, const IrFunc *callee)
{
    IrBlockId block_base = ir->block_count;
    IrSlotId slot_base;
    IrValId *values = calloc(callee->value_count, sizeof *values);
    IrBlock *next;
    IrBlock *entry;
    IrInst *mark;
    IrInst *entry_prefix;
    IrValId result_address = call->u.call.sret_ptr;

    if (!values) {
        fputs("zicc: out of memory inlining a ZIR function\n", stderr);
        exit(EXIT_FAILURE);
    }

    ir->has_volatile |= callee->has_volatile;
    ir->uses_wide |= callee->uses_wide;
    ir->inlined_calls = 1;

    for (uint32_t i = 0; i < callee->block_count; ++i) {
        const IrBlock *src = callee->blocks[i];
        IrBlock *dst = ir_func_add_block(ir, src->name);

        for (uint32_t j = 0; j < src->param_count; ++j) {
            const IrValue *param = &callee->values[src->params[j]];

            values[param->id] = ir_block_add_param(ir, dst, param->type, param->addr_space);
        }
    }

    entry = ir->blocks[block_base];
    mark = ir_inst_create(ir, IR_INLINE_MARK, IR_VOID, AS_NONE);
    mark->u.inline_mark.callee = callee->symbol;
    mark->u.inline_mark.name = ir_pool_strdup(&ir->pool, callee->symbol->asm_name);
    ir_block_append(entry, mark);

    if (callee->has_sret && result_address == IR_VAL_NONE) {
        IrSlotId result = ir_func_add_slot(ir, "$inline_result", callee->ret_size, 2, IR_VOID, AS_NONE);

        ir->slots[result].addr_taken = 1;
        ir->slots[result].is_aggregate = 1;
        result_address = ir_build_slot_addr(ir, entry, result, 0)->result;
        ir->exposes_inlined_frame = 1;
    }

    slot_base = ir->slot_count;

    for (uint32_t i = 0; i < callee->slot_count; ++i) {
        const IrSlot *src = &callee->slots[i];
        IrSlotId id = ir_func_add_slot(ir, src->name, src->size, src->align,
                                      src->scalar_type, src->scalar_addr_space);
        IrSlot *dst = &ir->slots[id];

        *dst = *src;
        dst->id = id;
        dst->is_param = 0;
        dst->param_index = -1;
        dst->uses_incoming_stack = 0;

        if (src->uses_incoming_stack) {
            ir_build_slot_store(ir, entry, id, 0, call->u.call.args.items[src->param_index], IR_MEM_NONE);
        } else if (src->is_param && src->is_aggregate) {
            IrValId argument = call->u.call.args.items[src->param_index];
            IrValId local = ir_build_slot_addr(ir, entry, id, 0)->result;

            // Each by-value parameter owns a separate copy before the body can run
            dst->is_copy_temp = 1;
            ir_build_fixed_memcpy(ir, entry, local, argument, AS_STACK,
                                  ir->values[argument].addr_space, src->size);
            ir->exposes_inlined_frame = 1;
        }
    }

    entry_prefix = entry->last;

    // Allocate every definition first so edges and back edges can name fresh values
    for (uint32_t i = 0; i < callee->block_count; ++i) {
        IrBlock *dst = ir->blocks[block_base + i];

        for (const IrInst *inst = callee->blocks[i]->first; inst; inst = inst->next) {
            IrInst *copy;

            if (inst->op == IR_PARAM) {
                values[inst->result] = call->u.call.args.items[inst->u.param.index];
                continue;
            }

            if (inst->op == IR_RESULT_ADDR) {
                values[inst->result] = result_address;
                continue;
            }

            if (inst->op == IR_RET) {
                continue;
            }

            if (inst->op == IR_SLOT_ADDR) {
                ir->exposes_inlined_frame = 1;
            }

            copy = ir_inst_create(ir, inst->op, inst->type, inst->addr_space);
            copy->u = inst->u;
            copy->op_count = inst->op_count;
            ir_block_append(dst, copy);

            if (copy->result != IR_VAL_NONE) {
                ir->values[copy->result].def_block = dst->id;
                values[inst->result] = copy->result;
            }
        }
    }

    next = ir_func_add_block(ir, "inline_return");

    for (uint32_t i = 0; i < callee->block_count; ++i) {
        IrBlock *dst = ir->blocks[block_base + i];
        IrInst *copy = i == 0 ? entry_prefix->next : dst->first;

        for (const IrInst *inst = callee->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_RET) {
                IrValId returned = inst->op_count ? values[inst->ops[0]] : IR_VAL_NONE;

                ir_build_br(ir, dst, next->id, &returned, inst->op_count);
            } else if (inst->op != IR_PARAM && inst->op != IR_RESULT_ADDR) {
                remap_instruction(ir, copy, inst, values, block_base, slot_base);
                copy = copy->next;
            }
        }
    }

    while (call->next) {
        IrInst *inst = call->next;

        ir_block_remove(block, inst);
        ir_block_append(next, inst);

        if (inst->result != IR_VAL_NONE) {
            ir->values[inst->result].def_block = next->id;
        }
    }

    if (call->result != IR_VAL_NONE) {
        IrValId result = ir_block_add_param(ir, next, call->type, call->addr_space);

        ir_func_replace_all_uses(ir, call->result, result);
    }

    ir_block_remove(block, call);
    ir_build_br(ir, block, entry->id, NULL, 0);
    free(values);
    return next;
}

// A wrapper may forward its already evaluated operands in any parameter order
const IrInst *ir_aggregate_forward_target(const IrFunc *wrapper, const IrInst *call,
                                          uint8_t *source)
{
    unsigned count = call->u.call.args.count;
    const IrBlock *entry = wrapper->blocks[0];
    const IrInst *ret = entry->last;
    const IrInst *target = ret ? ret->prev : NULL;
    uint8_t used[MAX_PARAMETERS] = {0};
    int has_aggregate = 0;

    if (!count || count > MAX_PARAMETERS || wrapper->block_count != 1 || wrapper->slot_count != count ||
        wrapper->has_volatile || wrapper->has_sret || !ret || ret->op != IR_RET ||
        !target || target->op != IR_CALL || target->type != call->type ||
        target->addr_space != call->addr_space || !call->u.call.arg_sizes || !call->u.call.arg_types ||
        ret->op_count != (target->result != IR_VAL_NONE) ||
        (ret->op_count && ret->ops[0] != target->result) ||
        !target->u.call.callee || target->u.call.callee_val || target->u.call.callee->interrupt ||
        target->u.call.has_sret || target->u.call.args.count != count ||
        !target->u.call.arg_sizes || !target->u.call.arg_types ||
        (target->u.call.source_call && target->u.call.source_call->inline_in_zir)) {
        return NULL;
    }

    for (const IrInst *inst = entry->first; inst != target; inst = inst->next) {
        if (inst->op == IR_PARAM || inst->op == IR_NOP) {
            continue;
        }

        if (inst->op != IR_SLOT_STORE && inst->op != IR_SLOT_LOAD && inst->op != IR_SLOT_ADDR) {
            return NULL;
        }

        const IrSlot *slot = &wrapper->slots[inst->u.slot.slot_id];

        if (!slot->is_param || slot->is_volatile || inst->u.slot.offset ||
            (inst->op != IR_SLOT_ADDR && (inst->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)))) {
            return NULL;
        }

        if (inst->op == IR_SLOT_STORE) {
            const IrInst *value = wrapper->values[inst->ops[0]].def_inst;

            if (!value || value->op != IR_PARAM || value->u.param.index != (unsigned)slot->param_index) {
                return NULL;
            }
        }
    }

    for (unsigned i = 0; i < count; ++i) {
        const IrInst *value = wrapper->values[target->u.call.args.items[i]].def_inst;
        unsigned size = target->u.call.arg_sizes[i];
        unsigned index;

        if (!value) {
            return NULL;
        }

        if (!size && value->op == IR_PARAM) {
            index = value->u.param.index;
        } else if (value->op == (size ? IR_SLOT_ADDR : IR_SLOT_LOAD)) {
            const IrSlot *slot = &wrapper->slots[value->u.slot.slot_id];

            if (size && (!slot->is_aggregate || slot->size != size)) {
                return NULL;
            }

            index = (unsigned)slot->param_index;
        } else {
            return NULL;
        }

        if (index >= count || used[index] || call->u.call.arg_sizes[index] != size ||
            (!size && call->u.call.arg_types[index] != target->u.call.arg_types[i])) {
            return NULL;
        }

        used[index] = 1;
        has_aggregate |= size != 0;

        if (source) {
            source[i] = (uint8_t)index;
        }
    }

    return has_aggregate ? target : NULL;
}

static void forward_aggregate_call(IrFunc *ir, IrBlock *block, IrInst *call, const IrFunc *wrapper,
                                   const IrInst *target, const uint8_t *source)
{
    IrValList args = call->u.call.args;
    const IrType *types = call->u.call.arg_types;
    const uint32_t *sizes = call->u.call.arg_sizes;
    IrInst *mark = ir_inst_create(ir, IR_INLINE_MARK, IR_VOID, AS_NONE);

    mark->u.inline_mark.callee = wrapper->symbol;
    mark->u.inline_mark.name = ir_pool_strdup(&ir->pool, wrapper->symbol->asm_name);
    ir_block_insert_before(block, call, mark);

    call->u.call = target->u.call;
    call->u.call.source_call = NULL;
    call->u.call.callee_name = ir_pool_strdup(&ir->pool, target->u.call.callee_name);
    call->u.call.args = (IrValList){0};
    call->u.call.arg_types = ir_pool_alloc(&ir->pool, args.count * sizeof *types, 4);
    call->u.call.arg_sizes = ir_pool_alloc(&ir->pool, args.count * sizeof *sizes, 4);

    for (unsigned i = 0; i < args.count; ++i) {
        unsigned index = source[i];

        ir_vallist_push(ir, &call->u.call.args, args.items[index]);
        call->u.call.arg_types[i] = types[index];
        call->u.call.arg_sizes[i] = sizes[index];
    }

    ir->inlined_calls = 1;
}

// Track only offsets that can be checked against a named object
static const IrInst *constant_pointer_base(const IrFunc *f, IrValId value, int64_t *offset)
{
    const IrInst *root = f->values[value].def_inst;

    while (root && root->op == IR_PTR_ADD) {
        int64_t delta = root->u.ptr_add.imm_offset;

        if (root->op_count == 2) {
            IrValId index = root->ops[1];
            IrType type = f->values[index].type;
            unsigned bits = ir_type_bits(type);
            uint64_t raw;
            int64_t step;

            if (!ir_type_is_int(type) || !bits || bits > 32 || !ir_const_integer(f, index, &raw)) {
                return NULL;
            }

            step = (int64_t)raw;
            if (ir_type_is_signed(type) && (raw & (UINT64_C(1) << (bits - 1)))) {
                step -= INT64_C(1) << bits;
            }

            if (step < INT32_MIN || step > INT32_MAX) {
                return NULL;
            }

            delta += step * root->u.ptr_add.scale;
        }

        if (delta < INT32_MIN - *offset || delta > INT32_MAX - *offset) {
            return NULL;
        }

        *offset += delta;
        root = f->values[root->ops[0]].def_inst;
    }

    return root;
}

static int fixed_copy_range(const Parser *p, const IrFunc *owner, const IrInst *root,
                            int64_t *offset, unsigned bytes)
{
    uint32_t size;

    if (root && root->op == IR_SYM_ADDR && root->addr_space != AS_MMIO &&
        root->u.sym.sym && !root->u.sym.sym->function &&
        !ast_volatile_type(root->u.sym.sym->type)) {
        size = ast_type_width(p, root->u.sym.sym->type);
        *offset += root->u.sym.offset;
    } else if (root && root->op == IR_SLOT_ADDR && !owner->slots[root->u.slot.slot_id].is_volatile) {
        size = owner->slots[root->u.slot.slot_id].size;
        *offset += root->u.slot.offset;
    } else {
        return 0;
    }

    return *offset >= 0 && *offset <= INT32_MAX && *offset + bytes <= size;
}

typedef struct {
    const IrInst *base;
    int64_t offset;
} FixedCallAddress;

static int fixed_near_access(const Parser *p, const IrFunc *owner, FixedCallAddress address,
                            unsigned bytes)
{
    const IrInst *base = address.base;
    uint64_t bits;

    if (!base || base->type != IR_PTR16 ||
        (base->addr_space != AS_NEAR && base->addr_space != AS_STACK && base->addr_space != AS_LORAM)) {
        return 0;
    }

    if (base->op == IR_CONST || base->op == IR_INT_TO_PTR) {
        if (base->op == IR_CONST) {
            bits = base->u.imm.u64;
        } else if (!ir_const_integer(owner, base->ops[0], &bits)) {
            return 0;
        }

        int64_t start = (uint16_t)bits + address.offset;

        return start > 0 && start + bytes <= 0x10000;
    }

    return fixed_copy_range(p, owner, base, &address.offset, bytes);
}

// Count accesses that will have a fixed address after the evaluated arguments are substituted
int ir_can_inline_fixed_fields(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn)
{
    FixedCallAddress args[MAX_PARAMETERS] = {0};
    unsigned argc = call->u.call.args.count;
    unsigned literals = 0, accesses = 0, bound_accesses = 0;
    int bitfields = fn->uses_bitfields;
    int valid = 1;
    IrFunc *body;

    if (!argc || argc > MAX_PARAMETERS) {
        return 0;
    }

    for (unsigned i = 0; i < argc; ++i) {
        IrValId value = call->u.call.args.items[i];
        uint64_t bits;

        args[i].base = constant_pointer_base(caller, value, &args[i].offset);
        if (!bitfields) {
            const IrInst *base = args[i].base;
            const Symbol *object = NULL;

            if (base && base->op == IR_SYM_ADDR) {
                object = base->u.sym.sym;
            } else if (base && base->op == IR_SLOT_ADDR) {
                object = caller->slots[base->u.slot.slot_id].symbol;
            }

            if (!object || !ast_structure_object(object->type) ||
                !fixed_near_access(p, caller, args[i], 1)) {
                return 0;
            }
        } else {
            literals += ir_const_integer(caller, value, &bits) != 0;
        }
    }

    body = ir_preview_function(p, fn);
    if (!body) {
        return 0;
    }

    ir_mem2reg(body);
    ir_cfg_simplify(body);

    for (unsigned i = 0; i < body->block_count && valid; ++i) {
        for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
            FixedCallAddress address = {0};
            unsigned bytes;

            if (bitfields && (inst->op == IR_BITFIELD_GET || inst->op == IR_BITFIELD_SET)) {
                bytes = ir_type_bytes(inst->u.bitfield.storage_type);
            } else if (!bitfields && (inst->op == IR_LOAD || inst->op == IR_STORE)) {
                bytes = inst->u.mem.access_bytes;
            } else {
                continue;
            }

            address.base = constant_pointer_base(body, inst->ops[0], &address.offset);
            if (address.base && address.base->op == IR_PARAM && address.base->u.param.index < argc) {
                FixedCallAddress actual = args[address.base->u.param.index];

                actual.offset += address.offset;
                if (fixed_near_access(p, caller, actual, bytes)) {
                    ++bound_accesses;
                    ++accesses;
                    continue;
                }
            }

            if (bitfields) {
                if (!fixed_near_access(p, body, address, bytes)) {
                    valid = 0;
                    break;
                }

                ++accesses;
            }
        }
    }

    ir_func_destroy(body);
    return bitfields ? valid && accesses && (bound_accesses || literals == argc) : bound_accesses >= 3;
}

static int direct_local_access(const IrFunc *body, const IrInst *param, const IrSlot *slot,
                               IrValId pointer, IrType type, unsigned bytes)
{
    int64_t offset = 0;

    if (constant_pointer_base(body, pointer, &offset) != param ||
        offset < 0 || offset + bytes > slot->size) {
        return 0;
    }

    if (slot->is_aggregate && slot->symbol->type.array) {
        return bytes == 1 && type != IR_VOID;
    }

    return !offset && bytes == slot->size && type == slot->scalar_type;
}

static int direct_local_uses(const IrFunc *body, const IrInst *param, const IrSlot *slot)
{
    unsigned uses = body->values[param->result].use_count;
    unsigned steps = 0, accesses = 0;

    for (unsigned i = 0; i < body->block_count; ++i) {
        for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
            if ((inst->op == IR_LOAD || inst->op == IR_STORE) &&
                !(inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                IrType type = inst->op == IR_LOAD ? inst->type : body->values[inst->ops[1]].type;

                accesses += direct_local_access(body, param, slot, inst->ops[0], type,
                                                inst->u.mem.access_bytes);
            } else if (inst->op == IR_MEMCPY && slot->is_aggregate && !inst->u.copy.is_volatile) {
                accesses += direct_local_access(body, param, slot, inst->ops[0], IR_VOID, inst->u.copy.size_bytes);
                accesses += direct_local_access(body, param, slot, inst->ops[1], IR_VOID, inst->u.copy.size_bytes);
            } else if (inst->op == IR_PTR_ADD) {
                int64_t offset = 0;

                if (constant_pointer_base(body, inst->result, &offset) == param) {
                    ++steps;
                    uses += body->values[inst->result].use_count;
                }
            }
        }
    }

    // Account for each use of the address and every fixed pointer step derived from it
    return accesses && uses == accesses + steps;
}

int ir_can_inline_local_addresses(Parser *p, const IrFunc *caller, const IrInst *call,
                                  Function *fn, int allow_partial)
{
    const IrSlot *locals[MAX_PARAMETERS] = {0};
    unsigned argc = call->u.call.args.count;
    unsigned candidates = 0, matched = 0;
    IrFunc *body;

    if (!argc || argc > MAX_PARAMETERS) {
        return 0;
    }

    for (unsigned i = 0; i < argc; ++i) {
        const IrInst *address = caller->values[call->u.call.args.items[i]].def_inst;

        if (address && address->op == IR_SLOT_ADDR && !address->u.slot.offset) {
            const IrSlot *slot = &caller->slots[address->u.slot.slot_id];

            if (!slot->is_volatile && (!slot->is_aggregate ||
                (slot->symbol && (!slot->symbol->type.array || slot->size <= 8)))) {
                locals[i] = slot;
                ++candidates;
            }
        }
    }

    if (!candidates || (!allow_partial && candidates != argc)) {
        return 0;
    }

    body = ir_preview_function(p, fn);
    if (!body) {
        return 0;
    }

    ir_mem2reg(body);
    ir_func_recompute_uses(body);

    for (const IrInst *inst = body->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == IR_PARAM && inst->u.param.index < argc && locals[inst->u.param.index]) {
            matched += direct_local_uses(body, inst, locals[inst->u.param.index]);
        }
    }

    ir_func_destroy(body);
    return allow_partial ? matched != 0 : matched == argc;
}

static int try_fixed_aggregate_copy(const Parser *p, IrFunc *caller, IrBlock *block, IrInst *call,
                                    const IrFunc *wrapper, unsigned value_index)
{
    const IrInst *entry_end = wrapper->blocks[0]->last;
    const IrInst *copy = NULL;
    const IrInst *slot, *src, *dst;
    unsigned argc = call->u.call.args.count;
    unsigned bytes = call->u.call.arg_sizes[value_index];
    IrValId source = call->u.call.args.items[value_index];
    int64_t from = 0, to = 0;

    if (wrapper->block_count != 1 || !entry_end || entry_end->op != IR_RET || entry_end->op_count) {
        return 0;
    }

    for (const IrInst *inst = wrapper->blocks[0]->first; inst != entry_end; inst = inst->next) {
        if (inst->op == IR_MEMCPY && !copy) {
            copy = inst;
        } else if (inst->op != IR_PARAM && inst->op != IR_NOP && inst->op != IR_SLOT_ADDR &&
                   inst->op != IR_SYM_ADDR && inst->op != IR_PTR_ADD && inst->op != IR_CONST &&
                   inst->op != IR_TRUNC && inst->op != IR_SEXT && inst->op != IR_ZEXT) {
            return 0;
        }
    }

    if (!copy || copy->op_count != 2 || copy->u.copy.is_volatile || copy->u.copy.size_bytes != bytes) {
        return 0;
    }

    slot = wrapper->values[copy->ops[1]].def_inst;
    if (!slot || slot->op != IR_SLOT_ADDR || slot->u.slot.offset) {
        return 0;
    }

    const IrSlot *parameter = &wrapper->slots[slot->u.slot.slot_id];

    if (!parameter->is_param || !parameter->is_aggregate || parameter->is_volatile ||
        parameter->size != bytes || parameter->param_index != (int)value_index) {
        return 0;
    }

    src = constant_pointer_base(caller, source, &from);
    dst = constant_pointer_base(wrapper, copy->ops[0], &to);

    if (argc == 2) {
        unsigned pointer_index = 1u - value_index;
        IrValId actual = call->u.call.args.items[pointer_index];

        if (!dst || dst->op != IR_PARAM || dst->u.param.index != pointer_index ||
            dst->type != IR_PTR16 || caller->values[actual].type != IR_PTR16) {
            return 0;
        }

        dst = constant_pointer_base(caller, actual, &to);
    } else if (!dst || dst->op != IR_SYM_ADDR) {
        return 0;
    }

    if (!fixed_copy_range(p, caller, src, &from, bytes) || !fixed_copy_range(p, caller, dst, &to, bytes)) {
        return 0;
    }

    int same_object = (src->op == IR_SYM_ADDR && dst->op == IR_SYM_ADDR && src->u.sym.sym == dst->u.sym.sym) ||
                      (src->op == IR_SLOT_ADDR && dst->op == IR_SLOT_ADDR &&
                       src->u.slot.slot_id == dst->u.slot.slot_id);

    if (same_object && from != to && from < to + bytes && to < from + bytes) {
        return 0;
    }

    if (block) {
        IrInst *mark = ir_inst_create(caller, IR_INLINE_MARK, IR_VOID, AS_NONE);
        IrInst *address, *write;

        mark->u.inline_mark.callee = wrapper->symbol;
        mark->u.inline_mark.name = ir_pool_strdup(&caller->pool, wrapper->symbol->asm_name);
        ir_block_insert_before(block, call, mark);

        if (dst->op == IR_SYM_ADDR) {
            address = ir_build_sym_addr(caller, block, dst->type, dst->addr_space, dst->u.sym.sym,
                                        dst->u.sym.str, dst->u.sym.name, (int32_t)to, dst->u.sym.fixed_bank);
        } else {
            address = ir_build_slot_addr(caller, block, dst->u.slot.slot_id, (int32_t)to);
        }

        ir_block_remove(block, address);
        ir_block_insert_before(block, call, address);
        write = ir_build_fixed_memcpy(caller, block, address->result, source, address->addr_space,
                                      caller->values[source].addr_space, bytes);
        ir_block_remove(block, write);
        ir_block_insert_before(block, call, write);
        ir_block_remove(block, call);
        caller->inlined_calls = 1;
    }

    return 1;
}

int ir_inline_fixed_aggregate_copy(Parser *p, IrFunc *caller, IrBlock *block, IrInst *call, Function *fn)
{
    unsigned argc = call->u.call.args.count;
    unsigned index;
    IrFunc *wrapper;
    int result;

    if (p->no_copy_selection || call->type != IR_VOID || !argc || argc > 2 || !call->u.call.arg_sizes) {
        return 0;
    }

    index = call->u.call.arg_sizes[0] ? 0u : 1u;
    if (index >= argc || !call->u.call.arg_sizes[index] || call->u.call.arg_sizes[index] > 4u ||
        (argc == 2 && call->u.call.arg_sizes[1u - index])) {
        return 0;
    }

    wrapper = ir_preview_function(p, fn);
    if (!wrapper) {
        return 0;
    }

    ir_mem2reg(wrapper);
    ir_dce(wrapper);
    result = try_fixed_aggregate_copy(p, caller, block, call, wrapper, index);
    ir_func_destroy(wrapper);
    return result;
}

static int aggregate_parameter_address(const IrFunc *f, IrValId address, int64_t *offset)
{
    const IrInst *base = constant_pointer_base(f, address, offset);

    if (!base || base->op != IR_SLOT_ADDR) {
        return -1;
    }

    const IrSlot *slot = &f->slots[base->u.slot.slot_id];

    *offset += base->u.slot.offset;
    return slot->is_param && slot->is_aggregate && !slot->is_volatile ? slot->param_index : -1;
}

typedef struct {
    const Expr *actions[24];
    unsigned action_count;
    int other_work;
} AggregateProjection;

static int projects_aggregate_arguments(IrFunc *preview, const IrInst *call, AggregateProjection *projection)
{
    uint32_t uses[MAX_PARAMETERS] = {0};
    uint32_t projected[MAX_PARAMETERS] = {0};

    ir_func_recompute_uses(preview);

    for (unsigned i = 0; i < preview->block_count; ++i) {
        const IrBlock *block = preview->blocks[i];

        for (const IrInst *inst = block->first; inst; inst = inst->next) {
            int64_t offset = 0;
            int parameter;

            if (inst->op == IR_SLOT_ADDR || inst->op == IR_PTR_ADD) {
                parameter = aggregate_parameter_address(preview, inst->result, &offset);

                if (parameter >= 0) {
                    uses[parameter] += preview->values[inst->result].use_count;
                    projected[parameter] += inst->op == IR_PTR_ADD;
                }
            } else if (inst->op == IR_LOAD) {
                parameter = aggregate_parameter_address(preview, inst->ops[0], &offset);

                if (parameter < 0) {
                    projection->other_work = 1;
                    continue;
                }

                if ((inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
                    offset < 0 || offset + inst->u.mem.access_bytes > call->u.call.arg_sizes[parameter]) {
                    return 0;
                }

                ++projected[parameter];
            } else if (inst->op == IR_CALL) {
                const IrInst *ret = block->last;

                if (!inst->u.call.callee || inst->u.call.callee->interrupt || inst->u.call.has_sret) {
                    projection->other_work = 1;
                } else if (preview->block_count == 1 && inst->next == ret && ret->op == IR_RET &&
                           inst->type == preview->ret_type && (!ret->op_count || ret->ops[0] == inst->result)) {
                    continue;
                } else if (inst->type == IR_VOID && !inst->u.call.args.count && inst->u.call.source_call &&
                           projection->action_count < sizeof projection->actions / sizeof projection->actions[0]) {
                    projection->actions[projection->action_count++] = inst->u.call.source_call;
                } else {
                    projection->other_work = 1;
                }
            } else if (ir_op_has_side_effect(inst->op) && !ir_op_is_terminator(inst->op)) {
                projection->other_work = 1;
            }
        }
    }

    // Every address must lead only to reads of fields, never to an escaping pointer
    for (unsigned i = 0; i < call->u.call.args.count; ++i) {
        if (uses[i] != projected[i]) {
            return 0;
        }
    }

    return 1;
}

static IrFunc *preview_inlined_call(Parser *p, const IrFunc *caller, const IrInst *call,
                                    const IrFunc *callee, IrBlockId *inline_entry)
{
    IrFunc *trial;

    if (!call->u.call.source_call) {
        return NULL;
    }

    trial = ir_preview_function(p, caller->ast_func);
    if (!trial) {
        return NULL;
    }

    for (unsigned i = 0; i < trial->block_count; ++i) {
        IrBlock *block = trial->blocks[i];

        for (IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL && inst->u.call.source_call == call->u.call.source_call) {
                IrBlockId entry = trial->block_count;

                expand_call(trial, block, inst, callee);
                if (inline_entry) {
                    *inline_entry = entry;
                }

                ir_legalize(trial, p);
                ir_mem2reg(trial);
                return trial;
            }
        }
    }

    ir_func_destroy(trial);
    return NULL;
}

int ir_can_inline_for_loop_fusion(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn)
{
    IrFunc *callee = ir_preview_function(p, fn);
    IrBlockId inline_entry;
    IrFunc *trial;
    int fused;

    if (!callee) {
        return 0;
    }

    trial = preview_inlined_call(p, caller, call, callee, &inline_entry);
    ir_func_destroy(callee);
    if (!trial) {
        return 0;
    }

    fused = ir_try_fuse_inlined_loop(trial, inline_entry, p);
    ir_func_destroy(trial);
    return fused;
}

// Try the same snapshot optimization that will run after inlining the real call
static int aggregate_guards_are_dead(Parser *p, const IrFunc *caller, const IrInst *call,
                                     const IrFunc *preview, const AggregateProjection *projection)
{
    IrFunc *trial = preview_inlined_call(p, caller, call, preview, NULL);
    int dead = 1;

    if (!trial) {
        return 0;
    }

    for (unsigned round = 0; round < 3; ++round) {
        ir_known_optimize(trial, p);
        ir_cfg_simplify(trial);
        ir_gvn_optimize(trial, p);
    }

    ir_cfg_simplify(trial);
    for (unsigned i = 0; i < trial->block_count && dead; ++i) {
        for (const IrInst *inst = trial->blocks[i]->first; inst && dead; inst = inst->next) {
            if (inst->op != IR_CALL) {
                continue;
            }

            for (unsigned j = 0; j < projection->action_count; ++j) {
                if (inst->u.call.source_call == projection->actions[j]) {
                    dead = 0;
                    break;
                }
            }
        }
    }

    ir_func_destroy(trial);
    return dead;
}

int ir_can_project_aggregate_arguments(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn,
                                       unsigned cost, unsigned growth)
{
    int aggregate = 0;
    int local_records = 1;
    AggregateProjection projection = {0};

    if (p->no_copy_selection || call->u.call.has_sret || !call->u.call.arg_sizes ||
        call->u.call.args.count > MAX_PARAMETERS) {
        return 0;
    }

    for (unsigned i = 0; i < call->u.call.args.count; ++i) {
        const IrValue *arg = &caller->values[call->u.call.args.items[i]];

        if (call->u.call.arg_sizes[i]) {
            if (arg->type != IR_PTR16 ||
                (arg->addr_space != AS_STACK && arg->addr_space != AS_NEAR && arg->addr_space != AS_LORAM)) {
                return 0;
            }

            aggregate = 1;
            local_records &= arg->def_inst && arg->def_inst->op == IR_SLOT_ADDR;
        } else if (!ir_type_is_int(arg->type) && !ir_type_is_ptr(arg->type)) {
            return 0;
        }
    }

    if (!aggregate) {
        return 0;
    }

    IrFunc *preview = ir_preview_function(p, fn);

    if (!preview) {
        return 0;
    }

    int bound = !p->no_known_values && ir_bind_literal_call_arguments(preview, caller, call);

    ir_mem2reg(preview);
    if (bound) {
        ir_known_optimize(preview, p);
    }

    ir_cfg_simplify(preview);
    int result = projects_aggregate_arguments(preview, call, &projection);

    if (result) {
        int guard = call->type == IR_VOID && !projection.other_work && projection.action_count;
        unsigned limit = guard ? 192u : 96u;

        if (projection.other_work || (projection.action_count && !guard)) {
            limit = local_records ? 112u : 0u;
        }

        result = (cost <= limit && growth + cost <= 288) ||
                 (guard && !p->no_known_values && cost <= 512 &&
                  aggregate_guards_are_dead(p, caller, call, preview, &projection));
    }

    ir_func_destroy(preview);
    return result;
}

unsigned ir_count_literal_call_arguments(const IrFunc *caller, const IrInst *call)
{
    unsigned count = 0;

    for (unsigned i = 0; i < call->u.call.args.count; ++i) {
        IrValId arg = call->u.call.args.items[i];
        const IrInst *def = caller->values[arg].def_inst;
        uint64_t bits;

        if (def && (def->op == IR_CONST || def->op == IR_SYM_ADDR ||
                    (def->op == IR_INT_TO_PTR && ir_const_integer(caller, def->ops[0], &bits)) ||
                    ir_const_integer(caller, arg, &bits))) {
            ++count;
        }
    }

    return count;
}

int ir_has_fixed_inline_address(const IrFunc *caller, IrValId argument)
{
    int64_t offset = 0;
    const IrInst *base = constant_pointer_base(caller, argument, &offset);
    uint64_t bits;

    while (base && (base->op == IR_NEAR_TO_FAR || base->op == IR_FAR_TO_NEAR)) {
        base = constant_pointer_base(caller, base->ops[0], &offset);
    }

    return base && (base->op == IR_SYM_ADDR || base->op == IR_SLOT_ADDR || base->op == IR_CONST ||
                   (base->op == IR_INT_TO_PTR && ir_const_integer(caller, base->ops[0], &bits)));
}

unsigned ir_bind_literal_call_arguments(IrFunc *callee, const IrFunc *caller, const IrInst *call)
{
    IrBlock *entry = callee->blocks[0];
    unsigned bound = 0;
    IrInst *param = entry->first;

    while (param) {
        IrInst *next = param->next;
        IrInst *value = NULL;

        if (param->op == IR_PARAM && param->u.param.index < call->u.call.args.count) {
            IrValId arg = call->u.call.args.items[param->u.param.index];
            const IrInst *def = caller->values[arg].def_inst;
            uint64_t bits = 0;

            if (def && def->op == IR_SYM_ADDR && def->type == param->type &&
                def->addr_space == param->addr_space) {
                value = ir_inst_create(callee, IR_SYM_ADDR, param->type, param->addr_space);
                value->u.sym = def->u.sym;
                if (def->u.sym.name) {
                    value->u.sym.name = ir_pool_strdup(&callee->pool, def->u.sym.name);
                }
            } else {
                int known = ir_type_is_int(param->type) && ir_const_integer(caller, arg, &bits);

                if (def && def->op == IR_CONST && ir_type_is_float(param->type) && param->type == def->type) {
                    known = 1;
                    bits = def->u.imm.u64;
                }

                if (def && ir_type_is_ptr(param->type) && def->type == param->type) {
                    if (def->op == IR_CONST) {
                        known = 1;
                        bits = def->u.imm.u64;
                    } else if (def->op == IR_INT_TO_PTR) {
                        known = ir_const_integer(caller, def->ops[0], &bits);
                    }
                }

                if (known) {
                    unsigned width = ir_type_bits(param->type);

                    value = ir_inst_create(callee, IR_CONST, param->type, param->addr_space);
                    value->u.imm.u64 = width == 64 ? bits : bits & ((UINT64_C(1) << width) - 1);
                }
            }
        }

        if (value) {
            ir_block_insert_before(entry, param, value);
            callee->values[value->result].def_block = entry->id;
            ir_func_replace_all_uses(callee, param->result, value->result);
            ir_block_remove(entry, param);
            ++bound;
        }

        param = next;
    }

    return bound;
}

static int store_misses_entry_value(const Parser *p, const IrFunc *ir, const IrInst *store,
                                    const Symbol *home)
{
    const IrInst *address = ir->values[store->ops[0]].def_inst;
    int64_t offset = 0;
    unsigned size;

    while (address && address->op == IR_PTR_ADD) {
        uint64_t index = 0;

        if (address->op_count == 2 &&
            (!ir_const_integer(ir, address->ops[1], &index) || index > INT16_MAX)) {
            return 0;
        }

        offset += address->u.ptr_add.imm_offset + (int64_t)index * address->u.ptr_add.scale;
        address = ir->values[address->ops[0]].def_inst;
    }

    if (address && address->op == IR_SLOT_ADDR) {
        offset += address->u.slot.offset;
        size = ir->slots[address->u.slot.slot_id].size;
    } else if (address && address->op == IR_SYM_ADDR && address->u.sym.sym &&
               address->u.sym.sym != home && !address->u.sym.sym->function) {
        offset += address->u.sym.offset;
        size = ast_type_width(p, address->u.sym.sym->type);
    } else {
        return 0;
    }

    return offset >= 0 && offset + store->u.mem.access_bytes <= size;
}

const IrInst *ir_find_call_entry_store(const IrFunc *caller, const IrInst *call)
{
    const IrInst *store = call->prev;
    uint64_t value;

    while (store && store->op != IR_STORE) {
        if ((store->op == IR_LOAD && (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) ||
            (store->op == IR_SLOT_LOAD && (store->u.slot.mem_flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) ||
            (ir_op_has_side_effect(store->op) && store->op != IR_INLINE_MARK)) {
            return NULL;
        }

        store = store->prev;
    }

    if (!store || (store->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !ir_const_integer(caller, store->ops[1], &value)) {
        return NULL;
    }

    const IrInst *home = caller->values[store->ops[0]].def_inst;

    return home && home->op == IR_SYM_ADDR && home->u.sym.sym && !home->u.sym.sym->owner ? store : NULL;
}

// A clone can keep disjoint writes, while folding a call into a constant must preserve every effect
int ir_forward_call_entry_store(const Parser *p, const IrFunc *caller, const IrInst *store,
                                IrFunc *callee, IrEntryStoreAction action)
{
    int folding = action == IR_ENTRY_FOLD_CALL;
    const IrInst *home;
    const IrValue *stored;
    uint64_t value;
    int matched = 0;

    if (!store || (!folding && callee->has_volatile)) {
        return 0;
    }

    home = caller->values[store->ops[0]].def_inst;
    stored = &caller->values[store->ops[1]];
    if ((folding && (!home->u.sym.sym->internal || home->u.sym.sym->address_taken ||
                     !stored->def_inst || stored->def_inst->op != IR_CONST)) ||
        !ir_const_integer(caller, store->ops[1], &value)) {
        return 0;
    }

    for (unsigned i = 0; i < callee->block_count; ++i) {
        for (const IrInst *inst = callee->blocks[i]->first; inst; inst = inst->next) {
            if (!folding && inst->op == IR_STORE) {
                if (!store_misses_entry_value(p, callee, inst, home->u.sym.sym)) {
                    return 0;
                }
            } else if (ir_op_has_side_effect(inst->op) && !ir_op_is_terminator(inst->op) &&
                       inst->op != IR_INLINE_MARK && (folding || inst->op != IR_SLOT_STORE)) {
                return 0;
            }
        }
    }

    for (unsigned i = 0; i < callee->block_count; ++i) {
        for (IrInst *inst = callee->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op != IR_LOAD || !ir_type_is_int(inst->type) || (folding && inst->type != stored->type) ||
                inst->u.mem.access_bytes != store->u.mem.access_bytes ||
                inst->u.mem.access_bytes != ir_type_bytes(inst->type) ||
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                continue;
            }

            const IrInst *address = callee->values[inst->ops[0]].def_inst;

            if (address && address->op == IR_SYM_ADDR && address->u.sym.sym == home->u.sym.sym &&
                address->u.sym.offset == home->u.sym.offset && address->type == home->type &&
                address->addr_space == home->addr_space) {
                if (action == IR_ENTRY_CHECK_INLINE) {
                    return 1;
                }

                inst->op = IR_CONST;
                inst->op_count = 0;
                inst->u.imm.u64 = value;
                matched = 1;
            }
        }
    }

    return matched;
}

static void inline_marked_calls(IrFunc *ir, Parser *p, unsigned depth, unsigned *remaining)
{
    uint32_t block_count = ir->block_count;

    for (uint32_t i = 0; i < block_count; ++i) {
        IrBlock *block = ir->blocks[i];
        IrInst *call = block->first;

        while (call) {
            Function *f;
            IrFunc *callee;
            char reason[128] = {0};
            unsigned cost;

            if (call->op != IR_CALL || !call->u.call.source_call ||
                !call->u.call.source_call->inline_in_zir) {
                call = call->next;
                continue;
            }

            cost = call->u.call.source_call->inline_weight;
            if (depth >= INLINE_MAX_DEPTH || (depth && cost > *remaining)) {
                fprintf(stderr, "zicc: cannot inline '%s' in '%s': expansion budget exceeded\n",
                        call->u.call.callee_name, ir->name);
                exit(EXIT_FAILURE);
            }

            if (depth) {
                *remaining -= cost;
            }

            for (f = p->functions; f && f->symbol != call->u.call.callee; f = f->next) {
            }

            callee = f ? ir_lower_function(p, f, reason, sizeof reason) : NULL;

            if (!callee) {
                fprintf(stderr, "zicc: cannot lower inline call to '%s' in '%s': %s\n",
                        call->u.call.callee_name, ir->name,
                        reason[0] ? reason : "definition not available");
                exit(EXIT_FAILURE);
            }

            if (f->aggregate_abi && !p->no_body_optimizations && !p->no_strength_reduction) {
                uint8_t source[MAX_PARAMETERS];
                const IrInst *target = ir_aggregate_forward_target(callee, call, source);
                IrInst *next = call->next;

                if (ir_inline_fixed_aggregate_copy(p, ir, block, call, f)) {
                    ir_func_destroy(callee);
                    call = next;
                    continue;
                }

                if (target) {
                    forward_aggregate_call(ir, block, call, callee, target, source);
                    ir_func_destroy(callee);
                    call = call->next;
                    continue;
                }
            }

            if (!p->no_inline && !p->no_body_optimizations && !p->no_strength_reduction &&
                !p->no_known_values && !call->u.call.args.count &&
                (!call->result || (ir_type_is_int(call->type) && ir_type_bytes(call->type) <= 2))) {
                const IrInst *store = ir_find_call_entry_store(ir, call);

                ir_forward_call_entry_store(p, ir, store, callee, IR_ENTRY_FORWARD_INLINE);
            }

            inline_marked_calls(callee, p, depth + 1, remaining);
            block = expand_call(ir, block, call, callee);
            ir_func_destroy(callee);

            // Continue scanning the part of the caller that followed the call
            call = block->first;
        }
    }
}

IrFunc *ir_lower_inlined_function(Parser *p, Function *f, char *reason, size_t reason_cap)
{
    IrFunc *ir = ir_lower_function(p, f, reason, reason_cap);
    unsigned remaining = INLINE_MAX_GROWTH;

    if (ir) {
        inline_marked_calls(ir, p, 0, &remaining);
    }

    return ir;
}
