#include "ir_backend.h"

static const Symbol *find_byte_table(const IrFunc *f, const IrInst *load, IrValId *index)
{
    const IrInst *addr = f->values[load->ops[0]].def_inst;
    const IrInst *base;
    const Symbol *symbol;

    if (load->u.mem.access_bytes != 1u ||
        (load->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO)) ||
        !addr || addr->op != IR_PTR_ADD || addr->addr_space != AS_ROM || addr->op_count != 2u ||
        addr->u.ptr_add.scale != 1u || addr->u.ptr_add.imm_offset ||
        (addr->u.ptr_add.flags & IR_MEM_INDEX_WRAP)) {
        return NULL;
    }

    base = f->values[addr->ops[0]].def_inst;

    if (!base || base->op != IR_SYM_ADDR || !base->u.sym.sym || base->u.sym.offset) {
        return NULL;
    }

    symbol = base->u.sym.sym;
    symbol = symbol->storage ? symbol->storage : symbol;

    if (!symbol->defined || !symbol->initializer || symbol->relocations || symbol->runtime_ram ||
        !symbol->type.array || !ast_object_constant(symbol->type)) {
        return NULL;
    }

    *index = addr->ops[1];
    return symbol;
}

static const IrValList *select_edge_args(const IrInst *term, IrBlockId target)
{
    if (term->op == IR_BR) {
        return term->u.br.target == target ? &term->u.br.args : NULL;
    }

    if (term->op == IR_COND_BR) {
        if (term->u.cond_br.true_target == target && term->u.cond_br.false_target != target) {
            return &term->u.cond_br.true_args;
        }

        if (term->u.cond_br.false_target == target && term->u.cond_br.true_target != target) {
            return &term->u.cond_br.false_args;
        }
    }

    return NULL;
}

static const IrInst *literal_step(const IrFunc *f, IrValId value, IrOp op, IrValId base)
{
    const IrInst *def = f->values[value].def_inst;
    const IrInst *constant;

    if (!def || def->op != op || def->ops[0] != base) {
        return NULL;
    }

    constant = f->values[def->ops[1]].def_inst;
    return constant && constant->op == IR_CONST ? constant : NULL;
}

// Use an existing word offset when its initial value and back edge are both twice the index
static IrValId scaled_select_index(const IrFunc *f, const IrBlock *head, IrValId index,
                                   const IrInst **step, IrBlockId *latch)
{
    const IrValue *base = &f->values[index];
    const IrValList *entry = NULL, *back = NULL;
    const IrInst *delta;
    unsigned lane;

    if (!base->is_param || base->def_block != head->id ||
        (base->type != IR_U8 && ir_type_bits(base->type) != 16u) ||
        head->pred_count != 2u) {
        return IR_VAL_NONE;
    }

    lane = base->def_param_index;

    for (unsigned i = 0; i < head->pred_count; ++i) {
        const IrBlock *pred = f->blocks[head->preds[i]];
        const IrValList *args = select_edge_args(pred->last, head->id);

        if (ir_block_dominates(f, head->id, pred->id)) {
            back = args;
            *latch = pred->id;
        } else {
            entry = args;
        }
    }

    if (!entry || !back) {
        return IR_VAL_NONE;
    }

    delta = literal_step(f, back->items[lane], IR_ADD, index);

    if (!delta || (base->type == IR_U8 && delta->u.imm.u64 != 1u)) {
        return IR_VAL_NONE;
    }

    for (unsigned i = 0; i < head->param_count; ++i) {
        IrValId scaled = head->params[i];
        const IrInst *shift = literal_step(f, entry->items[i], IR_SHL, entry->items[lane]);
        const IrInst *advance = literal_step(f, back->items[i], IR_ADD, scaled);
        const IrInst *constant = f->values[entry->items[i]].def_inst;
        const IrInst *initial = f->values[entry->items[lane]].def_inst;
        int twice = (shift && shift->u.imm.u64 == 1u) ||
                    (constant && initial && constant->op == IR_CONST && initial->op == IR_CONST &&
                     (uint16_t)constant->u.imm.u64 == (uint16_t)(2u * initial->u.imm.u64));

        if (ir_type_bits(f->values[scaled].type) == 16u && twice &&
            advance && (uint16_t)advance->u.imm.u64 == (uint16_t)(2u * delta->u.imm.u64)) {
            *step = f->values[back->items[lane]].def_inst;
            return scaled;
        }
    }

    return IR_VAL_NONE;
}

// The original byte counts inside a small table, so doubling its exit bound cannot overflow
static void scale_byte_exit(IrFunc *f, IrValId index, IrValId scaled, IrBlockId latch, const IrInst *step)
{
    IrBlock *block = f->blocks[latch];
    IrInst *branch = block->last;
    const IrInst *test, *limit;
    const IrValList *args;
    IrValId advanced;
    IrInst *bound, *comparison;

    if (f->values[index].use_count != 2u || f->values[step->result].use_count != 2u ||
        branch->op != IR_COND_BR) {
        return;
    }

    test = f->values[branch->ops[0]].def_inst;
    limit = test && test->op == IR_CMP ? f->values[test->ops[1]].def_inst : NULL;

    if (!limit || limit->op != IR_CONST || limit->u.imm.u64 > UINT8_MAX ||
        test->u.cmp.pred != IR_CMP_ULT || test->ops[0] != step->result ||
        f->values[test->result].use_count != 1u) {
        return;
    }

    args = select_edge_args(branch, f->values[scaled].def_block);
    advanced = args->items[f->values[scaled].def_param_index];
    ir_block_remove(block, branch);
    bound = ir_build_const(f, block, f->values[advanced].type, 2u * limit->u.imm.u64);
    comparison = ir_build_cmp(f, block, IR_CMP_ULT, advanced, bound->result);
    branch->ops[0] = comparison->result;
    ir_block_append(block, branch);
}

// If the byte index is only needed on side paths, recover it there from the word offset
static void sink_unscaled_index(IrFunc *f, IrValId index, IrValId scaled, IrBlockId latch,
                               const IrInst *old_addr, const IrInst *step)
{
    IrInst *users[4];
    unsigned count = 0;

    if (f->values[step->result].use_count != 1u) {
        return;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        for (IrInst *inst = f->blocks[bi]->first; inst; inst = inst->next) {
            if (inst == old_addr || inst == step || !ir_inst_uses_value(inst, index)) {
                continue;
            }

            if (count == sizeof users / sizeof *users || ir_block_dominates(f, bi, latch) ||
                inst->op != IR_PTR_ADD || inst->op_count != 2u || inst->ops[1] != index) {
                return;
            }

            users[count++] = inst;
        }
    }

    if (f->values[old_addr->result].use_count != 1u) {
        return;
    }

    for (unsigned i = 0; i < count; ++i) {
        IrInst *use = users[i];
        IrBlock *block = f->blocks[use->block_id];
        IrInst *one = ir_inst_create(f, IR_CONST, IR_U16, AS_NONE);
        IrInst *shift = ir_inst_create(f, IR_LSHR, f->values[index].type, AS_NONE);

        one->u.imm.u64 = 1u;
        shift->ops[0] = scaled;
        shift->ops[1] = one->result;
        shift->op_count = 2u;
        ir_block_insert_before(block, use, one);
        ir_block_insert_before(block, use, shift);
        f->values[one->result].def_block = block->id;
        f->values[shift->result].def_block = block->id;
        use->ops[1] = shift->result;
    }
}

// A small const array can encode the branch's result at each input index
static int fold_rom_select(IrFunc *f, const Parser *p, IrBlock *head)
{
    IrInst *branch = head->last;
    const IrInst *cond = f->values[branch->ops[0]].def_inst;
    const IrInst *load, *step = NULL;
    const Symbol *symbol;
    IrBlock *arms[2] = {f->blocks[branch->u.cond_br.false_target], f->blocks[branch->u.cond_br.true_target]};
    IrBlock *join;
    IrValId index, cursor, offset;
    IrBlockId latch = IR_BLOCK_NONE;
    IrType type;
    uint16_t values[2][2];
    uint16_t difference = 0;
    IrValId outputs[2];
    uint8_t *bytes;
    unsigned count;
    IrInst *lookup;

    if (!cond || cond->op != IR_BOOL || cond->block_id != head->id ||
        f->values[cond->result].use_count != 1u || arms[0] == arms[1] ||
        branch->u.cond_br.true_args.count || branch->u.cond_br.false_args.count) {
        return 0;
    }

    load = f->values[cond->ops[0]].def_inst;

    if (!load || load->op != IR_LOAD || load->block_id != head->id ||
        f->values[load->result].use_count != 1u) {
        return 0;
    }

    symbol = find_byte_table(f, load, &index);

    if (!symbol) {
        return 0;
    }

    count = ast_type_width(p, symbol->type);

    if (count < 2u || count > 32u || !ir_type_is_int(f->values[index].type) ||
        (!load->u.mem.declared_array_element && ir_unsigned_max_at(f, index, head->id) >= count)) {
        return 0;
    }

    if (!arms[0]->last || arms[0]->last->op != IR_BR) {
        return 0;
    }

    join = f->blocks[arms[0]->last->u.br.target];

    if (!join->param_count || join->param_count > 2u || ir_block_dominates(f, join->id, head->id)) {
        return 0;
    }

    type = f->values[join->params[0]].type;

    if ((type != IR_U16 && type != IR_I16) ||
        (join->param_count == 2u && f->values[join->params[1]].type != type)) {
        return 0;
    }

    for (unsigned side = 0; side < 2u; ++side) {
        const IrBlock *arm = arms[side];
        const IrInst *jump = arm->last;

        if (arm->pred_count != 1u || arm->param_count || !jump || arm->first != jump ||
            jump->op != IR_BR || jump->u.br.target != join->id || jump->u.br.args.count != join->param_count) {
            return 0;
        }

        for (unsigned i = 0; i < join->param_count; ++i) {
            const IrInst *literal = f->values[jump->u.br.args.items[i]].def_inst;

            if (!literal || literal->op != IR_CONST) {
                return 0;
            }

            values[side][i] = (uint16_t)literal->u.imm.u64;
        }
    }

    if (join->param_count == 2u) {
        difference = (uint16_t)(values[0][1] - values[0][0]);

        // Keep a shared byte index in its register for the other indexed accesses
        if (f->values[index].use_count != 1u || difference != (uint16_t)(values[1][1] - values[1][0])) {
            return 0;
        }
    }

    bytes = ir_pool_alloc(&f->pool, count * 2u, 1u);

    for (unsigned i = 0; i < count; ++i) {
        uint16_t value = values[symbol->initializer[i] != 0u][0];

        bytes[i * 2u] = (uint8_t)value;
        bytes[i * 2u + 1u] = (uint8_t)(value >> 8);
    }

    cursor = index;

    if (f->values[index].def_inst && f->values[index].def_inst->op == IR_ZEXT &&
        f->values[index].use_count == 1u) {
        IrValId byte = f->values[index].def_inst->ops[0];

        if (f->values[byte].type == IR_U8) {
            cursor = byte;
        }
    }

    offset = scaled_select_index(f, head, cursor, &step, &latch);

    if (offset) {
        if (f->values[cursor].type == IR_U8) {
            if (cursor != index) {
                scale_byte_exit(f, cursor, offset, latch, step);
            }
        } else {
            sink_unscaled_index(f, index, offset, latch, f->values[load->ops[0]].def_inst, step);
        }
    }

    ir_block_remove(head, branch);

    if (!offset) {
        IrInst *one;

        if (ir_type_bits(f->values[index].type) != 16u) {
            IrOp cast = ir_type_bits(f->values[index].type) > 16u ? IR_TRUNC : IR_ZEXT;

            index = ir_build_cast(f, head, cast, IR_U16, AS_NONE, index)->result;
        }

        one = ir_build_const(f, head, IR_U16, 1u);
        offset = ir_build_binary(f, head, IR_SHL, IR_U16, index, one->result)->result;
    }

    lookup = ir_build_unary(f, head, IR_TABLE_LOOKUP, type, offset);
    lookup->u.lookup.bytes = bytes;
    lookup->u.lookup.size = (uint16_t)(count * 2u);
    outputs[0] = lookup->result;

    if (join->param_count == 2u) {
        IrInst *delta = ir_build_const(f, head, type, difference);

        outputs[1] = ir_build_binary(f, head, IR_ADD, type, outputs[0], delta->result)->result;
    }

    ir_build_br(f, head, join->id, outputs, join->param_count);
    ir_cfg_simplify(f);
    ir_dce(f);
    return 1;
}

int ir_fold_rom_table_selects(IrFunc *f, const Parser *p)
{
    ir_func_compute_doms(f);
    ir_func_recompute_uses(f);

    for (uint32_t i = 0; i < f->block_count; ++i) {
        IrBlock *block = f->blocks[i];

        if (block->loop_depth && block->last && block->last->op == IR_COND_BR &&
            fold_rom_select(f, p, block)) {
            return 1;
        }
    }

    return 0;
}
