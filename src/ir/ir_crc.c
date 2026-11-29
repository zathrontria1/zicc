#include "ir_backend.h"

typedef struct {
    const IrInst *test;
    const IrInst *mask;
    const IrInst *shift;
    const IrInst *polynomial;
    IrBlock *join;
} CrcBitStep;

static const IrInst *const_operand(const IrFunc *f, const IrInst *inst)
{
    const IrInst *def = f->values[inst->ops[1]].def_inst;

    return def && def->op == IR_CONST ? def : NULL;
}

// Both paths shift the same state. Only the path with its top bit set XORs the polynomial
static int match_crc_bit_step(const IrFunc *f, const IrBlock *block, CrcBitStep *step)
{
    const IrInst *branch = block->last;
    const IrBlock *clear, *set;
    const IrInst *xor_inst, *literal;
    IrType type;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return 0;
    }

    step->test = f->values[branch->ops[0]].def_inst;

    if (!step->test || step->test->block_id != block->id || f->values[step->test->result].use_count != 1u) {
        return 0;
    }

    if (step->test->op != IR_BOOL) {
        literal = step->test->op == IR_CMP ? const_operand(f, step->test) : NULL;

        if (!literal || literal->u.imm.u64 != 0 || step->test->u.cmp.pred != IR_CMP_NE) {
            return 0;
        }
    }

    step->mask = f->values[step->test->ops[0]].def_inst;

    if (!step->mask || step->mask->op != IR_AND || step->mask->block_id != block->id ||
        f->values[step->mask->result].use_count != 1u) {
        return 0;
    }

    type = step->mask->type;
    literal = const_operand(f, step->mask);

    if ((type != IR_U16 && type != IR_U32) || !literal ||
        literal->u.imm.u64 != (1ULL << (ir_type_bits(type) - 1u)) ||
        f->values[step->mask->ops[0]].type != type) {
        return 0;
    }

    clear = f->blocks[branch->u.cond_br.false_target];
    set = f->blocks[branch->u.cond_br.true_target];
    xor_inst = set->first;

    if (clear == set || clear->pred_count != 1u || set->pred_count != 1u ||
        clear->param_count || set->param_count || !clear->last || !set->last ||
        clear->first != clear->last || !xor_inst || xor_inst->op != IR_XOR ||
        xor_inst->type != type || xor_inst->next != set->last ||
        clear->last->op != IR_BR || set->last->op != IR_BR ||
        clear->last->u.br.target != set->last->u.br.target ||
        clear->last->u.br.args.count != 1u || set->last->u.br.args.count != 1u ||
        set->last->u.br.args.items[0] != xor_inst->result || f->values[xor_inst->result].use_count != 1u) {
        return 0;
    }

    step->shift = f->values[clear->last->u.br.args.items[0]].def_inst;
    step->polynomial = const_operand(f, xor_inst);

    if (!step->shift || step->shift->op != IR_SHL || step->shift->block_id != block->id ||
        step->shift->type != type || step->shift->ops[0] != step->mask->ops[0] ||
        xor_inst->ops[0] != step->shift->result || f->values[step->shift->result].use_count != 2u ||
        !step->polynomial || step->polynomial->type != type) {
        return 0;
    }

    literal = const_operand(f, step->shift);
    step->join = f->blocks[clear->last->u.br.target];
    return literal && literal->u.imm.u64 == 1u && step->join->pred_count == 2u &&
           step->join->param_count == 1u && f->values[step->join->params[0]].type == type;
}

// An input byte XORed into the top lane only affects the table index
static IrValId split_crc_byte(const IrFunc *f, IrValId *state, IrType type)
{
    const IrInst *mix = f->values[*state].def_inst;

    if (!mix || mix->op != IR_XOR) {
        return IR_VAL_NONE;
    }

    for (unsigned side = 0; side < 2u; ++side) {
        const IrInst *shift = f->values[mix->ops[side]].def_inst;
        const IrInst *amount, *extend;

        if (!shift || shift->op != IR_SHL || shift->type != type) {
            continue;
        }

        amount = const_operand(f, shift);
        extend = f->values[shift->ops[0]].def_inst;

        if (amount && amount->u.imm.u64 == ir_type_bits(type) - 8u &&
            extend && extend->op == IR_ZEXT && f->values[extend->ops[0]].type == IR_U8 &&
            f->values[mix->ops[1u - side]].type == type) {
            *state = mix->ops[1u - side];
            return extend->ops[0];
        }
    }

    return IR_VAL_NONE;
}

int ir_fold_crc_shift_chains(IrFunc *f)
{
    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *first = f->blocks[bi];
        IrBlock *block = first;
        IrValId input = IR_VAL_NONE;
        const IrInst *polynomial = NULL;
        unsigned count;

        for (count = 0; count < 8u; ++count) {
            CrcBitStep step;

            if (!match_crc_bit_step(f, block, &step)) {
                break;
            }

            if (count == 0u) {
                input = step.shift->ops[0];
                polynomial = step.polynomial;
            } else {
                const IrInst *inst;

                if (step.shift->ops[0] != block->params[0] || f->values[block->params[0]].use_count != 2u ||
                    step.polynomial != polynomial) {
                    break;
                }

                // The skipped join can do only this bit step and cannot feed another reader
                for (inst = block->first; inst != block->last; inst = inst->next) {
                    if (inst != step.test && inst != step.mask && inst != step.shift) {
                        break;
                    }
                }

                if (inst != block->last) {
                    break;
                }
            }

            block = step.join;
        }

        if (count == 8u && block != first) {
            IrType type = f->values[input].type;
            IrValId byte = split_crc_byte(f, &input, type);
            IrInst *crc;
            IrValId result;

            // The low bits shift normally. The top byte determines all polynomial feedback
            ir_block_remove(first, first->last);
            crc = ir_build_binary(f, first, IR_CRC8, type, input, polynomial->result);

            if (byte != IR_VAL_NONE) {
                crc->op_count = 3u;
                crc->ops[2] = byte;
            }

            result = crc->result;
            ir_build_br(f, first, block->id, &result, 1u);
            ir_cfg_simplify(f);
            ir_dce(f);
            return 1;
        }
    }

    return 0;
}
