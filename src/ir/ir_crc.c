// Fold 8-bit MSB-first or reflected LSB-first CRC step chains into IR_CRC8

#include "ir_backend.h"

typedef struct {
    const IrInst *test;
    const IrInst *mask;
    const IrInst *shift;
    const IrInst *polynomial;
    IrBlock *join;
    int reflected;
} CrcBitStep;

typedef struct {
    IrValId input;
    const IrInst *polynomial;
    int reflected;
} CrcInlineStep;

static const IrInst *const_operand(const IrFunc *f, const IrInst *inst)
{
    const IrInst *def = f->values[inst->ops[1]].def_inst;

    return def && def->op == IR_CONST ? def : NULL;
}

static int is_const_u64(const IrFunc *f, IrValId val, uint64_t expected)
{
    const IrInst *def = f->values[val].def_inst;

    return def && def->op == IR_CONST && def->u.imm.u64 == expected;
}

// Match (val & bit_mask) != 0 or == 0, setting inverted=1 when true means bit is clear
static int match_bit_test(const IrFunc *f, const IrInst *test, IrValId *out_state,
                          IrType *out_type, int *out_reflected, int *out_inverted,
                          const IrInst **out_mask)
{
    const IrInst *mask_inst;
    const IrInst *literal;
    IrType type;
    uint64_t high_bit;
    int inverted = 0;

    if (!test) {
        return 0;
    }

    if (test->op == IR_BOOL) {
        inverted = 0;
    } else if (test->op == IR_CMP && (test->u.cmp.pred == IR_CMP_NE || test->u.cmp.pred == IR_CMP_EQ)) {
        literal = const_operand(f, test);

        if (!literal || literal->u.imm.u64 != 0) {
            return 0;
        }

        inverted = (test->u.cmp.pred == IR_CMP_EQ);
    } else {
        return 0;
    }

    mask_inst = f->values[test->ops[0]].def_inst;

    if (!mask_inst || mask_inst->op != IR_AND) {
        return 0;
    }

    type = mask_inst->type;
    literal = const_operand(f, mask_inst);

    if ((type != IR_U16 && type != IR_U32) || !literal ||
        f->values[mask_inst->ops[0]].type != type) {
        return 0;
    }

    high_bit = 1ULL << (ir_type_bits(type) - 1u);

    if (literal->u.imm.u64 == high_bit) {
        *out_reflected = 0;
    } else if (literal->u.imm.u64 == 1ULL) {
        *out_reflected = 1;
    } else {
        return 0;
    }

    *out_state = mask_inst->ops[0];
    *out_type = type;
    *out_inverted = inverted;

    if (out_mask) {
        *out_mask = mask_inst;
    }

    return 1;
}

// Both paths shift the same state. Only the path with its tested bit set XORs the polynomial
static int match_crc_bit_step(const IrFunc *f, const IrBlock *block, CrcBitStep *step)
{
    const IrInst *branch = block->last;
    const IrBlock *clear, *set;
    const IrInst *xor_inst, *literal;
    IrValId state;
    IrType type;
    IrOp shift_op;
    int reflected = 0;
    int inverted = 0;

    if (!branch || branch->op != IR_COND_BR || branch->u.cond_br.true_args.count ||
        branch->u.cond_br.false_args.count) {
        return 0;
    }

    step->test = f->values[branch->ops[0]].def_inst;

    if (!step->test || step->test->block_id != block->id ||
        f->values[step->test->result].use_count != 1u) {
        return 0;
    }

    if (!match_bit_test(f, step->test, &state, &type, &reflected, &inverted, &step->mask)) {
        return 0;
    }

    if (step->mask->block_id != block->id || f->values[step->mask->result].use_count != 1u) {
        return 0;
    }

    clear = f->blocks[inverted ? branch->u.cond_br.true_target : branch->u.cond_br.false_target];
    set = f->blocks[inverted ? branch->u.cond_br.false_target : branch->u.cond_br.true_target];
    xor_inst = set->first;

    if (clear == set || clear->pred_count != 1u || set->pred_count != 1u ||
        clear->param_count || set->param_count || !clear->last || !set->last ||
        clear->first != clear->last || !xor_inst || xor_inst->op != IR_XOR ||
        xor_inst->type != type || xor_inst->next != set->last ||
        clear->last->op != IR_BR || set->last->op != IR_BR ||
        clear->last->u.br.target != set->last->u.br.target ||
        clear->last->u.br.args.count != 1u || set->last->u.br.args.count != 1u ||
        set->last->u.br.args.items[0] != xor_inst->result ||
        f->values[xor_inst->result].use_count != 1u) {
        return 0;
    }

    step->shift = f->values[clear->last->u.br.args.items[0]].def_inst;
    step->polynomial = const_operand(f, xor_inst);
    shift_op = reflected ? IR_LSHR : IR_SHL;

    if (!step->shift || step->shift->op != shift_op || step->shift->block_id != block->id ||
        step->shift->type != type || step->shift->ops[0] != state ||
        xor_inst->ops[0] != step->shift->result || f->values[step->shift->result].use_count != 2u ||
        !step->polynomial || step->polynomial->type != type) {
        return 0;
    }

    literal = const_operand(f, step->shift);
    step->join = f->blocks[clear->last->u.br.target];
    step->reflected = reflected;

    return literal && literal->u.imm.u64 == 1u && step->join->pred_count == 2u &&
           step->join->param_count == 1u && f->values[step->join->params[0]].type == type;
}

// Match an inline single-bit CRC step expressed via IR_SELECT or branchless mask/multiply
static int match_inline_crc_step(const IrFunc *f, const IrInst *inst, CrcInlineStep *step)
{
    IrType type;

    if (!inst || (inst->type != IR_U16 && inst->type != IR_U32)) {
        return 0;
    }

    type = inst->type;

    // Form 1: select(cond, shift ^ poly, shift) or inverted select(cond, shift, shift ^ poly)
    if (inst->op == IR_SELECT) {
        const IrInst *cond = f->values[inst->ops[0]].def_inst;
        IrValId state;
        IrType test_type;
        int reflected = 0;
        int inverted = 0;
        IrValId set_val, clear_val;
        const IrInst *xor_inst, *shift_inst, *poly;
        IrOp shift_op;

        if (!match_bit_test(f, cond, &state, &test_type, &reflected, &inverted, NULL) ||
            test_type != type) {
            return 0;
        }

        set_val = inverted ? inst->ops[2] : inst->ops[1];
        clear_val = inverted ? inst->ops[1] : inst->ops[2];
        xor_inst = f->values[set_val].def_inst;
        shift_inst = f->values[clear_val].def_inst;
        shift_op = reflected ? IR_LSHR : IR_SHL;

        if (!xor_inst || xor_inst->op != IR_XOR || !shift_inst || shift_inst->op != shift_op ||
            shift_inst->type != type || shift_inst->ops[0] != state ||
            !is_const_u64(f, shift_inst->ops[1], 1u)) {
            return 0;
        }

        if (xor_inst->ops[0] == shift_inst->result) {
            poly = const_operand(f, xor_inst);
        } else if (xor_inst->ops[1] == shift_inst->result) {
            poly = f->values[xor_inst->ops[0]].def_inst;
            poly = (poly && poly->op == IR_CONST) ? poly : NULL;
        } else {
            return 0;
        }

        if (!poly || poly->type != type) {
            return 0;
        }

        step->input = state;
        step->polynomial = poly;
        step->reflected = reflected;
        return 1;
    }

    // Form 2: shift ^ feedback, where feedback is (-(bit) & poly), (bit * poly), or select(cond, poly, 0)
    if (inst->op == IR_XOR) {
        for (unsigned side = 0; side < 2u; ++side) {
            const IrInst *shift_inst = f->values[inst->ops[side]].def_inst;
            const IrInst *fb = f->values[inst->ops[1u - side]].def_inst;
            IrValId state;
            int reflected;

            if (!shift_inst || !fb || shift_inst->type != type ||
                !is_const_u64(f, shift_inst->ops[1], 1u)) {
                continue;
            }

            if (shift_inst->op == IR_SHL) {
                reflected = 0;
            } else if (shift_inst->op == IR_LSHR) {
                reflected = 1;
            } else {
                continue;
            }

            state = shift_inst->ops[0];

            // feedback = select(cond, poly, 0)
            if (fb->op == IR_SELECT) {
                const IrInst *cond = f->values[fb->ops[0]].def_inst;
                IrValId test_state;
                IrType test_type;
                int test_reflected = 0;
                int inverted = 0;
                IrValId poly_val, zero_val;
                const IrInst *poly;

                if (match_bit_test(f, cond, &test_state, &test_type, &test_reflected, &inverted, NULL) &&
                    test_state == state && test_type == type && test_reflected == reflected) {
                    poly_val = inverted ? fb->ops[2] : fb->ops[1];
                    zero_val = inverted ? fb->ops[1] : fb->ops[2];
                    poly = f->values[poly_val].def_inst;

                    if (poly && poly->op == IR_CONST && poly->type == type &&
                        is_const_u64(f, zero_val, 0u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = reflected;
                        return 1;
                    }
                }
            }

            // feedback = mask & poly (e.g. (-(state & 1)) & poly or (0 - (state & 1)) & poly)
            if (fb->op == IR_AND) {
                for (unsigned as = 0; as < 2u; ++as) {
                    const IrInst *poly = f->values[fb->ops[as]].def_inst;
                    const IrInst *mask = f->values[fb->ops[1u - as]].def_inst;
                    const IrInst *bit_val = NULL;

                    if (!poly || poly->op != IR_CONST || poly->type != type || !mask) {
                        continue;
                    }

                    if (mask->op == IR_NEG) {
                        bit_val = f->values[mask->ops[0]].def_inst;
                    } else if (mask->op == IR_SUB && is_const_u64(f, mask->ops[0], 0u)) {
                        bit_val = f->values[mask->ops[1]].def_inst;
                    }

                    if (reflected && bit_val && bit_val->op == IR_AND &&
                        bit_val->ops[0] == state && is_const_u64(f, bit_val->ops[1], 1u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = 1;
                        return 1;
                    }

                    if (!reflected && bit_val && bit_val->op == IR_LSHR &&
                        bit_val->ops[0] == state &&
                        is_const_u64(f, bit_val->ops[1], ir_type_bits(type) - 1u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = 0;
                        return 1;
                    }

                    if (!reflected && mask->op == IR_ASHR && mask->ops[0] == state &&
                        is_const_u64(f, mask->ops[1], ir_type_bits(type) - 1u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = 0;
                        return 1;
                    }
                }
            }

            // feedback = (state & 1) * poly (reflected) or (state >> (bits-1)) * poly (MSB-first)
            if (fb->op == IR_MUL) {
                for (unsigned ms = 0; ms < 2u; ++ms) {
                    const IrInst *poly = f->values[fb->ops[ms]].def_inst;
                    const IrInst *bit_val = f->values[fb->ops[1u - ms]].def_inst;

                    if (!poly || poly->op != IR_CONST || poly->type != type || !bit_val) {
                        continue;
                    }

                    if (reflected && bit_val->op == IR_AND &&
                        bit_val->ops[0] == state && is_const_u64(f, bit_val->ops[1], 1u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = 1;
                        return 1;
                    }

                    if (!reflected && bit_val->op == IR_LSHR &&
                        bit_val->ops[0] == state &&
                        is_const_u64(f, bit_val->ops[1], ir_type_bits(type) - 1u)) {
                        step->input = state;
                        step->polynomial = poly;
                        step->reflected = 0;
                        return 1;
                    }
                }
            }
        }
    }

    return 0;
}

// An input byte XORed into the active lane (top byte for MSB-first, low byte for reflected)
// only affects the table index
static IrValId split_crc_byte(const IrFunc *f, IrValId *state, IrType type, int reflected)
{
    const IrInst *mix = f->values[*state].def_inst;

    if (!mix || mix->op != IR_XOR) {
        return IR_VAL_NONE;
    }

    for (unsigned side = 0; side < 2u; ++side) {
        const IrInst *other = f->values[mix->ops[side]].def_inst;

        if (!other || f->values[mix->ops[1u - side]].type != type) {
            continue;
        }

        if (reflected) {
            if (other->op == IR_ZEXT && f->values[other->ops[0]].type == IR_U8) {
                *state = mix->ops[1u - side];
                return other->ops[0];
            }
        } else {
            const IrInst *amount, *extend;

            if (other->op != IR_SHL || other->type != type) {
                continue;
            }

            amount = const_operand(f, other);
            extend = f->values[other->ops[0]].def_inst;

            if (amount && amount->u.imm.u64 == ir_type_bits(type) - 8u &&
                extend && extend->op == IR_ZEXT && f->values[extend->ops[0]].type == IR_U8) {
                *state = mix->ops[1u - side];
                return extend->ops[0];
            }
        }
    }

    return IR_VAL_NONE;
}

// Fold 8 straight-line inline CRC bit steps (IR_SELECT or branchless mask) in a single block
static int fold_inline_crc_chains(IrFunc *f)
{
    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *block = f->blocks[bi];

        for (IrInst *inst = block->last; inst; inst = inst->prev) {
            CrcInlineStep cur;
            const IrInst *polynomial;
            int reflected;
            IrValId cur_val;
            unsigned count;

            if (!match_inline_crc_step(f, inst, &cur)) {
                continue;
            }

            polynomial = cur.polynomial;
            reflected = cur.reflected;
            cur_val = cur.input;
            count = 1u;

            while (count < 8u) {
                const IrInst *prev_inst = f->values[cur_val].def_inst;
                CrcInlineStep prev_step;

                if (!prev_inst || prev_inst->block_id != block->id ||
                    !match_inline_crc_step(f, prev_inst, &prev_step) ||
                    prev_step.polynomial->u.imm.u64 != polynomial->u.imm.u64 ||
                    prev_step.reflected != reflected) {
                    break;
                }

                cur_val = prev_step.input;
                ++count;
            }

            if (count == 8u) {
                IrType type = inst->type;
                IrValId input = cur_val;
                IrValId byte = split_crc_byte(f, &input, type, reflected);
                IrInst *poly_const = ir_inst_create(f, IR_CONST, type, AS_NONE);
                IrInst *crc = ir_inst_create(f, IR_CRC8, type, AS_NONE);

                poly_const->u.imm.u64 = polynomial->u.imm.u64;
                ir_block_insert_before(block, inst, poly_const);
                f->values[poly_const->result].def_block = block->id;

                crc->op_count = byte != IR_VAL_NONE ? 3u : 2u;
                crc->ops[0] = input;
                crc->ops[1] = poly_const->result;

                if (byte != IR_VAL_NONE) {
                    crc->ops[2] = byte;
                }

                crc->u.crc.reflected = (uint8_t)reflected;
                ir_block_insert_before(block, inst, crc);
                f->values[crc->result].def_block = block->id;
                ir_func_replace_all_uses(f, inst->result, crc->result);
                ir_dce(f);
                return 1;
            }
        }
    }

    return 0;
}

int ir_fold_crc_shift_chains(IrFunc *f)
{
    ir_func_rebuild_cfg(f);
    ir_func_recompute_uses(f);

    if (fold_inline_crc_chains(f)) {
        return 1;
    }

    for (uint32_t bi = 0; bi < f->block_count; ++bi) {
        IrBlock *first = f->blocks[bi];
        IrBlock *block = first;
        IrValId input = IR_VAL_NONE;
        const IrInst *polynomial = NULL;
        int reflected = 0;
        unsigned count;

        for (count = 0; count < 8u; ++count) {
            CrcBitStep step;

            if (!match_crc_bit_step(f, block, &step)) {
                break;
            }

            if (count == 0u) {
                input = step.shift->ops[0];
                polynomial = step.polynomial;
                reflected = step.reflected;
            } else {
                const IrInst *inst;

                if (step.shift->ops[0] != block->params[0] ||
                    f->values[block->params[0]].use_count != 2u ||
                    step.polynomial->u.imm.u64 != polynomial->u.imm.u64 ||
                    step.reflected != reflected) {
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
            IrValId byte = split_crc_byte(f, &input, type, reflected);
            IrInst *crc;
            IrValId result;

            // The untouched bits shift normally while one byte drives all polynomial feedback
            ir_block_remove(first, first->last);
            {
                IrInst *poly_const = ir_build_const(f, first, type, polynomial->u.imm.u64);

                crc = ir_build_binary(f, first, IR_CRC8, type, input, poly_const->result);
            }
            crc->u.crc.reflected = (uint8_t)reflected;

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
