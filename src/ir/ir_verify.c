// Mechanical ZIR verifier checking CFG, types, block args, and SSA dominance

#include "ir.h"
#include <stdarg.h>
#include <stdlib.h>

typedef struct {
    FILE *err;
    const IrFunc *func;
    int errors;
} IrVerifier;

static void v_error(IrVerifier *v, const char *fmt, ...)
{
    va_list args;

    ++v->errors;

    if (!v->err) {
        return;
    }

    fprintf(v->err, "zir verify error in %s: ", v->func->name);
    va_start(args, fmt);
    vfprintf(v->err, fmt, args);
    va_end(args);
    fputc('\n', v->err);
}

static int check_val_exists(IrVerifier *v, IrValId vid, IrBlockId use_block, const char *what)
{
    const IrValue *val;

    if (vid == IR_VAL_NONE || vid >= v->func->value_count) {
        v_error(v, "bb%u: %s references invalid value v%u", use_block, what, vid);
        return 0;
    }

    val = &v->func->values[vid];

    if (val->def_block >= v->func->block_count) {
        v_error(v, "bb%u: %s references value v%u with invalid def block %u",
                use_block, what, vid, val->def_block);
        return 0;
    }

    return 1;
}

static void check_branch_args(IrVerifier *v, IrBlockId src_bid, IrBlockId dst_bid,
                              const IrValList *args)
{
    const IrBlock *dst;
    uint32_t i;

    if (dst_bid >= v->func->block_count) {
        v_error(v, "bb%u: branch targets invalid block bb%u", src_bid, dst_bid);
        return;
    }

    dst = v->func->blocks[dst_bid];

    if (args->count != dst->param_count) {
        v_error(v, "bb%u -> bb%u: arg count %u does not match param count %u",
                src_bid, dst_bid, args->count, dst->param_count);
        return;
    }

    for (i = 0; i < args->count; ++i) {
        IrValId arg_id = args->items[i];
        IrValId param_id = dst->params[i];

        if (!check_val_exists(v, arg_id, src_bid, "branch arg")) {
            continue;
        }

        if (v->func->values[arg_id].type != v->func->values[param_id].type) {
            v_error(v, "bb%u -> bb%u: arg %u type %s does not match param type %s",
                    src_bid, dst_bid, i,
                    ir_type_name(v->func->values[arg_id].type),
                    ir_type_name(v->func->values[param_id].type));
        }
    }
}

static void check_dom_use(IrVerifier *v, IrValId vid, IrBlockId use_bid,
                          uint32_t use_order, const uint32_t *inst_order)
{
    const IrValue *val;

    if (vid == IR_VAL_NONE || vid >= v->func->value_count) {
        return;
    }

    if (!v->func->blocks[use_bid]->reachable) {
        return;
    }

    val = &v->func->values[vid];

    if (val->def_block == use_bid) {
        if (!val->is_param && val->def_inst) {
            uint32_t def_ord = inst_order[val->def_inst->id];

            if (def_ord >= use_order) {
                v_error(v, "bb%u: value v%u used before its definition in the same block",
                        use_bid, vid);
            }
        }

        return;
    }

    if (!ir_block_dominates(v->func, val->def_block, use_bid)) {
        v_error(v, "bb%u: value v%u defined in bb%u does not dominate use",
                use_bid, vid, val->def_block);
    }
}

static void verify_inst_types(IrVerifier *v, const IrBlock *b, const IrInst *inst)
{
    uint8_t k;

    for (k = 0; k < inst->op_count; ++k) {
        check_val_exists(v, inst->ops[k], b->id, ir_op_name(inst->op));
    }

    switch (inst->op) {
    case IR_ADD:
    case IR_SUB:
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
        if (inst->op_count != 2) {
            v_error(v, "bb%u: %s expects 2 operands", b->id, ir_op_name(inst->op));
        } else if (!ir_type_is_int(inst->type)) {
            v_error(v, "bb%u: %s requires integer result type, got %s",
                    b->id, ir_op_name(inst->op), ir_type_name(inst->type));
        }

        break;
    case IR_PACK_MUL_COEFF:
        if (inst->op_count != 2u || inst->type != IR_U16 ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            v->func->values[inst->ops[0]].type != IR_I16 ||
            !v->func->values[inst->ops[1]].def_inst ||
            v->func->values[inst->ops[1]].def_inst->op != IR_CONST ||
            v->func->values[inst->ops[1]].def_inst->u.imm.u64 > 1u) {
            v_error(v, "bb%u: pack_mul_coeff requires a signed word and a lane", b->id);
        }

        break;
    case IR_PACKED_MUL:
        if (inst->op_count != 3u || inst->type != IR_U16 ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            inst->ops[2] >= v->func->value_count ||
            ir_type_bytes(v->func->values[inst->ops[0]].type) != 1u ||
            v->func->values[inst->ops[1]].type != IR_U16 ||
            !v->func->values[inst->ops[2]].def_inst ||
            v->func->values[inst->ops[2]].def_inst->op != IR_CONST ||
            v->func->values[inst->ops[2]].def_inst->u.imm.u64 > 1u) {
            v_error(v, "bb%u: packed_mul requires a byte, a packed word and a lane", b->id);
        }

        break;
    case IR_USUB_SAT:
        if (inst->op_count != 2u ||
            (inst->type != IR_U8 && inst->type != IR_U16 && inst->type != IR_I16)) {
            v_error(v, "bb%u: usub_sat requires two operands and a byte or word result", b->id);
        }

        break;
    case IR_POPCOUNT8:
        if (inst->op_count != 1u || ir_type_bytes(inst->type) != 2u ||
            !ir_type_is_int(inst->type) || inst->ops[0] >= v->func->value_count ||
            v->func->values[inst->ops[0]].type != IR_U8) {
            v_error(v, "bb%u: popcount8 requires an unsigned byte and a word result", b->id);
        }

        break;
    case IR_CRC8:
        if ((inst->op_count != 2u && inst->op_count != 3u) ||
            (inst->type != IR_U16 && inst->type != IR_U32) ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            v->func->values[inst->ops[0]].type != inst->type ||
            v->func->values[inst->ops[1]].type != inst->type ||
            !v->func->values[inst->ops[1]].def_inst ||
            v->func->values[inst->ops[1]].def_inst->op != IR_CONST ||
            (inst->op_count == 3u && (inst->ops[2] >= v->func->value_count ||
             v->func->values[inst->ops[2]].type != IR_U8))) {
            v_error(v, "bb%u: crc8 requires a word or long and a constant polynomial", b->id);
        }

        break;
    case IR_TABLE_LOOKUP: {
        unsigned count = (unsigned)inst->u.lookup.mask + 1u;
        IrType input = inst->ops[0] < v->func->value_count
            ? v->func->values[inst->ops[0]].type : IR_VOID;

        if (inst->op_count != 1u || !ir_type_is_int(input) || ir_type_bits(input) < 8u ||
            ir_type_bits(input) > 16u || !ir_type_is_int(inst->type) ||
            ir_type_bits(inst->type) < 8u || ir_type_bits(inst->type) > 16u ||
            !inst->u.lookup.bytes || !inst->u.lookup.size || inst->u.lookup.size > 256u ||
            inst->u.lookup.size % ir_type_bytes(inst->type) ||
            (inst->u.lookup.mask && ((count & (count - 1u)) ||
             count * ir_type_bytes(inst->type) != inst->u.lookup.size)) ||
            (!inst->u.lookup.mask && ir_type_bits(input) != 16u)) {
            v_error(v, "bb%u: table_lookup requires a masked index or word offset into a small table", b->id);
        }

        break;
    }
    case IR_FADD:
    case IR_FSUB:
    case IR_FMUL:
    case IR_FDIV:
        if (inst->op_count != 2 || !ir_type_is_float(inst->type)) {
            v_error(v, "bb%u: %s requires 2 float operands", b->id, ir_op_name(inst->op));
        }

        break;
    case IR_CMP:
        if (inst->op_count != 2 || inst->type != IR_I1) {
            v_error(v, "bb%u: cmp requires 2 operands and i1 result", b->id);
        }

        break;
    case IR_SELECT:
        if (inst->op_count != 3) {
            v_error(v, "bb%u: select requires 3 operands", b->id);
        } else if (inst->ops[0] < v->func->value_count &&
                   !ir_type_is_int(v->func->values[inst->ops[0]].type)) {
            v_error(v, "bb%u: select condition must be integer", b->id);
        }

        break;
    case IR_PTR_DIFF:
        if (inst->op_count != 2u || inst->type != IR_I16 ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            v->func->values[inst->ops[0]].type != IR_PTR16 || v->func->values[inst->ops[1]].type != IR_PTR16) {
            v_error(v, "bb%u: ptr_diff requires two near pointers and a signed word result", b->id);
        }

        break;
    case IR_PTR_ADD:
        if (inst->op_count < 1 || !ir_type_is_ptr(inst->type)) {
            v_error(v, "bb%u: ptr_add requires pointer result", b->id);
        }

        break;
    case IR_LOAD:
        if (inst->op_count != 1 || inst->result == IR_VAL_NONE) {
            v_error(v, "bb%u: load requires 1 pointer operand and non-void result", b->id);
        } else if (inst->ops[0] < v->func->value_count &&
                   !ir_type_is_ptr(v->func->values[inst->ops[0]].type)) {
            v_error(v, "bb%u: load address v%u is not a pointer", b->id, inst->ops[0]);
        }

        break;
    case IR_STORE:
        if (inst->op_count != 2 || inst->result != IR_VAL_NONE) {
            v_error(v, "bb%u: store requires 2 operands and void result", b->id);
        } else if (inst->ops[0] < v->func->value_count &&
                   !ir_type_is_ptr(v->func->values[inst->ops[0]].type)) {
            v_error(v, "bb%u: store address v%u is not a pointer", b->id, inst->ops[0]);
        }

        break;
    case IR_MEMCPY:
        if ((inst->op_count != 2u && inst->op_count != 3u) || inst->type != IR_VOID) {
            v_error(v, "bb%u: memcpy requires two addresses and an optional byte count", b->id);
        } else if (inst->op_count == 3u &&
                   (inst->u.copy.dst_as != AS_NEAR || inst->u.copy.is_volatile ||
                    inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
                    inst->ops[2] >= v->func->value_count ||
                    v->func->values[inst->ops[0]].type != IR_PTR16 ||
                    v->func->values[inst->ops[2]].type != IR_U16 ||
                    !((inst->u.copy.src_as == AS_ROM && inst->u.copy.src_bank_symbol &&
                       v->func->values[inst->ops[1]].type == IR_PTR24) ||
                      (inst->u.copy.src_as == AS_NEAR &&
                       v->func->values[inst->ops[1]].type == IR_PTR16)))) {
            v_error(v, "bb%u: counted byte copy requires a near destination, near or ROM source and unsigned word count",
                    b->id);
        }

        break;
    case IR_MEMSET:
        if (inst->op_count != 3u || inst->type != IR_VOID ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            inst->ops[2] >= v->func->value_count || v->func->values[inst->ops[0]].type != IR_PTR16 ||
            v->func->values[inst->ops[0]].addr_space != AS_NEAR || v->func->values[inst->ops[1]].type != IR_U8 ||
            (v->func->values[inst->ops[2]].type != IR_U16 && v->func->values[inst->ops[2]].type != IR_I16)) {
            v_error(v, "bb%u: memset requires a near pointer, byte value and word count", b->id);
        }

        break;
    case IR_ADJACENT_BYTE_PASS:
        if (inst->op_count != 2u || inst->type != IR_VOID ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            v->func->values[inst->ops[0]].type != IR_PTR16 ||
            v->func->values[inst->ops[0]].addr_space != AS_NEAR ||
            !v->func->values[inst->ops[0]].def_inst ||
            v->func->values[inst->ops[0]].def_inst->op != IR_SYM_ADDR ||
            (v->func->values[inst->ops[1]].type != IR_U16 && v->func->values[inst->ops[1]].type != IR_I16)) {
            v_error(v, "bb%u: adjacent byte pass requires a near symbol and a word count", b->id);
        }

        break;
    case IR_BYTE_SUM:
        if (inst->op_count != 3u || inst->type != IR_U16 ||
            inst->ops[0] >= v->func->value_count || inst->ops[1] >= v->func->value_count ||
            inst->ops[2] >= v->func->value_count || v->func->values[inst->ops[0]].type != IR_PTR16 ||
            v->func->values[inst->ops[0]].addr_space != AS_NEAR ||
            v->func->values[inst->ops[1]].type != IR_U16 || v->func->values[inst->ops[2]].type != IR_U16 ||
            !v->func->values[inst->ops[0]].def_inst || v->func->values[inst->ops[0]].def_inst->op != IR_SYM_ADDR) {
            v_error(v, "bb%u: byte sum requires a near symbol, word count and word seed", b->id);
        }

        break;
    case IR_SLOT_ADDR:
    case IR_SLOT_LOAD:
    case IR_SLOT_STORE:
        if (inst->u.slot.slot_id >= v->func->slot_count) {
            v_error(v, "bb%u: %s references invalid slot $%u",
                    b->id, ir_op_name(inst->op), inst->u.slot.slot_id);
        }

        break;
    case IR_CALL: {
        uint32_t i;

        if (inst->u.call.callee_val != IR_VAL_NONE) {
            check_val_exists(v, inst->u.call.callee_val, b->id, "indirect callee");
        }

        if (inst->u.call.sret_ptr != IR_VAL_NONE) {
            check_val_exists(v, inst->u.call.sret_ptr, b->id, "call sret_ptr");
        }

        for (i = 0; i < inst->u.call.args.count; ++i) {
            check_val_exists(v, inst->u.call.args.items[i], b->id, "call arg");
        }

        break;
    }
    case IR_BR:
        check_branch_args(v, b->id, inst->u.br.target, &inst->u.br.args);
        break;
    case IR_COND_BR:
        if (inst->op_count != 1) {
            v_error(v, "bb%u: cond_br requires 1 condition operand", b->id);
        }

        check_branch_args(v, b->id, inst->u.cond_br.true_target, &inst->u.cond_br.true_args);
        check_branch_args(v, b->id, inst->u.cond_br.false_target, &inst->u.cond_br.false_args);
        break;
    case IR_SWITCH: {
        uint32_t i;

        if (inst->u.sw.default_target >= v->func->block_count) {
            v_error(v, "bb%u: switch default targets invalid block bb%u",
                    b->id, inst->u.sw.default_target);
        }

        for (i = 0; i < inst->u.sw.case_count; ++i) {
            if (inst->u.sw.cases[i].target >= v->func->block_count) {
                v_error(v, "bb%u: switch case %u targets invalid block bb%u",
                        b->id, i, inst->u.sw.cases[i].target);
            }
        }

        break;
    }
    case IR_RET:
        if (v->func->ret_type == IR_VOID && !v->func->has_sret) {
            if (inst->op_count != 0) {
                v_error(v, "bb%u: void function returns a value", b->id);
            }
        } else if (v->func->ret_type != IR_VOID) {
            if (inst->op_count != 1) {
                v_error(v, "bb%u: non-void function returns without a value", b->id);
            } else if (inst->ops[0] < v->func->value_count &&
                       v->func->values[inst->ops[0]].type != v->func->ret_type) {
                v_error(v, "bb%u: return value type %s does not match function return type %s",
                        b->id,
                        ir_type_name(v->func->values[inst->ops[0]].type),
                        ir_type_name(v->func->ret_type));
            }
        }

        break;
    default:
        break;
    }
}

int ir_func_verify(IrFunc *f, FILE *err)
{
    IrVerifier v;
    uint32_t bi;
    uint32_t *inst_order = NULL;

    v.err = err;
    v.func = f;
    v.errors = 0;

    if (!f) {
        return 0;
    }

    if (f->block_count == 0) {
        v_error(&v, "function has no basic blocks");
        return 0;
    }

    if (f->blocks[0]->param_count != 0) {
        v_error(&v, "entry block bb0 must have 0 block parameters");
    }

    // Check linked-list structure, terminators, and instruction typing
    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;
        const IrInst *prev = NULL;
        uint32_t count = 0;

        if (!b) {
            v_error(&v, "block slot %u is NULL", bi);
            continue;
        }

        if (b->id != bi) {
            v_error(&v, "block at index %u has mismatched id %u", bi, b->id);
        }

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->prev != prev) {
                v_error(&v, "bb%u: broken prev link at inst %u", bi, inst->id);
            }

            if (inst->block_id != bi) {
                v_error(&v, "bb%u: inst %u has mismatched block_id %u",
                        bi, inst->id, inst->block_id);
            }

            if (ir_op_is_terminator(inst->op) && inst->next != NULL) {
                v_error(&v, "bb%u: terminator %s is not the last instruction",
                        bi, ir_op_name(inst->op));
            }

            if (inst->result != IR_VAL_NONE) {
                if (inst->result >= f->value_count ||
                    f->values[inst->result].def_inst != inst ||
                    f->values[inst->result].def_block != bi) {
                    v_error(&v, "bb%u: inst %u result v%u metadata mismatch",
                            bi, inst->id, inst->result);
                }
            }

            verify_inst_types(&v, b, inst);
            prev = inst;
            ++count;
        }

        if (prev != b->last) {
            v_error(&v, "bb%u: b->last does not match list tail", bi);
        }

        if (count != b->inst_count) {
            v_error(&v, "bb%u: inst_count %u does not match actual count %u",
                    bi, b->inst_count, count);
        }

        if (!b->last || !ir_op_is_terminator(b->last->op)) {
            v_error(&v, "bb%u: block does not end with a terminator", bi);
        }
    }

    if (v.errors > 0) {
        return 0;
    }

    // Rebuild CFG and dominators to check SSA dominance on all reachable uses
    ir_func_compute_doms(f);
    inst_order = calloc((size_t)f->next_inst_id + 1u, sizeof *inst_order);

    if (!inst_order) {
        return 0;
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;
        uint32_t ord = 1;

        for (inst = b->first; inst; inst = inst->next) {
            if (inst->id <= f->next_inst_id) {
                inst_order[inst->id] = ord++;
            }
        }
    }

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrBlock *b = f->blocks[bi];
        const IrInst *inst;

        if (!b->reachable) {
            continue;
        }

        for (inst = b->first; inst; inst = inst->next) {
            uint32_t ord = inst_order[inst->id];
            uint8_t k;
            uint32_t a;

            for (k = 0; k < inst->op_count; ++k) {
                check_dom_use(&v, inst->ops[k], bi, ord, inst_order);
            }

            if (inst->op == IR_CALL) {
                if (inst->u.call.callee_val != IR_VAL_NONE) {
                    check_dom_use(&v, inst->u.call.callee_val, bi, ord, inst_order);
                }

                if (inst->u.call.sret_ptr != IR_VAL_NONE) {
                    check_dom_use(&v, inst->u.call.sret_ptr, bi, ord, inst_order);
                }

                for (a = 0; a < inst->u.call.args.count; ++a) {
                    check_dom_use(&v, inst->u.call.args.items[a], bi, ord, inst_order);
                }
            } else if (inst->op == IR_BR) {
                for (a = 0; a < inst->u.br.args.count; ++a) {
                    check_dom_use(&v, inst->u.br.args.items[a], bi, ord, inst_order);
                }
            } else if (inst->op == IR_COND_BR) {
                for (a = 0; a < inst->u.cond_br.true_args.count; ++a) {
                    check_dom_use(&v, inst->u.cond_br.true_args.items[a], bi, ord, inst_order);
                }

                for (a = 0; a < inst->u.cond_br.false_args.count; ++a) {
                    check_dom_use(&v, inst->u.cond_br.false_args.items[a], bi, ord, inst_order);
                }
            }
        }
    }

    free(inst_order);
    return v.errors == 0;
}
