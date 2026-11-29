// Pack arguments of private functions after call operands have been evaluated

#include "ir_backend.h"
#include <stdlib.h>

static void plan_layout(IrPrivateAbi *abi, IrFunc *ir, const Parser *p)
{
    unsigned uses[MAX_PARAMETERS] = {0};
    unsigned word[MAX_PARAMETERS];
    unsigned words = 0;
    unsigned count = 0;
    unsigned original_count = (unsigned)ir->symbol->param_count;

    for (unsigned i = 0; i < ir->slot_count; ++i) {
        if (ir->slots[i].uses_incoming_stack) {
            return;
        }
    }

    ir_mem2reg(ir);
    ir_dce(ir);

    for (unsigned i = 0; i < ir->block_count; ++i) {
        for (const IrInst *inst = ir->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_PARAM) {
                uses[inst->u.param.index] = ir->values[inst->result].use_count;
            }
        }
    }

    for (unsigned i = 0; i < original_count; ++i) {
        if (uses[i] && ast_reg_width(p, ir_private_argument_type(ir->ast_func, i)) == 2) {
            word[words++] = i;
        }
    }

    // Keep the first live word in X and place the most-used remaining word in A
    if (words) {
        abi->source_index[count++] = (uint8_t)word[0];

        if (words > 1) {
            unsigned best = word[1];

            for (unsigned i = 2; i < words; ++i) {
                if (uses[word[i]] > uses[best]) {
                    best = word[i];
                }
            }

            abi->source_index[count++] = (uint8_t)best;
        }
    }

    for (unsigned i = 0; i < original_count; ++i) {
        if (uses[i] && (!words || i != abi->source_index[0]) &&
            (words < 2 || i != abi->source_index[1])) {
            abi->source_index[count++] = (uint8_t)i;
        }
    }

    abi->count = (uint8_t)count;
    abi->active = count != original_count;

    for (unsigned i = 0; i < count; ++i) {
        if (abi->source_index[i] != i || ir_private_argument_is_near(ir->ast_func, i)) {
            abi->active = 1;
            break;
        }
    }
}

void ir_plan_private_abi(Parser *p)
{
    if (p->no_body_optimizations || p->no_strength_reduction || p->runtime_objects) {
        return;
    }

    for (Function *fn = p->functions; fn; fn = fn->next) {
        char reason[128];
        IrFunc *ir;

        if (!fn->ipa_internal || fn->has_bank_entries) {
            continue;
        }

        ir = ir_lower_inlined_function(p, fn, reason, sizeof reason);

        if (ir) {
            ir_apply_private_arguments(ir, 1);
            plan_layout(&fn->private_abi, ir, p);
            ir_func_destroy(ir);
        }
    }
}

static const Function *find_packed_callee(const Parser *p, const Symbol *callee)
{
    if (!callee || !callee->internal) {
        return NULL;
    }

    for (const Function *fn = p->functions; fn; fn = fn->next) {
        if (fn->symbol == callee) {
            return fn->private_abi.active ? fn : NULL;
        }
    }

    return NULL;
}

static IrValId call_near_argument(IrFunc *ir, IrBlock *block, IrInst *call, IrValId arg)
{
    const IrInst *def = ir->values[arg].def_inst;
    IrInst *near;

    if (def && def->op == IR_NEAR_TO_FAR) {
        return def->ops[0];
    }

    near = ir_inst_create(ir, IR_FAR_TO_NEAR, IR_PTR16, AS_NEAR);
    near->ops[0] = arg;
    near->op_count = 1;
    ir_block_insert_before(block, call, near);
    ir->values[near->result].def_block = block->id;
    return near->result;
}

static void pack_call(IrFunc *ir, IrBlock *block, IrInst *call, const Function *callee)
{
    const IrPrivateAbi *abi = &callee->private_abi;
    IrValId values[MAX_PARAMETERS];
    uint32_t sizes[MAX_PARAMETERS];

    if (call->u.call.args.count != (unsigned)call->u.call.callee->param_count) {
        fprintf(stderr, "zicc: cannot pack arguments for '%s' in '%s'\n",
                call->u.call.callee->asm_name, ir->name);
        exit(EXIT_FAILURE);
    }

    for (unsigned i = 0; i < abi->count; ++i) {
        unsigned source = abi->source_index[i];

        values[i] = call->u.call.args.items[source];
        sizes[i] = call->u.call.arg_sizes ? call->u.call.arg_sizes[source] : 0;

        if (ir_private_argument_is_near(callee, source)) {
            values[i] = call_near_argument(ir, block, call, values[i]);
        }
    }

    for (unsigned i = 0; i < abi->count; ++i) {
        call->u.call.args.items[i] = values[i];

        if (call->u.call.arg_types) {
            call->u.call.arg_types[i] = ir->values[values[i]].type;
        }

        if (call->u.call.arg_sizes) {
            call->u.call.arg_sizes[i] = sizes[i];
        }
    }

    call->u.call.args.count = abi->count;
    call->u.call.fixed_param_count = abi->count;
    call->u.call.source_call = NULL;
}

static void pack_parameters(IrFunc *ir, const IrPrivateAbi *abi)
{
    int positions[MAX_PARAMETERS];

    for (unsigned i = 0; i < (unsigned)ir->symbol->param_count; ++i) {
        positions[i] = -1;
    }

    for (unsigned i = 0; i < abi->count; ++i) {
        positions[abi->source_index[i]] = (int)i;
    }

    for (unsigned i = 0; i < ir->slot_count; ++i) {
        IrSlot *slot = &ir->slots[i];

        if (slot->is_param) {
            slot->param_index = positions[slot->param_index];
            slot->is_param = slot->param_index >= 0;
        }
    }

    for (unsigned i = 0; i < ir->block_count; ++i) {
        for (IrInst *inst = ir->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_PARAM) {
                int position = positions[inst->u.param.index];

                if (position >= 0) {
                    inst->u.param.index = (uint32_t)position;
                } else {
                    inst->op = IR_UNDEF;
                }
            }
        }
    }
}

void ir_apply_private_abi(IrFunc *ir, const Parser *p)
{
    int changed = 0;

    for (unsigned i = 0; i < ir->block_count; ++i) {
        IrBlock *block = ir->blocks[i];

        for (IrInst *inst = block->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL && inst->u.call.callee_val == IR_VAL_NONE) {
                const Function *callee = find_packed_callee(p, inst->u.call.callee);

                if (callee) {
                    pack_call(ir, block, inst, callee);
                    changed = 1;
                }
            }
        }
    }

    if (ir->ast_func->private_abi.active) {
        pack_parameters(ir, &ir->ast_func->private_abi);
        changed = 1;
    }

    if (changed) {
        ir_dce(ir);
    }
}
