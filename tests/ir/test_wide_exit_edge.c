// Unit test for ir_loops_optimize: removing a zero-trip loop keeps every exit edge argument

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

enum { EXIT_ARGS = 17 };

// A loop that never runs, whose exit edge passes 17 values and returns the last one
static void check_zero_trip_exit(void)
{
    IrFunc *f = ir_func_create("zero_trip_exit", IR_U16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *hdr = ir_func_add_block(f, "hdr");
    IrBlock *body = ir_func_add_block(f, "body");
    IrBlock *exit_bb = ir_func_add_block(f, "exit");
    IrValId exit_args[EXIT_ARGS];
    IrValId exit_params[EXIT_ARGS];
    IrValId start;
    IrValId iv;
    IrValId limit;
    IrValId cmp;
    IrValId one;
    IrValId next;
    IrValId returned = IR_VAL_NONE;
    const IrInst *def;
    uint32_t i;
    uint32_t bi;

    for (i = 0; i < EXIT_ARGS; ++i) {
        exit_args[i] = ir_build_param(f, entry, IR_U16, AS_NONE, i)->result;
        exit_params[i] = ir_block_add_param(f, exit_bb, IR_U16, AS_NONE);
    }

    iv = ir_block_add_param(f, hdr, IR_U16, AS_NONE);
    start = ir_build_const(f, entry, IR_U16, 5)->result;
    ir_build_br(f, entry, hdr->id, &start, 1);

    // The counter starts at the limit, so the body runs zero times
    limit = ir_build_const(f, hdr, IR_U16, 5)->result;
    cmp = ir_build_cmp(f, hdr, IR_CMP_ULT, iv, limit)->result;
    ir_build_cond_br(f, hdr, cmp, body->id, NULL, 0, exit_bb->id, exit_args, EXIT_ARGS);

    one = ir_build_const(f, body, IR_U16, 1)->result;
    next = ir_build_binary(f, body, IR_ADD, IR_U16, iv, one)->result;
    ir_build_br(f, body, hdr->id, &next, 1);

    ir_build_ret(f, exit_bb, exit_params[EXIT_ARGS - 1]);

    assert(ir_func_verify(f, stderr));

    ir_loops_optimize(f, NULL);

    assert(ir_func_verify(f, stderr));

    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *last = f->blocks[bi]->last;

        if (last && last->op == IR_RET) {
            returned = last->ops[0];
        }
    }

    // Follow the exit parameter back through the one remaining edge
    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *last = f->blocks[bi]->last;

        if (returned == exit_params[EXIT_ARGS - 1] && last && last->op == IR_BR &&
            last->u.br.target == exit_bb->id) {
            assert(last->u.br.args.count == EXIT_ARGS);
            returned = last->u.br.args.items[EXIT_ARGS - 1];
            break;
        }
    }

    // The function must still return its last parameter
    assert(returned != IR_VAL_NONE && returned < f->value_count);
    def = f->values[returned].def_inst;
    assert(def && def->op == IR_PARAM);
    assert(returned == exit_args[EXIT_ARGS - 1]);
    ir_func_destroy(f);
}

int main(void)
{
    check_zero_trip_exit();
    puts("test_wide_exit_edge: OK");
    return 0;
}
