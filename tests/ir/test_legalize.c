// Unit tests for ZIR legalization (switch lowering and bitfield get/set)

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void test_switch_lowering(void)
{
    IrFunc *f = ir_func_create("sw_test", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrBlock *c0 = ir_func_add_block(f, "c0");
    IrBlock *c1 = ir_func_add_block(f, "c1");
    IrBlock *c2 = ir_func_add_block(f, "c2");
    IrBlock *def = ir_func_add_block(f, "def");
    IrValId x = ir_build_param(f, entry, IR_I16, AS_NONE, 0)->result;
    IrInst *sw = ir_build_switch(f, entry, x, def->id);
    uint32_t bi;

    ir_switch_add_case(f, sw, 10, c0->id);
    ir_switch_add_case(f, sw, -5, c1->id);
    ir_switch_add_case(f, sw, 2, c2->id);

    ir_build_ret(f, c0, ir_build_const(f, c0, IR_I16, 100)->result);
    ir_build_ret(f, c1, ir_build_const(f, c1, IR_I16, 200)->result);
    ir_build_ret(f, c2, ir_build_const(f, c2, IR_I16, 300)->result);
    ir_build_ret(f, def, ir_build_const(f, def, IR_I16, 0)->result);

    assert(ir_func_verify(f, stderr));

    ir_legalize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // No IR_SWITCH instructions should remain after legalization
    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            assert(inst->op != IR_SWITCH);
        }
    }

    ir_func_destroy(f);
}

static void test_bitfield_lowering(void)
{
    IrFunc *f = ir_func_create("bf_test", IR_I16, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    IrValId ptr = ir_build_param(f, entry, IR_PTR16, AS_NEAR, 0)->result;
    IrValId v = ir_build_param(f, entry, IR_I16, AS_NONE, 1)->result;
    IrInst *set_inst;
    IrInst *get_inst;
    uint32_t bi;

    set_inst = ir_inst_create(f, IR_BITFIELD_SET, IR_I16, AS_NONE);
    set_inst->ops[0] = ptr;
    set_inst->ops[1] = v;
    set_inst->op_count = 2;
    set_inst->u.bitfield.bit_shift = 3;
    set_inst->u.bitfield.bit_width = 5;
    set_inst->u.bitfield.storage_type = IR_U16;
    set_inst->u.bitfield.is_signed = 1;
    set_inst->u.bitfield.mem_flags = IR_MEM_NONE;
    ir_block_append(entry, set_inst);
    f->values[set_inst->result].def_block = entry->id;

    get_inst = ir_inst_create(f, IR_BITFIELD_GET, IR_I16, AS_NONE);
    get_inst->ops[0] = ptr;
    get_inst->op_count = 1;
    get_inst->u.bitfield.bit_shift = 3;
    get_inst->u.bitfield.bit_width = 5;
    get_inst->u.bitfield.storage_type = IR_U16;
    get_inst->u.bitfield.is_signed = 1;
    get_inst->u.bitfield.mem_flags = IR_MEM_NONE;
    ir_block_append(entry, get_inst);
    f->values[get_inst->result].def_block = entry->id;

    ir_build_ret(f, entry, get_inst->result);

    assert(ir_func_verify(f, stderr));

    ir_legalize(f, NULL);

    assert(ir_func_verify(f, stderr));

    // No IR_BITFIELD_GET/SET instructions should remain after legalization
    for (bi = 0; bi < f->block_count; ++bi) {
        const IrInst *inst;

        for (inst = f->blocks[bi]->first; inst; inst = inst->next) {
            assert(inst->op != IR_BITFIELD_GET && inst->op != IR_BITFIELD_SET);
        }
    }

    ir_func_destroy(f);
}

int main(void)
{
    test_switch_lowering();
    test_bitfield_lowering();
    puts("test_legalize: OK");
    return 0;
}
