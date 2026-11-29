// A wide value may be copied one word at a time only when its snapshots are independent

#include "../../src/ir/ir_backend.h"
#include <assert.h>
#include <stdio.h>

static void check_copy(IrType type, IrAddrSpace space, int direct_slot, unsigned source_flags,
                       unsigned dest_flags, int barrier)
{
    IrFunc *f = ir_func_create("copy_wide", IR_VOID, AS_NONE);
    IrBlock *entry = ir_func_add_block(f, "entry");
    uint8_t bytes = (uint8_t)ir_type_bytes(type);
    IrSlotId slot = ir_func_add_slot(f, "dest", bytes + 2u, 2u, type, AS_NONE);
    IrValId ptr = ir_build_slot_addr(f, entry, slot, 2)->result;
    IrValId rom = ir_build_sym_addr(f, entry, IR_PTR24, space, NULL, NULL, "table", 0, -1)->result;
    IrValId value = ir_build_load(f, entry, type, AS_NONE, rom, space, source_flags, bytes)->result;
    unsigned reads = 0, writes = 0;
    int stream = space == AS_ROM && !source_flags && !dest_flags && !barrier;
    MirFunc *mf;

    if (barrier) {
        ir_build_load(f, entry, IR_U8, AS_NONE, rom, space, IR_MEM_VOLATILE, 1);
    }

    if (direct_slot) {
        ir_build_slot_store(f, entry, slot, 2, value, dest_flags);
    } else {
        ir_build_store(f, entry, ptr, value, AS_STACK, dest_flags, bytes);
    }

    ir_build_ret(f, entry, IR_VAL_NONE);
    assert(ir_func_verify(f, stderr));
    mf = mir_isel(f, NULL, NULL, NULL);
    assert(mir_func_verify(mf, stderr));

    for (const MirInst *inst = mf->blocks[0]->first; inst; inst = inst->next) {
        if (inst->op == M65_LDA && inst->mode == AM_LONG && inst->width_req == MW_A16) {
            assert(inst->src.offset == (int32_t)reads * 2);
            assert(inst->is_volatile == !!source_flags);
            ++reads;
        }

        if (inst->op == M65_STA && inst->mode == AM_STACK && inst->src.kind == MOP_STACK_SLOT) {
            assert(inst->src.offset == (int32_t)writes * 2 + 2);
            assert(inst->is_volatile == !!dest_flags);
            ++writes;
            assert(reads == (stream ? writes : bytes / 2u));
        }
    }

    assert(reads == bytes / 2u && writes == reads);
    mir_func_destroy(mf);
    ir_func_destroy(f);
}

int main(void)
{
    check_copy(IR_U32, AS_ROM, 0, 0, 0, 0);
    check_copy(IR_U64, AS_ROM, 1, 0, 0, 0);
    check_copy(IR_F32, AS_ROM, 1, 0, 0, 0);
    check_copy(IR_F64, AS_ROM, 0, 0, 0, 0);
    check_copy(IR_U32, AS_FAR, 0, 0, 0, 0);
    check_copy(IR_U32, AS_ROM, 0, IR_MEM_VOLATILE, 0, 0);
    check_copy(IR_U64, AS_ROM, 1, 0, IR_MEM_VOLATILE, 0);
    check_copy(IR_U32, AS_ROM, 0, 0, 0, 1);
    puts("test_rom_stack_copy: OK");
    return 0;
}
