// An incoming one-word stack argument that has to live in memory can stay where the caller put it
// instead of being copied into a new frame slot

#include "ir_backend.h"
#include <stdlib.h>

// Reads that leave the slot alone
static int op_only_reads_stack(MirOp op)
{
    return op == M65_LDA || op == M65_LDX || op == M65_LDY || op == M65_CMP || op == M65_CPX ||
           op == M65_CPY || op == M65_ADC || op == M65_SBC || op == M65_AND || op == M65_ORA ||
           op == M65_EOR || op == M65_BIT;
}

// Find values whose only definition is a copy of an incoming stack word, with the slot never changed
// home_slot gets the slot id plus one, and home_store the store that makes the copy
void mir_find_param_homes(const MirFunc *mf, uint32_t *home_slot, MirInst **home_store)
{
    uint32_t nv = mf->vreg_count;
    uint32_t *defs = calloc(nv ? nv : 1u, sizeof *defs);
    uint8_t *slot_bad = calloc(mf->slot_count ? mf->slot_count : 1u, 1);
    uint32_t *slot_loads = calloc(mf->slot_count ? mf->slot_count : 1u, sizeof *slot_loads);

    if (!defs || !slot_bad || !slot_loads) {
        fputs("zicc: out of memory finding parameter homes\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (const MirInst *inst = mf->blocks[bi]->first; inst; inst = inst->next) {
            uint32_t vr;

            if (mir_inst_writes_vreg(inst, &vr)) {
                ++defs[vr];
            }

            // Anything but a plain word read could change the argument or hand out its address
            if (inst->src.kind == MOP_STACK_SLOT && inst->src.slot_id < mf->slot_count &&
                (!op_only_reads_stack(inst->op) || inst->mode != AM_STACK)) {
                slot_bad[inst->src.slot_id] = 1;
            }

            if (inst->dst.kind == MOP_STACK_SLOT && inst->dst.slot_id < mf->slot_count) {
                slot_bad[inst->dst.slot_id] = 1;
            }
        }
    }

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        for (MirInst *load = mf->blocks[bi]->first; load; load = load->next) {
            MirInst *store = load->next;
            const MirStackSlot *slot;
            uint32_t sid;

            if (load->op != M65_LDA || load->mode != AM_STACK || load->src.kind != MOP_STACK_SLOT ||
                load->src.offset != 0 || !store || store->op != M65_STA || store->src.kind != MOP_VREG) {
                continue;
            }

            sid = load->src.slot_id;
            slot = &mf->slots[sid];

            if (sid >= mf->slot_count || !slot->is_param || slot->size != 2u || slot->addr_taken) {
                continue;
            }

            ++slot_loads[sid];

            if (defs[store->src.vreg] == 1u) {
                home_slot[store->src.vreg] = sid + 1u;
                home_store[store->src.vreg] = store;
            }
        }
    }

    // A slot read into two values, or touched by anything unusual, keeps the plain copy
    for (uint32_t v = 1; v < nv; ++v) {
        if (home_slot[v] && (slot_bad[home_slot[v] - 1u] || slot_loads[home_slot[v] - 1u] != 1u)) {
            home_slot[v] = 0;
            home_store[v] = NULL;
        }
    }

    free(defs);
    free(slot_bad);
    free(slot_loads);
}

// The value now reads the argument slot directly, so its copy is not needed
void mir_drop_param_home_copy(MirFunc *mf, MirInst *store)
{
    MirInst *load = store->prev;
    int accumulator_needed = mir_accumulator_live_after(store);

    for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
        MirBlock *block = mf->blocks[bi];

        for (MirInst *inst = block->first; inst; inst = inst->next) {
            if (inst != store) {
                continue;
            }

            mir_block_remove(block, store);

            if (!accumulator_needed && load) {
                mir_block_remove(block, load);
            }

            return;
        }
    }
}
