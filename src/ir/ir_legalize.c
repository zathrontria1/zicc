// ZIR legalization: switch dispatch trees and bitfield load/store lowering

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

static void sort_switch_cases(IrSwitchCase *cases, uint32_t count, int is_signed)
{
    uint32_t i;

    for (i = 1; i < count; ++i) {
        IrSwitchCase key = cases[i];
        uint32_t j = i;

        while (j > 0) {
            int gt = is_signed ? (cases[j - 1u].value > key.value)
                               : ((uint64_t)cases[j - 1u].value > (uint64_t)key.value);

            if (!gt) {
                break;
            }

            cases[j] = cases[j - 1u];
            --j;
        }

        cases[j] = key;
    }
}

typedef struct {
    int64_t lo;
    int64_t hi;
    IrBlockId target;
} SwitchRange;

static uint32_t coalesce_switch_ranges(const IrSwitchCase *cases, uint32_t count, int is_signed,
                                       SwitchRange *out)
{
    uint32_t n = 0;
    uint32_t i;

    for (i = 0; i < count; ++i) {
        if (n > 0 && out[n - 1u].target == cases[i].target) {
            int adjacent = is_signed ? (cases[i].value == out[n - 1u].hi + 1)
                                     : ((uint64_t)cases[i].value == (uint64_t)out[n - 1u].hi + 1ULL);

            if (adjacent) {
                out[n - 1u].hi = cases[i].value;
                continue;
            }
        }

        out[n].lo = cases[i].value;
        out[n].hi = cases[i].value;
        out[n].target = cases[i].target;
        ++n;
    }

    return n;
}

static IrValId emit_range_check(IrFunc *f, IrBlock *cur, IrValId val, IrType vt,
                                const SwitchRange *r)
{
    if (r->lo == r->hi) {
        IrInst *c = ir_build_const(f, cur, vt, (uint64_t)r->lo);

        return ir_build_cmp(f, cur, IR_CMP_EQ, val, c->result)->result;
    }

    {
        uint64_t span = (uint64_t)r->hi - (uint64_t)r->lo;
        IrValId shifted = val;

        if (r->lo != 0) {
            IrInst *c_lo = ir_build_const(f, cur, vt, (uint64_t)r->lo);

            shifted = ir_build_binary(f, cur, IR_SUB, vt, val, c_lo->result)->result;
        }

        {
            IrInst *c_span = ir_build_const(f, cur, vt, span);

            return ir_build_cmp(f, cur, IR_CMP_ULE, shifted, c_span->result)->result;
        }
    }
}

static void emit_switch_tree(IrFunc *f, IrBlock *cur, IrValId val, IrType vt,
                             const SwitchRange *ranges, uint32_t count,
                             IrBlockId def_target, int is_signed)
{
    if (count == 0) {
        ir_build_br(f, cur, def_target, NULL, 0);
        return;
    }

    if (count <= 3u || (count == 4u && ir_type_bytes(vt) <= 2u)) {
        uint32_t i;

        for (i = 0; i < count; ++i) {
            IrValId hit = emit_range_check(f, cur, val, vt, &ranges[i]);

            if (i + 1u == count) {
                ir_build_cond_br(f, cur, hit, ranges[i].target, NULL, 0,
                                 def_target, NULL, 0);
            } else {
                IrBlock *next_bb = ir_func_add_block(f, "sw_next");

                ir_build_cond_br(f, cur, hit, ranges[i].target, NULL, 0,
                                 next_bb->id, NULL, 0);
                cur = next_bb;
            }
        }

        return;
    }

    // Balanced binary search split on sorted coalesced case ranges
    {
        uint32_t mid = count / 2u;
        IrValId hit = emit_range_check(f, cur, val, vt, &ranges[mid]);
        IrInst *pivot = ir_build_const(f, cur, vt, (uint64_t)ranges[mid].lo);
        IrBlock *neq_bb = ir_func_add_block(f, "sw_neq");
        IrBlock *lo_bb = ir_func_add_block(f, "sw_lo");
        IrBlock *hi_bb = ir_func_add_block(f, "sw_hi");
        IrInst *lt;

        ir_build_cond_br(f, cur, hit, ranges[mid].target, NULL, 0, neq_bb->id, NULL, 0);

        lt = ir_build_cmp(f, neq_bb, is_signed ? IR_CMP_SLT : IR_CMP_ULT, val, pivot->result);
        ir_build_cond_br(f, neq_bb, lt->result, lo_bb->id, NULL, 0, hi_bb->id, NULL, 0);

        emit_switch_tree(f, lo_bb, val, vt, ranges, mid, def_target, is_signed);
        emit_switch_tree(f, hi_bb, val, vt, ranges + mid + 1u, count - mid - 1u,
                         def_target, is_signed);
    }
}

static int only_pred_is(const IrFunc *f, IrBlockId target, IrBlockId pred)
{
    const IrBlock *tb = f->blocks[target];

    if (tb->param_count != 0u || tb->pred_count == 0u) {
        return 0;
    }

    for (uint32_t pi = 0; pi < tb->pred_count; ++pi) {
        if (tb->preds[pi] != pred) {
            return 0;
        }
    }

    return 1;
}

void ir_legalize_switches(IrFunc *f)
{
    uint32_t orig_blocks = f->block_count;
    uint32_t bi;

    for (bi = 0; bi < orig_blocks; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *term = b->last;
        IrValId val;
        IrType vt;
        IrBlockId def_target;
        uint32_t count;
        IrSwitchCase *sorted;
        SwitchRange *ranges = NULL;
        uint32_t rcount = 0;
        int is_signed;

        if (!term || term->op != IR_SWITCH) {
            continue;
        }

        val = term->ops[0];
        vt = f->values[val].type;
        def_target = term->u.sw.default_target;
        count = term->u.sw.case_count;
        is_signed = ir_type_is_signed(vt);

        sorted = NULL;

        if (count > 0) {
            sorted = malloc(count * sizeof *sorted);
            ranges = malloc(count * sizeof *ranges);

            if (!sorted || !ranges) {
                fputs("zicc: out of memory in switch legalization\n", stderr);
                exit(EXIT_FAILURE);
            }

            memcpy(sorted, term->u.sw.cases, count * sizeof *sorted);
            sort_switch_cases(sorted, count, is_signed);

            // Keep dense 8/16-bit switches as IR_SWITCH so mir_isel can emit a jump table
            if (ir_type_bytes(vt) <= 2u && count >= 5u) {
                int64_t min_v = sorted[0].value;
                int64_t max_v = sorted[count - 1u].value;
                int64_t span = max_v - min_v + 1;

                if (span > 0 && span <= 64 &&
                    (uint64_t)count * 4u >= (uint64_t)span * 3u) {
                    int params_ok = (f->blocks[def_target]->param_count == 0u);

                    for (uint32_t ci = 0; ci < count && params_ok; ++ci) {
                        if (f->blocks[sorted[ci].target]->param_count != 0u) {
                            params_ok = 0;
                        }
                    }

                    if (params_ok) {
                        uint32_t split_cap = count + 1u;
                        IrBlockId *orig_tgts = malloc(split_cap * sizeof *orig_tgts);
                        IrBlockId *split_tgts = malloc(split_cap * sizeof *split_tgts);
                        uint32_t split_count = 0u;

                        if (!f->cfg_valid) {
                            ir_func_rebuild_cfg(f);
                        }

                        if (orig_tgts && split_tgts) {
                            // Split any switch edge whose target has other predecessors so mem2reg never puts params on a switch target
                            if (!only_pred_is(f, term->u.sw.default_target, b->id)) {
                                IrBlock *edge = ir_func_add_block(f, "sw_edge");

                                ir_build_br(f, edge, term->u.sw.default_target, NULL, 0);
                                orig_tgts[split_count] = term->u.sw.default_target;
                                split_tgts[split_count] = edge->id;
                                ++split_count;
                                term->u.sw.default_target = edge->id;
                            }

                            for (uint32_t ci = 0; ci < term->u.sw.case_count; ++ci) {
                                IrBlockId tgt = term->u.sw.cases[ci].target;
                                IrBlockId mapped = IR_BLOCK_NONE;

                                for (uint32_t si = 0; si < split_count; ++si) {
                                    if (orig_tgts[si] == tgt) {
                                        mapped = split_tgts[si];
                                        break;
                                    }
                                }

                                if (mapped != IR_BLOCK_NONE) {
                                    term->u.sw.cases[ci].target = mapped;
                                } else if (!only_pred_is(f, tgt, b->id)) {
                                    IrBlock *edge = ir_func_add_block(f, "sw_edge");

                                    ir_build_br(f, edge, tgt, NULL, 0);
                                    orig_tgts[split_count] = tgt;
                                    split_tgts[split_count] = edge->id;
                                    ++split_count;
                                    term->u.sw.cases[ci].target = edge->id;
                                }
                            }

                            if (split_count > 0u) {
                                f->cfg_valid = 0;
                                f->dom_valid = 0;
                            }
                        }

                        free(orig_tgts);
                        free(split_tgts);
                        free(sorted);
                        free(ranges);
                        continue;
                    }
                }
            }

            rcount = coalesce_switch_ranges(sorted, count, is_signed, ranges);
        }

        ir_block_remove(b, term);

        emit_switch_tree(f, b, val, vt, ranges, rcount, def_target, is_signed);
        free(sorted);
        free(ranges);
        f->cfg_valid = 0;
        f->dom_valid = 0;
    }
}

static IrInst *insert_const_before(IrFunc *f, IrBlock *b, IrInst *pos, IrType t, uint64_t val)
{
    IrInst *inst = ir_inst_create(f, IR_CONST, t, AS_NONE);

    inst->u.imm.u64 = val;
    ir_block_insert_before(b, pos, inst);
    f->values[inst->result].def_block = b->id;
    return inst;
}

static IrInst *insert_bin_before(IrFunc *f, IrBlock *b, IrInst *pos, IrOp op, IrType t,
                                 IrValId lhs, IrValId rhs)
{
    IrInst *inst = ir_inst_create(f, op, t, AS_NONE);

    inst->ops[0] = lhs;
    inst->ops[1] = rhs;
    inst->op_count = 2;
    ir_block_insert_before(b, pos, inst);
    f->values[inst->result].def_block = b->id;
    return inst;
}

static IrInst *insert_cast_before(IrFunc *f, IrBlock *b, IrInst *pos, IrOp op,
                                  IrType dst_t, IrValId src)
{
    IrInst *inst = ir_inst_create(f, op, dst_t, AS_NONE);

    inst->ops[0] = src;
    inst->op_count = 1;
    ir_block_insert_before(b, pos, inst);
    f->values[inst->result].def_block = b->id;
    return inst;
}

static void legalize_bitfields(IrFunc *f)
{
    uint32_t bi;

    for (bi = 0; bi < f->block_count; ++bi) {
        IrBlock *b = f->blocks[bi];
        IrInst *inst = b->first;

        while (inst) {
            IrInst *next = inst->next;

            if (inst->op == IR_BITFIELD_GET) {
                IrType st = inst->u.bitfield.storage_type;
                IrType work_t = (ir_type_bytes(st) <= 2u) ? IR_U16 : IR_U32;
                uint32_t shift = inst->u.bitfield.bit_shift;
                uint32_t bw = inst->u.bitfield.bit_width;
                uint64_t mask = (bw >= 32u) ? 0xFFFFFFFFu : ((UINT64_C(1) << bw) - 1u);
                IrInst *ld = ir_inst_create(f, IR_LOAD, st, AS_NONE);
                IrValId cur;

                ld->ops[0] = inst->ops[0];
                ld->op_count = 1;
                ld->u.mem.flags = inst->u.bitfield.mem_flags;
                ld->u.mem.access_bytes = (uint8_t)ir_type_bytes(st);
                ir_block_insert_before(b, inst, ld);
                f->values[ld->result].def_block = bi;
                cur = ld->result;

                if (st != work_t) {
                    cur = insert_cast_before(f, b, inst, IR_ZEXT, work_t, cur)->result;
                }

                if (shift > 0) {
                    IrInst *sh = insert_const_before(f, b, inst, work_t, shift);

                    cur = insert_bin_before(f, b, inst, IR_LSHR, work_t, cur, sh->result)->result;
                }

                if (bw < ir_type_bits(work_t)) {
                    IrInst *mc = insert_const_before(f, b, inst, work_t, mask);

                    cur = insert_bin_before(f, b, inst, IR_AND, work_t, cur, mc->result)->result;
                }

                if (inst->u.bitfield.is_signed && bw < ir_type_bits(work_t)) {
                    uint64_t sign_bit = UINT64_C(1) << (bw - 1u);
                    IrInst *sb = insert_const_before(f, b, inst, work_t, sign_bit);

                    cur = insert_bin_before(f, b, inst, IR_XOR, work_t, cur, sb->result)->result;
                    cur = insert_bin_before(f, b, inst, IR_SUB, work_t, cur, sb->result)->result;
                }

                if (cur != IR_VAL_NONE && f->values[cur].type != inst->type) {
                    IrOp cop = (ir_type_bits(inst->type) < ir_type_bits(work_t)) ? IR_TRUNC
                               : (inst->u.bitfield.is_signed ? IR_SEXT : IR_ZEXT);

                    cur = insert_cast_before(f, b, inst, cop, inst->type, cur)->result;
                }

                ir_func_replace_all_uses(f, inst->result, cur);
                ir_block_remove(b, inst);
            } else if (inst->op == IR_BITFIELD_SET) {
                IrType st = inst->u.bitfield.storage_type;
                IrType work_t = (ir_type_bytes(st) <= 2u) ? IR_U16 : IR_U32;
                uint32_t shift = inst->u.bitfield.bit_shift;
                uint32_t bw = inst->u.bitfield.bit_width;
                uint64_t mask = (bw >= 32u) ? 0xFFFFFFFFu : ((UINT64_C(1) << bw) - 1u);
                uint64_t clear_mask = ~(mask << shift);
                IrInst *ld = ir_inst_create(f, IR_LOAD, st, AS_NONE);
                IrInst *st_inst = ir_inst_create(f, IR_STORE, IR_VOID, inst->addr_space);
                IrValId cur;
                IrValId ins = inst->ops[1];
                IrValId combined;

                ld->ops[0] = inst->ops[0];
                ld->op_count = 1;
                ld->u.mem.flags = inst->u.bitfield.mem_flags;
                ld->u.mem.access_bytes = (uint8_t)ir_type_bytes(st);
                ir_block_insert_before(b, inst, ld);
                f->values[ld->result].def_block = bi;
                cur = ld->result;

                if (st != work_t) {
                    cur = insert_cast_before(f, b, inst, IR_ZEXT, work_t, cur)->result;
                }

                if (f->values[ins].type != work_t) {
                    IrOp cop = (ir_type_bits(work_t) < ir_type_bits(f->values[ins].type))
                                   ? IR_TRUNC
                                   : IR_ZEXT;

                    ins = insert_cast_before(f, b, inst, cop, work_t, ins)->result;
                }

                if (bw < ir_type_bits(work_t)) {
                    IrInst *mc = insert_const_before(f, b, inst, work_t, mask);

                    ins = insert_bin_before(f, b, inst, IR_AND, work_t, ins, mc->result)->result;
                }

                if (shift > 0) {
                    IrInst *sh = insert_const_before(f, b, inst, work_t, shift);

                    ins = insert_bin_before(f, b, inst, IR_SHL, work_t, ins, sh->result)->result;
                }

                {
                    IrInst *cm = insert_const_before(f, b, inst, work_t,
                                                     clear_mask & ((work_t == IR_U16) ? 0xFFFFu : 0xFFFFFFFFu));

                    cur = insert_bin_before(f, b, inst, IR_AND, work_t, cur, cm->result)->result;
                    combined = insert_bin_before(f, b, inst, IR_OR, work_t, cur, ins)->result;
                }

                if (st != work_t) {
                    IrOp cop = (ir_type_bits(st) < ir_type_bits(work_t)) ? IR_TRUNC : IR_ZEXT;

                    combined = insert_cast_before(f, b, inst, cop, st, combined)->result;
                }

                st_inst->ops[0] = inst->ops[0];
                st_inst->ops[1] = combined;
                st_inst->op_count = 2;
                st_inst->u.mem.flags = inst->u.bitfield.mem_flags;
                st_inst->u.mem.access_bytes = (uint8_t)ir_type_bytes(st);
                ir_block_insert_before(b, inst, st_inst);

                ir_block_remove(b, inst);
            }

            inst = next;
        }
    }
}

void ir_legalize(IrFunc *f, const Parser *p)
{
    (void)p;
    legalize_bitfields(f);
    ir_legalize_switches(f);
}
