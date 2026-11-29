// Human-readable textual printer for ZIR functions

#include "ir.h"
#include <inttypes.h>

static void print_type(FILE *out, IrType t, IrAddrSpace as)
{
    fputs(ir_type_name(t), out);

    if (ir_type_is_ptr(t) && as != AS_NONE) {
        fprintf(out, "<%s>", ir_addr_space_name(as));
    }
}

static void print_vallist(FILE *out, const IrValList *list)
{
    uint32_t i;

    if (!list || list->count == 0) {
        return;
    }

    fputc('(', out);

    for (i = 0; i < list->count; ++i) {
        if (i > 0) {
            fputs(", ", out);
        }

        fprintf(out, "v%u", list->items[i]);
    }

    fputc(')', out);
}

static void print_mem_flags(FILE *out, uint32_t flags)
{
    if (flags & IR_MEM_VOLATILE) {
        fputs(" volatile", out);
    }

    if (flags & IR_MEM_MMIO) {
        fputs(" mmio", out);
    }

    if (flags & IR_MEM_INVARIANT) {
        fputs(" invariant", out);
    }

    if (flags & IR_MEM_NON_ALIAS_STACK) {
        fputs(" noalias_stack", out);
    }

    if (flags & IR_MEM_NOWRAP) {
        fputs(" nowrap", out);
    }

    if (flags & IR_MEM_LOW_WRAM) {
        fputs(" low_wram", out);
    }

    if (flags & IR_MEM_INDEX_WRAP) {
        fputs(" index_wrap", out);
    }
}

static void print_inst(const IrFunc *f, const IrInst *inst, FILE *out)
{
    uint32_t i;

    fputs("    ", out);

    if (inst->result != IR_VAL_NONE) {
        fprintf(out, "v%u: ", inst->result);
        print_type(out, inst->type, inst->addr_space);
        fputs(" = ", out);
    }

    fputs(ir_op_name(inst->op), out);

    switch (inst->op) {
    case IR_PARAM:
        fprintf(out, " #%u", inst->u.param.index);
        break;
    case IR_CONST:
        fprintf(out, " 0x%" PRIx64, inst->u.imm.u64);
        break;
    case IR_UNDEF:
        break;
    case IR_SYM_ADDR:
        fprintf(out, " @%s", inst->u.sym.name ? inst->u.sym.name : "?");

        if (inst->u.sym.offset != 0) {
            fprintf(out, "%+d", inst->u.sym.offset);
        }

        if (inst->u.sym.fixed_bank >= 0) {
            fprintf(out, " bank=$%02X", (unsigned)inst->u.sym.fixed_bank);
        }

        break;
    case IR_SLOT_ADDR:
        fprintf(out, " $%u", inst->u.slot.slot_id);

        if (inst->u.slot.offset != 0) {
            fprintf(out, "%+d", inst->u.slot.offset);
        }

        break;
    case IR_CMP:
        fprintf(out, ".%s v%u, v%u", ir_cmp_pred_name(inst->u.cmp.pred),
                inst->ops[0], inst->ops[1]);
        break;
    case IR_PTR_ADD:
        fprintf(out, " v%u", inst->ops[0]);

        if (inst->op_count >= 2) {
            fprintf(out, " + v%u*%u", inst->ops[1], inst->u.ptr_add.scale);
        }

        if (inst->u.ptr_add.imm_offset != 0) {
            fprintf(out, " %+d", inst->u.ptr_add.imm_offset);
        }

        print_mem_flags(out, inst->u.ptr_add.flags);
        break;
    case IR_LOAD:
        fprintf(out, " [v%u] bytes=%u", inst->ops[0], (unsigned)inst->u.mem.access_bytes);
        print_mem_flags(out, inst->u.mem.flags);
        break;
    case IR_TABLE_LOOKUP:
        fprintf(out, " v%u bytes=%u mask=$%02x", inst->ops[0],
                (unsigned)inst->u.lookup.size, (unsigned)inst->u.lookup.mask);
        break;
    case IR_STORE:
        fprintf(out, " [v%u], v%u bytes=%u", inst->ops[0], inst->ops[1],
                (unsigned)inst->u.mem.access_bytes);
        print_mem_flags(out, inst->u.mem.flags);
        break;
    case IR_SLOT_LOAD:
        fprintf(out, " $%u", inst->u.slot.slot_id);

        if (inst->u.slot.offset != 0) {
            fprintf(out, "%+d", inst->u.slot.offset);
        }

        print_mem_flags(out, inst->u.slot.mem_flags);
        break;
    case IR_SLOT_STORE:
        fprintf(out, " $%u", inst->u.slot.slot_id);

        if (inst->u.slot.offset != 0) {
            fprintf(out, "%+d", inst->u.slot.offset);
        }

        fprintf(out, ", v%u", inst->ops[0]);
        print_mem_flags(out, inst->u.slot.mem_flags);
        break;
    case IR_MEMCPY:
        fprintf(out, " dst=v%u, src=v%u", inst->ops[0], inst->ops[1]);

        if (inst->op_count == 3u) {
            fprintf(out, ", bytes=v%u", inst->ops[2]);
        } else {
            fprintf(out, ", bytes=%u", inst->u.copy.size_bytes);
        }


        break;
    case IR_MEMSET:
        fprintf(out, " dst=v%u, val=v%u, bytes=%u", inst->ops[0], inst->ops[1],
                inst->u.copy.size_bytes);
        break;
    case IR_BITFIELD_GET:
        fprintf(out, " [v%u] shift=%u width=%u", inst->ops[0],
                (unsigned)inst->u.bitfield.bit_shift, (unsigned)inst->u.bitfield.bit_width);
        break;
    case IR_BITFIELD_SET:
        fprintf(out, " [v%u], v%u shift=%u width=%u", inst->ops[0], inst->ops[1],
                (unsigned)inst->u.bitfield.bit_shift, (unsigned)inst->u.bitfield.bit_width);
        break;
    case IR_CALL:
        if (inst->u.call.callee_val != IR_VAL_NONE) {
            fprintf(out, " *v%u", inst->u.call.callee_val);
        } else {
            fprintf(out, " @%s", inst->u.call.callee_name ? inst->u.call.callee_name : "?");
        }

        fputc('(', out);

        for (i = 0; i < inst->u.call.args.count; ++i) {
            if (i > 0) {
                fputs(", ", out);
            }

            fprintf(out, "v%u", inst->u.call.args.items[i]);
        }

        fputc(')', out);
        break;
    case IR_VA_START:
        fprintf(out, " fixed=%u", inst->u.va.fixed_arg_bytes);
        break;
    case IR_RESULT_ADDR:
        break;
    case IR_INLINE_ASM:
        fprintf(out, " \"%s\"", inst->u.inline_asm.asm_text ? inst->u.inline_asm.asm_text : "");
        break;
    case IR_INLINE_MARK:
        fprintf(out, " %s#%u", inst->u.inline_mark.name ? inst->u.inline_mark.name : "?",
                inst->u.inline_mark.mark_id);
        break;
    case IR_BR:
        fprintf(out, " bb%u", inst->u.br.target);
        print_vallist(out, &inst->u.br.args);
        break;
    case IR_COND_BR:
        fprintf(out, " v%u, bb%u", inst->ops[0], inst->u.cond_br.true_target);
        print_vallist(out, &inst->u.cond_br.true_args);
        fprintf(out, ", bb%u", inst->u.cond_br.false_target);
        print_vallist(out, &inst->u.cond_br.false_args);
        break;
    case IR_SWITCH:
        fprintf(out, " v%u, default bb%u [", inst->ops[0], inst->u.sw.default_target);

        for (i = 0; i < inst->u.sw.case_count; ++i) {
            if (i > 0) {
                fputs(", ", out);
            }

            fprintf(out, "%" PRId64 " -> bb%u", inst->u.sw.cases[i].value,
                    inst->u.sw.cases[i].target);
        }

        fputc(']', out);
        break;
    case IR_RET:
        if (inst->op_count > 0) {
            fprintf(out, " v%u", inst->ops[0]);
        }

        break;
    case IR_UNREACHABLE:
        break;
    default:
        for (i = 0; i < inst->op_count; ++i) {
            fputs(i == 0 ? " " : ", ", out);
            fprintf(out, "v%u", inst->ops[i]);
        }

        break;
    }

    if (inst->result != IR_VAL_NONE && inst->result < f->value_count &&
        f->values[inst->result].known.valid) {
        const IrKnown *k = &f->values[inst->result].known;

        if (k->signed_valid) {
            fprintf(out, "  ; range=[%d..%d] z=0x%x o=0x%x", k->min, k->max,
                    k->zero_mask, k->one_mask);
        } else {
            fprintf(out, "  ; urange=[%u..%u] z=0x%x o=0x%x", k->umin, k->umax,
                    k->zero_mask, k->one_mask);
        }
    }

    fputc('\n', out);
}

void ir_func_print(const IrFunc *f, FILE *out)
{
    uint32_t i;

    fprintf(out, "func @%s -> ", f->name);
    print_type(out, f->ret_type, f->ret_addr_space);

    if (f->is_interrupt) {
        fputs(" interrupt", out);
    }

    if (f->is_variadic) {
        fputs(" variadic", out);
    }

    fputs(" {\n", out);

    for (i = 0; i < f->slot_count; ++i) {
        const IrSlot *s = &f->slots[i];

        fprintf(out, "  slot $%u (%s): size=%u align=%u", s->id, s->name, s->size, s->align);

        if (s->is_param) {
            fprintf(out, " param#%d", s->param_index);
        }

        if (s->addr_taken) {
            fputs(" addr_taken", out);
        }

        if (s->is_volatile) {
            fputs(" volatile", out);
        }

        if (s->promoted) {
            fputs(" promoted", out);
        }

        fputc('\n', out);
    }

    for (i = 0; i < f->block_count; ++i) {
        const IrBlock *b = f->blocks[i];
        const IrInst *inst;
        uint32_t p;

        fprintf(out, "  bb%u", b->id);

        if (b->name[0]) {
            fprintf(out, " ; %s", b->name);
        }

        if (b->param_count > 0) {
            fputs("\n  (", out);

            for (p = 0; p < b->param_count; ++p) {
                IrValId vid = b->params[p];
                const IrValue *v = &f->values[vid];

                if (p > 0) {
                    fputs(", ", out);
                }

                fprintf(out, "v%u: ", vid);
                print_type(out, v->type, v->addr_space);
            }

            fputc(')', out);
        }

        fputs(":\n", out);

        for (inst = b->first; inst; inst = inst->next) {
            print_inst(f, inst, out);
        }
    }

    fputs("}\n", out);
}
