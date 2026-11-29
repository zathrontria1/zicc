// Human-readable textual printer for 65816 MIR functions

#include "mir.h"

static void print_opnd(const MirOpnd *o, FILE *out)
{
    switch (o->kind) {
    case MOP_NONE:
        fputs("<none>", out);
        break;
    case MOP_PHYS:
        fputs(mir_phys_name(o->phys), out);
        break;
    case MOP_VREG:
        fprintf(out, "r%u", o->vreg);
        break;
    case MOP_IMM:
        if (o->sym) {
            if (o->sym_mod == SYM_MOD_LOWORD) {
                fprintf(out, "#.loword(%s", o->sym);
            } else if (o->sym_mod == SYM_MOD_BANKBYTE) {
                fprintf(out, "#.bankbyte(%s", o->sym);
            } else if (o->sym_mod == SYM_MOD_HIWORD) {
                fprintf(out, "#.hiword(%s", o->sym);
            } else {
                fprintf(out, "#%s", o->sym);
            }

            if (o->offset != 0) {
                fprintf(out, "%+d", o->offset);
            }

            if (o->sym_mod != SYM_MOD_NONE) {
                fputc(')', out);
            }
        } else {
            fprintf(out, "#$%04X", (unsigned)(o->imm & 0xFFFF));
        }

        break;
    case MOP_DP_SLOT:
        fprintf(out, "z:$%02X", (unsigned)o->dp_addr);
        break;
    case MOP_STACK_SLOT:
        fprintf(out, "slot$%u", o->slot_id);

        if (o->offset != 0) {
            fprintf(out, "%+d", o->offset);
        }

        break;
    case MOP_SYM:
        fprintf(out, "%s%s", o->is_zp ? "z:" : (o->is_far ? "f:" : "a:"),
                o->sym ? o->sym : "?");

        if (o->offset != 0) {
            fprintf(out, "%+d", o->offset);
        }

        break;
    case MOP_LABEL:
        fprintf(out, "L%u", o->label_block);
        break;
    default:
        fputs("?", out);
        break;
    }
}

static const char *width_tag(MirWidthReq wreq)
{
    switch (wreq) {
    case MW_A8:
        return ".8";
    case MW_A16:
        return ".16";
    case MW_SET_A8:
        return " [->M8]";
    case MW_SET_A16:
        return " [->M16]";
    default:
        return "";
    }
}

void mir_func_print(const MirFunc *mf, FILE *out)
{
    uint32_t bi;
    uint32_t i;

    fprintf(out, "mir_func @%s (frame=%u, y_frame=%u, dp_mask=0x%04X) {\n",
            mf->name, mf->frame_bytes, (unsigned)mf->uses_y_frame, mf->dp_used_mask);

    for (i = 0; i < mf->slot_count; ++i) {
        const MirStackSlot *s = &mf->slots[i];

        fprintf(out, "  slot$%u (%s): size=%u align=%u off=%d%s\n",
                s->id, s->name, s->size, s->align, s->frame_offset,
                s->is_param ? " param" : (s->is_spill ? " spill" : ""));
    }

    for (bi = 0; bi < mf->block_count; ++bi) {
        const MirBlock *b = mf->blocks[bi];
        const MirInst *inst;

        fprintf(out, "  L%u (%s, depth=%u):\n", b->id, b->name, b->loop_depth);

        for (inst = b->first; inst; inst = inst->next) {
            fprintf(out, "    %s%s", mir_op_name(inst->op), width_tag(inst->width_req));

            if (inst->op == MP_COPY) {
                fputc(' ', out);
                print_opnd(&inst->dst, out);
                fputs(" <- ", out);
                print_opnd(&inst->src, out);
            } else if (inst->op == MP_COMMENT || inst->op == MP_RAW) {
                fprintf(out, " %s", inst->text ? inst->text : "");
            } else if (inst->op == MP_INLINE_MARK) {
                fprintf(out, " %s#%u", inst->text ? inst->text : "?", inst->aux);
            } else if (inst->mode != AM_IMP) {
                fprintf(out, " [%s] ", mir_mode_name(inst->mode));
                print_opnd(&inst->src, out);
            }

            if (inst->is_volatile) {
                fputs(" ; volatile", out);
            }

            fputc('\n', out);
        }
    }

    fputs("}\n", out);
}
