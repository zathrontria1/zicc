// Core 65816 MIR constructors, addressing-mode tables, effects, and CFG builder

#include "mir.h"
#include <stdlib.h>
#include <string.h>

static void *mir_xcalloc(size_t count, size_t size)
{
    void *ptr = calloc(count, size);

    if (!ptr) {
        fputs("zicc: out of memory in MIR\n", stderr);
        exit(EXIT_FAILURE);
    }

    return ptr;
}

MirOpnd mop_none(void)
{
    MirOpnd o = {0};

    o.kind = MOP_NONE;
    return o;
}

MirOpnd mop_phys(MirPhysReg reg)
{
    MirOpnd o = {0};

    o.kind = MOP_PHYS;
    o.phys = reg;
    return o;
}

MirOpnd mop_vreg(uint32_t vreg)
{
    MirOpnd o = {0};

    o.kind = MOP_VREG;
    o.vreg = vreg;
    return o;
}

MirOpnd mop_imm(int32_t imm)
{
    MirOpnd o = {0};

    o.kind = MOP_IMM;
    o.imm = imm;
    return o;
}

MirOpnd mop_imm_sym(const char *sym, int32_t offset, MirSymMod mod)
{
    MirOpnd o = {0};

    o.kind = MOP_IMM;
    o.sym = sym;
    o.offset = offset;
    o.sym_mod = mod;
    return o;
}

MirOpnd mop_dp(uint8_t dp_addr)
{
    MirOpnd o = {0};

    o.kind = MOP_DP_SLOT;
    o.dp_addr = dp_addr;
    return o;
}

MirOpnd mop_stack(uint32_t slot_id, int32_t offset)
{
    MirOpnd o = {0};

    o.kind = MOP_STACK_SLOT;
    o.slot_id = slot_id;
    o.offset = offset;
    return o;
}

MirOpnd mop_sym(const char *name, int32_t offset, uint8_t is_zp, uint8_t is_far)
{
    MirOpnd o = {0};

    o.kind = MOP_SYM;
    o.sym = name;
    o.offset = offset;
    o.is_zp = is_zp;
    o.is_far = is_far;
    return o;
}

MirOpnd mop_label(uint32_t block_id)
{
    MirOpnd o = {0};

    o.kind = MOP_LABEL;
    o.label_block = block_id;
    return o;
}

const char *mir_op_name(MirOp op)
{
    switch (op) {
    case M65_NOP:
        return "nop";
    case M65_LDA:
        return "lda";
    case M65_LDX:
        return "ldx";
    case M65_LDY:
        return "ldy";
    case M65_STA:
        return "sta";
    case M65_STX:
        return "stx";
    case M65_STY:
        return "sty";
    case M65_STZ:
        return "stz";
    case M65_TAX:
        return "tax";
    case M65_TXA:
        return "txa";
    case M65_TAY:
        return "tay";
    case M65_TYA:
        return "tya";
    case M65_TXY:
        return "txy";
    case M65_TYX:
        return "tyx";
    case M65_TSX:
        return "tsx";
    case M65_TSC:
        return "tsc";
    case M65_TCS:
        return "tcs";
    case M65_TCD:
        return "tcd";
    case M65_TDC:
        return "tdc";
    case M65_XBA:
        return "xba";
    case M65_PHA:
        return "pha";
    case M65_PLA:
        return "pla";
    case M65_PHX:
        return "phx";
    case M65_PLX:
        return "plx";
    case M65_PHY:
        return "phy";
    case M65_PLY:
        return "ply";
    case M65_PHB:
        return "phb";
    case M65_PLB:
        return "plb";
    case M65_PHK:
        return "phk";
    case M65_PHD:
        return "phd";
    case M65_PLD:
        return "pld";
    case M65_PHP:
        return "php";
    case M65_PLP:
        return "plp";
    case M65_PEA:
        return "pea";
    case M65_PEI:
        return "pei";
    case M65_PER:
        return "per";
    case M65_ADC:
        return "adc";
    case M65_SBC:
        return "sbc";
    case M65_AND:
        return "and";
    case M65_ORA:
        return "ora";
    case M65_EOR:
        return "eor";
    case M65_BIT:
        return "bit";
    case M65_CMP:
        return "cmp";
    case M65_CPX:
        return "cpx";
    case M65_CPY:
        return "cpy";
    case M65_INC:
        return "inc";
    case M65_DEC:
        return "dec";
    case M65_INX:
        return "inx";
    case M65_DEX:
        return "dex";
    case M65_INY:
        return "iny";
    case M65_DEY:
        return "dey";
    case M65_ASL:
        return "asl";
    case M65_LSR:
        return "lsr";
    case M65_ROL:
        return "rol";
    case M65_ROR:
        return "ror";
    case M65_TRB:
        return "trb";
    case M65_TSB:
        return "tsb";
    case M65_CLC:
        return "clc";
    case M65_SEC:
        return "sec";
    case M65_CLD:
        return "cld";
    case M65_SED:
        return "sed";
    case M65_SEP:
        return "sep";
    case M65_REP:
        return "rep";
    case M65_BRA:
        return "bra";
    case M65_BRL:
        return "brl";
    case M65_BEQ:
        return "beq";
    case M65_BNE:
        return "bne";
    case M65_BCC:
        return "bcc";
    case M65_BCS:
        return "bcs";
    case M65_BMI:
        return "bmi";
    case M65_BPL:
        return "bpl";
    case M65_BVC:
        return "bvc";
    case M65_BVS:
        return "bvs";
    case M65_JMP:
        return "jmp";
    case M65_JML:
        return "jml";
    case M65_JSR:
        return "jsr";
    case M65_JSL:
        return "jsl";
    case M65_RTS:
        return "rts";
    case M65_RTL:
        return "rtl";
    case M65_RTI:
        return "rti";
    case M65_MVN:
        return "mvn";
    case M65_MVP:
        return "mvp";
    case MP_COPY:
        return "COPY";
    case MP_CALL:
        return "CALL";
    case MP_TAILCALL:
        return "TAILCALL";
    case MP_MVN:
        return "MVN_PSEUDO";
    case MP_INLINE_MARK:
        return "INLINE_MARK";
    case MP_COMMENT:
        return "COMMENT";
    case MP_UNREACHABLE:
        return "UNREACHABLE";
    case MP_RAW:
        return "RAW";
    default:
        return "?mir";
    }
}

const char *mir_phys_name(MirPhysReg reg)
{
    switch (reg) {
    case REG_A:
        return "A";
    case REG_X:
        return "X";
    case REG_Y:
        return "Y";
    case REG_S:
        return "S";
    default:
        return "?";
    }
}

const char *mir_mode_name(MirMode mode)
{
    switch (mode) {
    case AM_IMP:
        return "imp";
    case AM_ACC:
        return "acc";
    case AM_IMM:
        return "imm";
    case AM_DP:
        return "dp";
    case AM_DP_X:
        return "dp,x";
    case AM_DP_Y:
        return "dp,y";
    case AM_ABS:
        return "abs";
    case AM_ABS_X:
        return "abs,x";
    case AM_ABS_Y:
        return "abs,y";
    case AM_LONG:
        return "long";
    case AM_LONG_X:
        return "long,x";
    case AM_STACK:
        return "n,s";
    case AM_IND_DP:
        return "(dp)";
    case AM_IND_DP_Y:
        return "(dp),y";
    case AM_IND_LONG:
        return "[dp]";
    case AM_IND_LONG_Y:
        return "[dp],y";
    case AM_IND_STACK_Y:
        return "(n,s),y";
    case AM_IND_ABS:
        return "(abs)";
    case AM_IND_ABS_X:
        return "(abs,x)";
    case AM_REL:
        return "rel";
    default:
        return "?mode";
    }
}

int mir_op_is_branch(MirOp op)
{
    return (op >= M65_BRA && op <= M65_BVS) || op == M65_JMP;
}

int mir_op_is_terminator(MirOp op)
{
    return op == M65_BRA || op == M65_BRL || op == M65_JMP ||
           op == M65_RTS || op == M65_RTL || op == M65_RTI || op == MP_TAILCALL ||
           op == MP_UNREACHABLE;
}

// Validate whether a real 65816 opcode supports the given addressing mode
int mir_op_mode_valid(MirOp op, MirMode mode)
{
    switch (op) {
    case M65_LDA:
    case M65_ADC:
    case M65_SBC:
    case M65_AND:
    case M65_ORA:
    case M65_EOR:
    case M65_CMP:
        return mode == AM_IMM || mode == AM_DP || mode == AM_DP_X ||
               mode == AM_ABS || mode == AM_ABS_X || mode == AM_ABS_Y ||
               mode == AM_LONG || mode == AM_LONG_X || mode == AM_STACK ||
               mode == AM_IND_DP || mode == AM_IND_DP_Y || mode == AM_IND_LONG ||
               mode == AM_IND_LONG_Y || mode == AM_IND_STACK_Y;
    case M65_STA:
        return mode == AM_DP || mode == AM_DP_X || mode == AM_ABS ||
               mode == AM_ABS_X || mode == AM_ABS_Y || mode == AM_LONG ||
               mode == AM_LONG_X || mode == AM_STACK || mode == AM_IND_DP ||
               mode == AM_IND_DP_Y || mode == AM_IND_LONG || mode == AM_IND_LONG_Y ||
               mode == AM_IND_STACK_Y;
    case M65_LDX:
        return mode == AM_IMM || mode == AM_DP || mode == AM_DP_Y ||
               mode == AM_ABS || mode == AM_ABS_Y;
    case M65_LDY:
        return mode == AM_IMM || mode == AM_DP || mode == AM_DP_X ||
               mode == AM_ABS || mode == AM_ABS_X;
    case M65_STX:
        return mode == AM_DP || mode == AM_DP_Y || mode == AM_ABS;
    case M65_STY:
        return mode == AM_DP || mode == AM_DP_X || mode == AM_ABS;
    case M65_STZ:
        return mode == AM_DP || mode == AM_DP_X || mode == AM_ABS || mode == AM_ABS_X;
    case M65_BIT:
        return mode == AM_IMM || mode == AM_DP || mode == AM_DP_X ||
               mode == AM_ABS || mode == AM_ABS_X;
    case M65_CPX:
    case M65_CPY:
        return mode == AM_IMM || mode == AM_DP || mode == AM_ABS;
    case M65_INC:
    case M65_DEC:
    case M65_ASL:
    case M65_LSR:
    case M65_ROL:
    case M65_ROR:
        return mode == AM_ACC || mode == AM_DP || mode == AM_DP_X ||
               mode == AM_ABS || mode == AM_ABS_X;
    case M65_TRB:
    case M65_TSB:
        return mode == AM_DP || mode == AM_ABS;
    case M65_SEP:
    case M65_REP:
        return mode == AM_IMM;
    case M65_PEA:
        return mode == AM_IMM || mode == AM_ABS;
    case M65_PEI:
        return mode == AM_IND_DP || mode == AM_DP;
    case M65_PER:
        return mode == AM_REL;
    case M65_BRA:
    case M65_BRL:
    case M65_BEQ:
    case M65_BNE:
    case M65_BCC:
    case M65_BCS:
    case M65_BMI:
    case M65_BPL:
    case M65_BVC:
    case M65_BVS:
        return mode == AM_REL;
    case M65_JMP:
        return mode == AM_ABS || mode == AM_REL || mode == AM_IND_ABS || mode == AM_IND_ABS_X;
    case M65_JML:
        return mode == AM_LONG || mode == AM_ABS || mode == AM_IND_LONG;
    case M65_JSR:
        return mode == AM_ABS || mode == AM_IND_ABS;
    case M65_JSL:
        return mode == AM_LONG || mode == AM_ABS;
    case M65_MVN:
    case M65_MVP:
        return mode == AM_IMM;
    case M65_NOP:
    case M65_TAX:
    case M65_TXA:
    case M65_TAY:
    case M65_TYA:
    case M65_TXY:
    case M65_TYX:
    case M65_TSX:
    case M65_TSC:
    case M65_TCS:
    case M65_TCD:
    case M65_TDC:
    case M65_XBA:
    case M65_PHA:
    case M65_PLA:
    case M65_PHX:
    case M65_PLX:
    case M65_PHY:
    case M65_PLY:
    case M65_PHB:
    case M65_PLB:
    case M65_PHK:
    case M65_PHD:
    case M65_PLD:
    case M65_PHP:
    case M65_PLP:
    case M65_INX:
    case M65_DEX:
    case M65_INY:
    case M65_DEY:
    case M65_CLC:
    case M65_SEC:
    case M65_CLD:
    case M65_SED:
    case M65_RTS:
    case M65_RTL:
    case M65_RTI:
        return mode == AM_IMP;
    case MP_COPY:
    case MP_CALL:
    case MP_TAILCALL:
    case MP_MVN:
    case MP_INLINE_MARK:
    case MP_COMMENT:
    case MP_UNREACHABLE:
    case MP_RAW:
        return 1;
    default:
        return 0;
    }
}

static uint32_t dp_byte_mask(uint32_t address)
{
    if (address < 2u) {
        return MR_DP_CTR;
    }

    return mir_dp_bit((address - 2u) / 2u);
}

uint32_t mir_return_uses(const MirFunc *mf)
{
    uint32_t bytes;

    if (!mf->ir_func) {
        return MR_A | MR_X;
    }

    bytes = ir_type_bytes(mf->ir_func->ret_type);

    if (!bytes) {
        return 0;
    }

    if (bytes <= 2u) {
        return MR_A;
    }

    if (bytes <= 4u) {
        return MR_A | MR_X;
    }

    return 0x000Fu << MR_DP_SHIFT;
}

uint32_t mir_dp_operand_width(const MirInst *inst)
{
    // Index registers and pushed pointers stay 16 bits in byte accumulator mode
    switch (inst->op) {
    case M65_LDX:
    case M65_LDY:
    case M65_STX:
    case M65_STY:
    case M65_CPX:
    case M65_CPY:
    case M65_PEI:
        return 2u;
    default:
        return inst->width_req == MW_A8 ? 1u : 2u;
    }
}

uint32_t mir_dp_access_mask(const MirOpnd *operand, uint32_t bytes)
{
    if (operand->kind != MOP_DP_SLOT || !bytes) {
        return 0u;
    }

    // A 1, 2 or 3 byte access can touch two adjacent scratch words
    return dp_byte_mask(operand->dp_addr) | dp_byte_mask(operand->dp_addr + bytes - 1u);
}

static uint32_t dp_indirect_use_mask(MirMode mode, const MirOpnd *operand)
{
    if (mode == AM_IND_DP || mode == AM_IND_DP_Y) {
        return mir_dp_access_mask(operand, 2u);
    }

    if (mode == AM_IND_LONG || mode == AM_IND_LONG_Y) {
        return mir_dp_access_mask(operand, 3u);
    }

    return 0u;
}

static int mode_is_direct_dp(MirMode mode)
{
    return mode == AM_DP;
}

static uint32_t mode_index_uses(MirMode mode)
{
    switch (mode) {
    case AM_DP_X:
    case AM_ABS_X:
    case AM_LONG_X:
    case AM_IND_ABS_X:
        return MR_X;
    case AM_DP_Y:
    case AM_ABS_Y:
    case AM_IND_DP_Y:
    case AM_IND_LONG_Y:
        return MR_Y;
    case AM_STACK:
        return MR_S;
    case AM_IND_STACK_Y:
        return MR_S | MR_Y;
    default:
        return 0u;
    }
}

// Runtime arithmetic helper scratch writes and incoming operand words
typedef struct {
    const char *name;
    uint32_t writes;
    uint32_t inputs;
} ArithmeticHelperDp;

static const ArithmeticHelperDp arithmetic_helpers[] = {
    {"__fix32", 0x0033, 0x0003},
    {"__mul16", 0x0010, 0x0005},
    {"__mul16wide", 0x0030, 0x000f},
    {"__mul16x32", 0x0030, 0x000f},
    {"__mul16x8", 0x0010, 0x0005},
    {"__mul32", 0x00F0, 0x000f},
    {"__mul8", 0x0000, 0x0005},
    {"__mul8x16", 0x0010, 0x0005},
    {"__scmp16", 0x0000, 0x0005},
    {"__scmp32", 0x0000, 0x000f},
    {"__sdiv16", 0x0055, 0x0005},
    {"__sdiv32", 0x007F, 0x000f},
    {"__sdivmod16", 0x00D5, 0x0005},
    {"__sdivmod32", 0x00FF, 0x000f},
    {"__shl32", 0x0003, 0x0007},
    {"__smul64_word", 0x0f1f, 0x000f},
    {"__smod16", 0x0095, 0x0005},
    {"__smod32", 0x00BF, 0x000f},
    {"__sshr32", 0x0003, 0x0007},
    {"__ucmp16", 0x0000, 0x0005},
    {"__ucmp32", 0x0000, 0x000f},
    {"__udiv16", 0x0011, 0x0005},
    {"__udiv16_a", 0x0011, 0x0004},
    {"__udiv32", 0x0033, 0x000f},
    {"__udiv8", 0x0011, 0x0005},
    {"__umod16", 0x0011, 0x0005},
    {"__umod32", 0x0033, 0x000f},
    {"__umod8", 0x0000, 0x0005},
    {"__umul64_word", 0x0f1f, 0x000f},
    {"__uquot16", 0x0011, 0x0005},
    {"__uquot32", 0x0033, 0x000f},
    {"__uquot8", 0x0000, 0x0005},
    {"__ushr32", 0x0003, 0x0007}
};

static const ArithmeticHelperDp *arithmetic_helper_dp(const char *name)
{
    size_t i;

    for (i = 0; i < sizeof arithmetic_helpers / sizeof arithmetic_helpers[0]; ++i) {
        if (!strcmp(arithmetic_helpers[i].name, name)) {
            return &arithmetic_helpers[i];
        }
    }

    return NULL;
}

// Arithmetic helper inputs live from their last store until the call
static uint32_t helper_call_inputs(const char *name)
{
    const ArithmeticHelperDp *helper;

    if (!name) {
        return 0x00ffu << MR_DP_SHIFT;
    }

    // Only compiler-owned helpers have known inputs, user functions never start with two underscores
    if (mir_user_symbol(name)) {
        return 0;
    }

    helper = arithmetic_helper_dp(name);
    return ((helper ? helper->inputs : 0x00ffu) << MR_DP_SHIFT) |
           (!strcmp(name, "__udiv16_a") ? MR_A : 0u);
}

int mir_helper_dp_clobbers(const char *name, uint32_t *out_dp_mask)
{
    const ArithmeticHelperDp *helper = name ? arithmetic_helper_dp(name) : NULL;

    if (!helper) {
        return 0;
    }

    if (out_dp_mask) {
        *out_dp_mask = helper->writes;
    }

    return 1;
}

// Fill exact register/flag/DP def/use masks and stack delta for one instruction
void mir_inst_compute_effects(MirInst *inst)
{
    uint32_t defs = 0u;
    uint32_t uses = (inst->mode == AM_IND_LONG_Y && inst->aux > 0) ? 0u
                                                                   : mode_index_uses(inst->mode);
    uint32_t dp_ind = dp_indirect_use_mask(inst->mode, &inst->src);
    uint32_t bytes = mir_dp_operand_width(inst);
    uint32_t dp_bit = mode_is_direct_dp(inst->mode) ? mir_dp_access_mask(&inst->src, bytes) : 0u;
    int16_t sp_delta = 0;

    uses |= dp_ind;

    switch (inst->op) {
    case M65_LDA:
        defs = MR_A | MR_NZ;
        uses |= dp_bit;
        break;
    case M65_LDX:
        defs = MR_X | MR_NZ;
        uses |= dp_bit;
        break;
    case M65_LDY:
        defs = MR_Y | MR_NZ;
        uses |= dp_bit;
        break;
    case M65_STA:
        uses |= MR_A;
        defs |= dp_bit ? dp_bit : MR_MEM;
        break;
    case M65_STX:
        uses |= MR_X;
        defs |= dp_bit ? dp_bit : MR_MEM;
        break;
    case M65_STY:
        uses |= MR_Y;
        defs |= dp_bit ? dp_bit : MR_MEM;
        break;
    case M65_STZ:
        defs |= dp_bit ? dp_bit : MR_MEM;
        break;
    case M65_TAX:
        uses = MR_A;
        defs = MR_X | MR_NZ;
        break;
    case M65_TXA:
        uses = MR_X;
        defs = MR_A | MR_NZ;
        break;
    case M65_TAY:
        uses = MR_A;
        defs = MR_Y | MR_NZ;
        break;
    case M65_TYA:
        uses = MR_Y;
        defs = MR_A | MR_NZ;
        break;
    case M65_TXY:
        uses = MR_X;
        defs = MR_Y | MR_NZ;
        break;
    case M65_TYX:
        uses = MR_Y;
        defs = MR_X | MR_NZ;
        break;
    case M65_TSX:
        uses = MR_S;
        defs = MR_X | MR_NZ;
        break;
    case M65_TSC:
        uses = MR_S;
        defs = MR_A | MR_NZ;
        break;
    case M65_TCS:
        uses = MR_A;
        defs = MR_S;
        break;
    case M65_TCD:
        uses = MR_A;
        defs = MR_NZ;
        break;
    case M65_TDC:
        defs = MR_A | MR_NZ;
        break;
    case M65_XBA:
        uses = MR_A;
        defs = MR_A | MR_NZ;
        break;
    case M65_PHA:
        uses = MR_A | MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = (inst->width_req == MW_A8) ? -1 : -2;
        break;
    case M65_PLA:
        uses = MR_S;
        defs = MR_A | MR_S | MR_NZ;
        sp_delta = (inst->width_req == MW_A8) ? 1 : 2;
        break;
    case M65_PHX:
        uses = MR_X | MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = -2;
        break;
    case M65_PLX:
        uses = MR_S;
        defs = MR_X | MR_S | MR_NZ;
        sp_delta = 2;
        break;
    case M65_PHY:
        uses = MR_Y | MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = -2;
        break;
    case M65_PLY:
        uses = MR_S;
        defs = MR_Y | MR_S | MR_NZ;
        sp_delta = 2;
        break;
    case M65_PHB:
    case M65_PHK:
    case M65_PHP:
        uses = inst->op == M65_PHP ? MR_S | MR_FLAGS : MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = -1;
        break;
    case M65_PLB:
        uses = MR_S;
        defs = MR_S;
        sp_delta = 1;
        break;
    case M65_PLP:
        uses = MR_S;
        defs = MR_S | MR_FLAGS;
        sp_delta = 1;
        break;
    case M65_PHD:
        uses = MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = -2;
        break;
    case M65_PLD:
        uses = MR_S;
        defs = MR_S | MR_NZ;
        sp_delta = 2;
        break;
    case M65_PEA:
    case M65_PER:
        uses = MR_S;
        defs = MR_S | MR_MEM;
        sp_delta = -2;
        break;
    case M65_PEI:
        uses = MR_S | mir_dp_access_mask(&inst->src, 2u);
        defs = MR_S | MR_MEM;
        sp_delta = -2;
        break;
    case M65_ADC:
    case M65_SBC:
        uses |= MR_A | MR_C | dp_bit;
        defs = MR_A | MR_FLAGS;
        break;
    case M65_AND:
    case M65_ORA:
    case M65_EOR:
        uses |= MR_A | dp_bit;
        defs = MR_A | MR_NZ;
        break;
    case M65_BIT:
        uses |= MR_A | dp_bit;
        defs = (inst->mode == AM_IMM) ? MR_Z : (MR_N | MR_V | MR_Z);
        break;
    case M65_CMP:
        uses |= MR_A | dp_bit;
        defs = MR_N | MR_Z | MR_C;
        break;
    case M65_CPX:
        uses |= MR_X | dp_bit;
        defs = MR_N | MR_Z | MR_C;
        break;
    case M65_CPY:
        uses |= MR_Y | dp_bit;
        defs = MR_N | MR_Z | MR_C;
        break;
    case M65_INC:
    case M65_DEC:
        if (inst->mode == AM_ACC) {
            uses = MR_A;
            defs = MR_A | MR_NZ;
        } else {
            uses |= dp_bit;
            defs = MR_NZ | (dp_bit ? dp_bit : MR_MEM);
        }

        break;
    case M65_INX:
    case M65_DEX:
        uses = MR_X;
        defs = MR_X | MR_NZ;
        break;
    case M65_INY:
    case M65_DEY:
        uses = MR_Y;
        defs = MR_Y | MR_NZ;
        break;
    case M65_ASL:
    case M65_LSR:
        if (inst->mode == AM_ACC) {
            uses = MR_A;
            defs = MR_A | MR_NZ | MR_C;
        } else {
            uses |= dp_bit;
            defs = MR_NZ | MR_C | (dp_bit ? dp_bit : MR_MEM);
        }

        break;
    case M65_ROL:
    case M65_ROR:
        if (inst->mode == AM_ACC) {
            uses = MR_A | MR_C;
            defs = MR_A | MR_NZ | MR_C;
        } else {
            uses |= MR_C | dp_bit;
            defs = MR_NZ | MR_C | (dp_bit ? dp_bit : MR_MEM);
        }

        break;
    case M65_TRB:
    case M65_TSB:
        uses |= MR_A | dp_bit;
        defs = MR_Z | (dp_bit ? dp_bit : MR_MEM);
        break;
    case M65_CLC:
    case M65_SEC:
        defs = MR_C;
        break;
    case M65_REP:
    case M65_SEP:
        if (inst->mode == AM_IMM && (inst->src.imm & 0x01)) {
            defs = MR_C;
        }

        break;
    case M65_BEQ:
    case M65_BNE:
        uses = MR_Z;
        break;
    case M65_BCC:
    case M65_BCS:
        uses = MR_C;
        break;
    case M65_BMI:
    case M65_BPL:
        uses = MR_N;
        break;
    case M65_BVC:
    case M65_BVS:
        uses = MR_V;
        break;
    case M65_MVN:
    case M65_MVP:
    case MP_MVN:
        uses = MR_A | MR_X | MR_Y;
        defs = MR_A | MR_X | MR_Y | MR_MEM;
        break;
    case M65_JML:
        uses |= MR_A | MR_X | MR_Y | MR_S | MR_MEM;
        defs = MR_A | MR_X | MR_Y | MR_FLAGS | MR_MEM;
        break;
    case MP_CALL:
    case MP_TAILCALL:
        uses |= helper_call_inputs(inst->src.sym);
        defs = MR_A | MR_X | MR_FLAGS | MR_MEM;
        break;
    default:
        break;
    }

    if (defs & dp_bit) {
        // A partial overwrite still needs the other byte of each touched word
        if (bytes == 1u || (inst->src.dp_addr & 1u)) {
            uses |= dp_bit;
        }

        if (inst->src.dp_addr + bytes > 34u) {
            defs |= MR_MEM;
        }
    }

    inst->defs = defs;
    inst->uses = uses;
    inst->stack_delta = sp_delta;
}

MirFunc *mir_func_create(const char *name, uint32_t func_id)
{
    MirFunc *mf = mir_xcalloc(1, sizeof *mf);

    ir_pool_init(&mf->pool);

    if (name) {
        snprintf(mf->name, sizeof mf->name, "%s", name);
    }

    mf->func_id = func_id;

    // Reserve vreg 0 as invalid
    mf->vreg_cap = 64;
    mf->vregs = mir_xcalloc(mf->vreg_cap, sizeof *mf->vregs);
    mf->vreg_count = 1;

    mf->slot_cap = 16;
    mf->slots = mir_xcalloc(mf->slot_cap, sizeof *mf->slots);

    mf->block_cap = 16;
    mf->blocks = mir_xcalloc(mf->block_cap, sizeof *mf->blocks);

    return mf;
}

void mir_func_destroy(MirFunc *mf)
{
    if (!mf) {
        return;
    }

    free(mf->vregs);
    free(mf->slots);
    free(mf->blocks);
    free(mf->rodata_tables);
    free(mf->jump_tables);
    ir_pool_free(&mf->pool);
    free(mf);
}

uint32_t mir_func_add_jump_table(MirFunc *mf, MirBlock *const *targets, uint32_t count)
{
    uint32_t id;
    MirBlock **copy;

    if (mf->jump_table_count == mf->jump_table_cap) {
        uint32_t ncap = mf->jump_table_cap ? mf->jump_table_cap * 2u : 4u;
        MirJumpTable *nt = realloc(mf->jump_tables, ncap * sizeof *nt);

        if (!nt) {
            fputs("zicc: out of memory in mir_func_add_jump_table\n", stderr);
            exit(EXIT_FAILURE);
        }

        mf->jump_tables = nt;
        mf->jump_table_cap = ncap;
    }

    copy = ir_pool_alloc(&mf->pool, (count ? count : 1u) * sizeof *copy, 8);

    if (count > 0) {
        memcpy(copy, targets, count * sizeof *copy);
    }

    id = mf->jump_table_count++;
    mf->jump_tables[id].targets = copy;
    mf->jump_tables[id].count = count;
    return id;
}

const char *mir_func_add_rodata(MirFunc *mf, const char *name, const uint8_t *bytes, size_t len)
{
    size_t nlen;
    char *copy;
    uint8_t *data;
    MirRodataTable *tbl;

    if (mf->rodata_count == mf->rodata_cap) {
        uint32_t new_cap = mf->rodata_cap ? mf->rodata_cap * 2u : 4u;
        MirRodataTable *grown = mir_xcalloc(new_cap, sizeof *grown);

        if (mf->rodata_count > 0) {
            memcpy(grown, mf->rodata_tables, mf->rodata_count * sizeof *grown);
        }

        free(mf->rodata_tables);
    free(mf->jump_tables);
        mf->rodata_tables = grown;
        mf->rodata_cap = new_cap;
    }

    nlen = strlen(name) + 1u;
    copy = ir_pool_alloc(&mf->pool, nlen, 1);
    memcpy(copy, name, nlen);
    data = ir_pool_alloc(&mf->pool, len, 1);
    memcpy(data, bytes, len);

    tbl = &mf->rodata_tables[mf->rodata_count++];
    tbl->name = copy;
    tbl->len = len;
    tbl->bytes = data;
    return copy;
}

MirBlock *mir_func_add_block(MirFunc *mf, const char *name)
{
    MirBlock *b = ir_pool_alloc(&mf->pool, sizeof *b, 8);

    if (mf->block_count == mf->block_cap) {
        uint32_t new_cap = mf->block_cap * 2u;
        MirBlock **grown = mir_xcalloc(new_cap, sizeof *grown);

        memcpy(grown, mf->blocks, mf->block_count * sizeof *grown);
        free(mf->blocks);
        mf->blocks = grown;
        mf->block_cap = new_cap;
    }

    b->id = mf->block_count++;

    if (name && *name) {
        snprintf(b->name, sizeof b->name, "%s", name);
    } else {
        snprintf(b->name, sizeof b->name, "L%u", b->id);
    }

    mf->blocks[b->id] = b;
    return b;
}

uint32_t mir_func_add_vreg(MirFunc *mf, MirRegClass rc, uint8_t byte_width, uint8_t is_ptr)
{
    uint32_t id;
    MirVReg *vr;

    if (mf->vreg_count == mf->vreg_cap) {
        uint32_t new_cap = mf->vreg_cap * 2u;
        MirVReg *grown = mir_xcalloc(new_cap, sizeof *grown);

        memcpy(grown, mf->vregs, mf->vreg_count * sizeof *grown);
        free(mf->vregs);
        mf->vregs = grown;
        mf->vreg_cap = new_cap;
    }

    id = mf->vreg_count++;
    vr = &mf->vregs[id];
    vr->id = id;
    vr->reg_class = rc;
    vr->byte_width = byte_width;
    vr->is_ptr = is_ptr;
    vr->tier = TIER_UNASSIGNED;
    vr->loc = 0;
    return id;
}

uint32_t mir_func_add_slot(MirFunc *mf, const char *name, uint32_t size, uint32_t align)
{
    uint32_t id;
    MirStackSlot *slot;

    if (mf->slot_count == mf->slot_cap) {
        uint32_t new_cap = mf->slot_cap * 2u;
        MirStackSlot *grown = mir_xcalloc(new_cap, sizeof *grown);

        memcpy(grown, mf->slots, mf->slot_count * sizeof *grown);
        free(mf->slots);
        mf->slots = grown;
        mf->slot_cap = new_cap;
    }

    id = mf->slot_count++;
    slot = &mf->slots[id];
    slot->id = id;
    slot->size = size;
    slot->align = align ? align : 1;

    if (name && *name) {
        snprintf(slot->name, sizeof slot->name, "%s", name);
    } else {
        snprintf(slot->name, sizeof slot->name, "slot%u", id);
    }

    return id;
}

MirInst *mir_inst_create(MirFunc *mf, MirOp op, MirMode mode, MirWidthReq wreq, MirOpnd src)
{
    MirInst *inst = ir_pool_alloc(&mf->pool, sizeof *inst, 8);

    inst->id = ++mf->next_inst_id;
    inst->op = op;
    inst->mode = mode;
    inst->width_req = wreq;
    inst->src = src;

    if (src.sym) {
        inst->src.sym = ir_pool_strdup(&mf->pool, src.sym);
    }

    mir_inst_compute_effects(inst);
    return inst;
}

void mir_block_append(MirBlock *b, MirInst *inst)
{
    inst->prev = b->last;
    inst->next = NULL;

    if (b->last) {
        b->last->next = inst;
    } else {
        b->first = inst;
    }

    b->last = inst;
    ++b->inst_count;
}

void mir_block_insert_before(MirBlock *b, MirInst *pos, MirInst *inst)
{
    if (!pos) {
        mir_block_append(b, inst);
        return;
    }

    inst->next = pos;
    inst->prev = pos->prev;

    if (pos->prev) {
        pos->prev->next = inst;
    } else {
        b->first = inst;
    }

    pos->prev = inst;
    ++b->inst_count;
}

void mir_block_insert_after(MirBlock *b, MirInst *pos, MirInst *inst)
{
    if (!pos) {
        mir_block_append(b, inst);
        return;
    }

    inst->prev = pos;
    inst->next = pos->next;

    if (pos->next) {
        pos->next->prev = inst;
    } else {
        b->last = inst;
    }

    pos->next = inst;
    ++b->inst_count;
}

void mir_block_remove(MirBlock *b, MirInst *inst)
{
    if (inst->prev) {
        inst->prev->next = inst->next;
    } else {
        b->first = inst->next;
    }

    if (inst->next) {
        inst->next->prev = inst->prev;
    } else {
        b->last = inst->prev;
    }

    inst->prev = NULL;
    inst->next = NULL;

    if (b->inst_count) {
        --b->inst_count;
    }
}

MirInst *mir_emit(MirFunc *mf, MirBlock *b, MirOp op, MirMode mode,
                  MirWidthReq wreq, MirOpnd src)
{
    MirInst *inst = mir_inst_create(mf, op, mode, wreq, src);

    mir_block_append(b, inst);
    return inst;
}

MirInst *mir_emit_copy(MirFunc *mf, MirBlock *b, MirOpnd dst, MirOpnd src, MirWidthReq wreq)
{
    MirInst *inst = mir_inst_create(mf, MP_COPY, AM_IMP, wreq, src);

    inst->dst = dst;

    if (dst.sym) {
        inst->dst.sym = ir_pool_strdup(&mf->pool, dst.sym);
    }

    mir_block_append(b, inst);
    return inst;
}

MirInst *mir_emit_call(MirFunc *mf, MirBlock *b, const char *target, uint8_t is_long,
                       uint32_t clobber_mask)
{
    MirInst *inst = mir_inst_create(mf, MP_CALL, AM_ABS, MW_A16,
                                    mop_sym(target, 0, 0, is_long));

    inst->is_long_call = is_long;
    inst->clobbers = clobber_mask;
    inst->text = target ? ir_pool_strdup(&mf->pool, target) : NULL;
    mir_block_append(b, inst);
    return inst;
}

static void mir_add_succ(MirFunc *mf, uint32_t *buf, uint32_t *count, uint32_t target)
{
    uint32_t i;

    if (target >= mf->block_count) {
        return;
    }

    for (i = 0; i < *count; ++i) {
        if (buf[i] == target) {
            return;
        }
    }

    buf[(*count)++] = target;
}

void mir_func_rebuild_cfg(MirFunc *mf)
{
    uint32_t n = mf->block_count;
    uint32_t *pred_counts;
    uint32_t *pred_pos;
    uint32_t *tmp_succ;
    uint32_t bi;

    if (n == 0) {
        return;
    }

    pred_counts = mir_xcalloc(n, sizeof *pred_counts);
    pred_pos = mir_xcalloc(n, sizeof *pred_pos);
    tmp_succ = mir_xcalloc(n + 1u, sizeof *tmp_succ);

    for (bi = 0; bi < n; ++bi) {
        MirBlock *b = mf->blocks[bi];
        MirInst *inst;
        uint32_t sc = 0;
        int falls_through = 1;

        b->preds = NULL;
        b->pred_count = 0;

        for (inst = b->first; inst; inst = inst->next) {
            if (mir_op_is_branch(inst->op) && inst->src.kind == MOP_LABEL) {
                mir_add_succ(mf, tmp_succ, &sc, inst->src.label_block);
            } else if (inst->op == M65_JMP && inst->mode == AM_IND_ABS_X &&
                       inst->src.kind == MOP_IMM &&
                       (uint32_t)inst->src.imm < mf->jump_table_count) {
                const MirJumpTable *jt = &mf->jump_tables[inst->src.imm];

                for (uint32_t ti = 0; ti < jt->count; ++ti) {
                    mir_add_succ(mf, tmp_succ, &sc, jt->targets[ti]->id);
                }
            }

            if (mir_op_is_terminator(inst->op)) {
                falls_through = 0;
            }
        }

        if (falls_through && bi + 1u < n) {
            mir_add_succ(mf, tmp_succ, &sc, bi + 1u);
        }

        b->succ_count = sc;

        if (sc > 0) {
            b->succs = ir_pool_alloc(&mf->pool, sc * sizeof *b->succs, 4);
            memcpy(b->succs, tmp_succ, sc * sizeof *b->succs);
        } else {
            b->succs = NULL;
        }

        {
            uint32_t j;

            for (j = 0; j < sc; ++j) {
                ++pred_counts[b->succs[j]];
            }
        }
    }

    for (bi = 0; bi < n; ++bi) {
        MirBlock *b = mf->blocks[bi];

        b->pred_count = pred_counts[bi];

        if (b->pred_count > 0) {
            b->preds = ir_pool_alloc(&mf->pool, b->pred_count * sizeof *b->preds, 4);
        }
    }

    for (bi = 0; bi < n; ++bi) {
        MirBlock *b = mf->blocks[bi];
        uint32_t j;

        for (j = 0; j < b->succ_count; ++j) {
            uint32_t s = b->succs[j];

            mf->blocks[s]->preds[pred_pos[s]++] = bi;
        }
    }

    free(pred_counts);
    free(pred_pos);
    free(tmp_succ);
}

/* Registry of user-owned symbol names, a small open-addressing hash set */
static char **user_symbol_table;
static size_t user_symbol_capacity;
static size_t user_symbol_count;

static size_t user_symbol_hash(const char *name)
{
    size_t hash = 5381;

    while (*name) {
        hash = hash * 33 + (unsigned char)*name;
        ++name;
    }

    return hash;
}

void mir_clear_user_symbols(void)
{
    for (size_t i = 0; i < user_symbol_capacity; ++i) {
        free(user_symbol_table[i]);
    }

    free(user_symbol_table);
    user_symbol_table = NULL;
    user_symbol_capacity = 0;
    user_symbol_count = 0;
}

int mir_user_symbol(const char *sym)
{
    size_t slot;

    if (!sym || !sym[0]) {
        return 0;
    }

    // Everything the compiler owns starts with two underscores, so only those names need a lookup
    if (sym[0] != '_' || sym[1] != '_') {
        // Absolute address spellings such as $0000 are not named objects
        return sym[0] != '$' && !(sym[0] >= '0' && sym[0] <= '9');
    }

    if (!user_symbol_capacity) {
        return 0;
    }

    slot = user_symbol_hash(sym) & (user_symbol_capacity - 1);

    while (user_symbol_table[slot]) {
        if (!strcmp(user_symbol_table[slot], sym)) {
            return 1;
        }

        slot = (slot + 1) & (user_symbol_capacity - 1);
    }

    return 0;
}

void mir_register_user_symbol(const char *name)
{
    size_t slot;

    if (!name || !name[0] || mir_user_symbol(name)) {
        return;
    }

    // Keep the table at most half full so probes stay short
    if ((user_symbol_count + 1) * 2 > user_symbol_capacity) {
        char **old = user_symbol_table;
        size_t old_capacity = user_symbol_capacity;

        user_symbol_capacity = old_capacity ? old_capacity * 2 : 256;
        user_symbol_table = calloc(user_symbol_capacity, sizeof *user_symbol_table);

        if (!user_symbol_table) {
            fputs("zicc: out of memory in mir_register_user_symbol\n", stderr);
            exit(EXIT_FAILURE);
        }

        for (size_t i = 0; i < old_capacity; ++i) {
            if (!old[i]) {
                continue;
            }

            slot = user_symbol_hash(old[i]) & (user_symbol_capacity - 1);

            while (user_symbol_table[slot]) {
                slot = (slot + 1) & (user_symbol_capacity - 1);
            }

            user_symbol_table[slot] = old[i];
        }

        free(old);
    }

    slot = user_symbol_hash(name) & (user_symbol_capacity - 1);

    while (user_symbol_table[slot]) {
        slot = (slot + 1) & (user_symbol_capacity - 1);
    }

    user_symbol_table[slot] = malloc(strlen(name) + 1);

    if (!user_symbol_table[slot]) {
        fputs("zicc: out of memory in mir_register_user_symbol\n", stderr);
        exit(EXIT_FAILURE);
    }

    strcpy(user_symbol_table[slot], name);
    ++user_symbol_count;
}
