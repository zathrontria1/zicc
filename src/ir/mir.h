#ifndef ZICC_MIR_H
#define ZICC_MIR_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "ir.h"

// Physical 65816 registers
typedef enum {
    REG_NONE = 0,
    REG_A,
    REG_X,
    REG_Y,
    REG_S
} MirPhysReg;

// Register, flag, and DP scratch word bitmasks for def/use/clobber analysis
enum {
    MR_NONE = 0u,
    MR_A = 1u << 0,
    MR_X = 1u << 1,
    MR_Y = 1u << 2,
    MR_S = 1u << 3,
    MR_N = 1u << 4,
    MR_Z = 1u << 5,
    MR_C = 1u << 6,
    MR_V = 1u << 7,
    MR_FLAGS = MR_N | MR_Z | MR_C | MR_V,
    MR_NZ = MR_N | MR_Z,
    MR_DP_SHIFT = 8u,
    MR_ALL_DP = 0x00FFFF00u, // $02..$21 (16 words)
    MR_DP_CTR = 1u << 24, // $00..$01 leaf loop counter word
    MR_MEM = 1u << 25 // observable memory read/write barrier
};

static inline uint32_t mir_dp_bit(uint32_t word_index)
{
    return word_index < 16u ? (1u << (MR_DP_SHIFT + word_index)) : 0u;
}

// Register allocation classes for virtual registers
typedef enum {
    RC_ANY = 0,
    RC_ACC,
    RC_INDEX,
    RC_DP_PTR,
    RC_DP_WORD,
    RC_PAIR32
} MirRegClass;

// Allocation tier assigned by mir_regalloc.c
typedef enum {
    TIER_UNASSIGNED = -1,
    TIER_PHYS = 0,
    TIER_DP = 1,
    TIER_STACK = 2
} MirTier;

typedef struct {
    uint32_t id;
    MirRegClass reg_class;
    uint8_t byte_width; // 1, 2, or 4
    uint8_t is_ptr;
    uint8_t prefer_loop_y;
    uint8_t split_save; // stack home for a value saved only around a cold call
    int8_t tier;
    uint16_t loc; // MirPhysReg, DP word 0..15, or MirStackSlot id
} MirVReg;

// Symbol modifier for immediate/address operands
typedef enum {
    SYM_MOD_NONE = 0,
    SYM_MOD_LOWORD,
    SYM_MOD_BANKBYTE,
    SYM_MOD_HIWORD,
    SYM_MOD_BANK_BASE // .bankbyte(symbol) * $10000 for a low-word cursor
} MirSymMod;

// MIR operand kinds
typedef enum {
    MOP_NONE = 0,
    MOP_PHYS,
    MOP_VREG,
    MOP_IMM,
    MOP_DP_SLOT,
    MOP_STACK_SLOT,
    MOP_SYM,
    MOP_LABEL
} MirOpndKind;

enum { MIR_IGNORE_LOW = 1, MIR_IGNORE_HIGH = 2 };

typedef struct {
    MirOpndKind kind;
    MirPhysReg phys;
    uint32_t vreg;
    int32_t imm;
    uint32_t slot_id;
    int32_t offset;
    uint8_t dp_addr; // direct page byte address ($00..$FF)
    uint8_t is_zp;
    uint8_t is_far;
    uint8_t ignored_read_byte; // Travels with the memory operand when a load folds into another instruction
    MirSymMod sym_mod;
    const char *sym;
    uint32_t label_block;
} MirOpnd;

// 65816 addressing modes
typedef enum {
    AM_IMP = 0, // implied (rts, inx, tax, clc)
    AM_ACC, // accumulator (asl a, lsr a, inc a)
    AM_IMM, // immediate (#$1234)
    AM_DP, // direct page (z:$02)
    AM_DP_X, // direct page indexed by X (z:$02,x)
    AM_DP_Y, // direct page indexed by Y (z:$02,y)
    AM_ABS, // absolute 16-bit (a:_foo)
    AM_ABS_X, // absolute indexed by X (a:_foo,x)
    AM_ABS_Y, // absolute indexed by Y (a:_foo,y)
    AM_LONG, // 24-bit absolute long (f:_foo)
    AM_LONG_X, // 24-bit absolute long indexed by X (f:_foo,x)
    AM_STACK, // stack relative (n,s)
    AM_IND_DP, // direct page indirect ((dp))
    AM_IND_DP_Y, // direct page indirect indexed ((dp),y)
    AM_IND_LONG, // direct page indirect long ([dp])
    AM_IND_LONG_Y, // direct page indirect long indexed ([dp],y)
    AM_IND_STACK_Y, // stack relative indirect indexed ((n,s),y)
    AM_IND_ABS, // absolute indirect (jmp (a:addr))
    AM_IND_ABS_X, // absolute indexed indirect (jmp (table,x))
    AM_REL // relative branch target (beq L1)
} MirMode;

// Accumulator width requirement tracked by mir_width.c
typedef enum {
    MW_ANY = 0, // width-agnostic (index ops, branches, flags)
    MW_A8, // requires 8-bit accumulator (M=1)
    MW_A16, // requires 16-bit accumulator (M=0)
    MW_SET_A8, // sep #$20 transition
    MW_SET_A16 // rep #$20 transition
} MirWidthReq;

// Typed 65816 machine opcodes and pre-emit pseudos
typedef enum {
    M65_NOP = 0,

    // Loads and stores
    M65_LDA,
    M65_LDX,
    M65_LDY,
    M65_STA,
    M65_STX,
    M65_STY,
    M65_STZ,

    // Register transfers
    M65_TAX,
    M65_TXA,
    M65_TAY,
    M65_TYA,
    M65_TXY,
    M65_TYX,
    M65_TSX,
    M65_TSC,
    M65_TCS,
    M65_TCD,
    M65_TDC,
    M65_XBA,

    // Stack operations
    M65_PHA,
    M65_PLA,
    M65_PHX,
    M65_PLX,
    M65_PHY,
    M65_PLY,
    M65_PHB,
    M65_PLB,
    M65_PHK,
    M65_PHD,
    M65_PLD,
    M65_PHP,
    M65_PLP,
    M65_PEA,
    M65_PEI,
    M65_PER,

    // Arithmetic, logic, shifts, comparisons
    M65_ADC,
    M65_SBC,
    M65_AND,
    M65_ORA,
    M65_EOR,
    M65_BIT,
    M65_CMP,
    M65_CPX,
    M65_CPY,
    M65_INC,
    M65_DEC,
    M65_INX,
    M65_DEX,
    M65_INY,
    M65_DEY,
    M65_ASL,
    M65_LSR,
    M65_ROL,
    M65_ROR,
    M65_TRB,
    M65_TSB,

    // Status flags and mode switches
    M65_CLC,
    M65_SEC,
    M65_CLD,
    M65_SED,
    M65_SEP,
    M65_REP,

    // Control flow
    M65_BRA,
    M65_BRL,
    M65_BEQ,
    M65_BNE,
    M65_BCC,
    M65_BCS,
    M65_BMI,
    M65_BPL,
    M65_BVC,
    M65_BVS,
    M65_JMP,
    M65_JML,
    M65_JSR,
    M65_JSL,
    M65_RTS,
    M65_RTL,
    M65_RTI,

    // Block moves
    M65_MVN,
    M65_MVP,

    // Pre-emit MIR pseudos
    MP_COPY,
    MP_CALL,
    MP_TAILCALL,
    MP_MVN,
    MP_INLINE_MARK,
    MP_COMMENT,
    MP_UNREACHABLE,
    MP_RAW // Basic asm (wai or nop) is a memory barrier with no register or scratch inputs
} MirOp;

typedef struct MirInst MirInst;
typedef struct MirBlock MirBlock;
typedef struct MirFunc MirFunc;

// Stack slot allocated in a MIR function's frame
typedef struct {
    uint32_t id;
    uint32_t size;
    uint32_t align;
    int32_t frame_offset; // resolved offset from frame base (Y or SP)
    uint8_t is_param; // 1 if incoming stack argument slot above return address
    uint8_t is_spill;
    uint8_t addr_taken;
    int32_t param_offset; // incoming offset above return address
    char name[64];
} MirStackSlot;

enum { MIR_CALL_FORWARD_WORDS = 0x200u };

struct MirInst {
    uint32_t id;
    MirOp op;
    MirMode mode;
    MirWidthReq width_req;

    MirOpnd dst; // used by MP_COPY
    MirOpnd src; // primary 65816 operand

    uint32_t defs; // MirRegMask bits written
    uint32_t uses; // MirRegMask bits read
    uint32_t clobbers; // extra MirRegMask bits clobbered (e.g. calls)

    uint8_t is_volatile;
    uint8_t is_frame_access;
    uint8_t is_long_call;
    int16_t stack_delta; // signed SP delta (+2 for pla, -2 for pha)

    // Extra fields for pseudos (MP_CALL, MP_MVN, MP_INLINE_MARK, MP_COMMENT)
    const char *text;
    const char *text2;
    uint32_t aux;

    MirInst *prev;
    MirInst *next;
};

struct MirBlock {
    uint32_t id;
    char name[32];
    uint32_t loop_depth;
    uint8_t cold;

    MirInst *first;
    MirInst *last;
    uint32_t inst_count;

    uint32_t *preds;
    uint32_t pred_count;
    uint32_t *succs;
    uint32_t succ_count;

    uint8_t entry_m8; // width state at block entry computed by mir_width.c
    uint8_t exit_m8; // width state at block exit
};

typedef struct {
    const char *name;
    const uint8_t *bytes;
    size_t len;
} MirRodataTable;

typedef struct {
    MirBlock **targets;
    uint32_t count;
} MirJumpTable;

struct MirFunc {
    IrPool pool;

    char name[128];
    uint32_t func_id;
    const IrFunc *ir_func;

    uint8_t is_interrupt;
    uint8_t interrupt_kind;
    uint8_t is_internal;
    uint8_t is_long_return;
    uint8_t force_y_frame; // honor --no-stack-frames for functions with stack accesses
    uint8_t uses_y_frame; // 0 = stack-relative n,s, 1 = frame pointer Y (n,y)
    uint8_t saves_y; // 1 if prologue pushes/pops Y
    uint8_t borrows_dp0; // 1 if $00..$01 counter borrowed with save/restore
    uint8_t regalloc_done;
    uint8_t width_placed;
    uint8_t frame_lowered;
    uint8_t has_unknown_call;

    uint32_t frame_bytes; // total local stack frame bytes
    uint32_t dp_used_mask; // bitmask of $02..$21 words (bits 0..15) touched

    MirVReg *vregs;
    uint32_t vreg_count;
    uint32_t vreg_cap;

    MirStackSlot *slots;
    uint32_t slot_count;
    uint32_t slot_cap;

    MirBlock **blocks;
    uint32_t block_count;
    uint32_t block_cap;

    MirJumpTable *jump_tables;
    uint32_t jump_table_count;
    uint32_t jump_table_cap;

    MirRodataTable *rodata_tables;
    uint32_t rodata_count;
    uint32_t rodata_cap;

    uint32_t next_inst_id;
};

// Operand constructors
MirOpnd mop_none(void);
MirOpnd mop_phys(MirPhysReg reg);
MirOpnd mop_vreg(uint32_t vreg);
MirOpnd mop_imm(int32_t imm);
MirOpnd mop_imm_sym(const char *sym, int32_t offset, MirSymMod mod);
MirOpnd mop_dp(uint8_t dp_addr);
MirOpnd mop_stack(uint32_t slot_id, int32_t offset);
MirOpnd mop_sym(const char *name, int32_t offset, uint8_t is_zp, uint8_t is_far);

/* A user symbol is any C or ca65 name the program defines or declares, including file-local statics
   Compiler-owned names (scratch words, labels, tables) are never registered */
void mir_register_user_symbol(const char *name);
void mir_clear_user_symbols(void);
int mir_user_symbol(const char *sym);
MirOpnd mop_label(uint32_t block_id);

// Opcode metadata queries
const char *mir_op_name(MirOp op);
const char *mir_phys_name(MirPhysReg reg);
const char *mir_mode_name(MirMode mode);
int mir_op_is_branch(MirOp op);
int mir_op_is_terminator(MirOp op);
int mir_op_mode_valid(MirOp op, MirMode mode);
uint32_t mir_return_uses(const MirFunc *mf);
uint32_t mir_dp_operand_width(const MirInst *inst);
uint32_t mir_dp_access_mask(const MirOpnd *operand, uint32_t bytes);
void mir_inst_compute_effects(MirInst *inst);

// Known runtime helper DP clobber mask (bits 0..15 for $02..$21); returns 1 if known
int mir_helper_dp_clobbers(const char *name, uint32_t *out_dp_mask);

// Function, block, vreg, slot, and instruction builders
MirFunc *mir_func_create(const char *name, uint32_t func_id);
void mir_func_destroy(MirFunc *mf);
MirBlock *mir_func_add_block(MirFunc *mf, const char *name);
uint32_t mir_func_add_vreg(MirFunc *mf, MirRegClass rc, uint8_t byte_width, uint8_t is_ptr);
uint32_t mir_func_add_slot(MirFunc *mf, const char *name, uint32_t size, uint32_t align);
const char *mir_func_add_rodata(MirFunc *mf, const char *name, const uint8_t *bytes, size_t len);
uint32_t mir_func_add_jump_table(MirFunc *mf, MirBlock *const *targets, uint32_t count);

MirInst *mir_inst_create(MirFunc *mf, MirOp op, MirMode mode, MirWidthReq wreq, MirOpnd src);
void mir_block_append(MirBlock *b, MirInst *inst);
void mir_block_insert_before(MirBlock *b, MirInst *pos, MirInst *inst);
void mir_block_insert_after(MirBlock *b, MirInst *pos, MirInst *inst);
void mir_block_remove(MirBlock *b, MirInst *inst);

MirInst *mir_emit(MirFunc *mf, MirBlock *b, MirOp op, MirMode mode,
                  MirWidthReq wreq, MirOpnd src);
MirInst *mir_emit_copy(MirFunc *mf, MirBlock *b, MirOpnd dst, MirOpnd src, MirWidthReq wreq);
MirInst *mir_emit_call(MirFunc *mf, MirBlock *b, const char *target, uint8_t is_long,
                       uint32_t clobber_mask);

void mir_func_rebuild_cfg(MirFunc *mf);
void mir_func_print(const MirFunc *mf, FILE *out);
int mir_func_verify(MirFunc *mf, FILE *err);

#endif
