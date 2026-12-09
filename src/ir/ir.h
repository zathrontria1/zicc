#ifndef ZICC_IR_H
#define ZICC_IR_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "../headers/ast.h"

// Bump-allocated slab pool owned by a single IrFunc or MirFunc
typedef struct IrSlab {
    struct IrSlab *next;
    size_t capacity;
    size_t used;
    unsigned char data[];
} IrSlab;

typedef struct {
    IrSlab *head;
    size_t total_allocated;
} IrPool;

void ir_pool_init(IrPool *pool);
void *ir_pool_alloc(IrPool *pool, size_t size, size_t align);
char *ir_pool_strdup(IrPool *pool, const char *text);
void ir_pool_free(IrPool *pool);

// Target-aware scalar and pointer value types in ZIR
typedef enum {
    IR_VOID = 0,
    IR_I1,
    IR_I8,
    IR_U8,
    IR_I16,
    IR_U16,
    IR_I32,
    IR_U32,
    IR_I64,
    IR_U64,
    IR_F32,
    IR_F64,
    IR_PTR16,
    IR_PTR24
} IrType;

// Explicit 65816 / SNES address spaces carried on pointers and memory ops
typedef enum {
    AS_NONE = 0,
    AS_DP,
    AS_STACK,
    AS_NEAR,
    AS_LORAM,
    AS_FAR,
    AS_ROM,
    AS_HIRAM,
    AS_XBANK,
    AS_SRAM,
    AS_MMIO
} IrAddrSpace;

// Comparison predicates for IR_CMP
typedef enum {
    IR_CMP_EQ = 0,
    IR_CMP_NE,
    IR_CMP_ULT,
    IR_CMP_ULE,
    IR_CMP_UGT,
    IR_CMP_UGE,
    IR_CMP_SLT,
    IR_CMP_SLE,
    IR_CMP_SGT,
    IR_CMP_SGE
} IrCmpPred;

// Memory access qualifiers and alias hints
typedef enum {
    IR_MEM_NONE = 0,
    IR_MEM_VOLATILE = 1 << 0,
    IR_MEM_MMIO = 1 << 1,
    IR_MEM_INVARIANT = 1 << 2,
    IR_MEM_NON_ALIAS_STACK = 1 << 3,
    IR_MEM_NOWRAP = 1 << 4,
    IR_MEM_LOW_WRAM = 1 << 5, // every byte of this access lies in the bank zero WRAM mirror
    IR_MEM_PREFER_Y = 1 << 6, // Keep a shared near address away from X
    IR_MEM_IN_OBJECT = 1 << 7, // a loop guard keeps this indexed address inside its symbol
    IR_MEM_PREV_DATA = 1 << 8, // the preceding byte is in the same nonvolatile structure
    IR_MEM_INDEX_WRAP = 1 << 9, // the displacement came out of an index sum that may wrap at 64K
    IR_MEM_CURSOR_FIELD = 1 << 10 // the offset is a field of a loop's shared cursor
} IrMemFlags;

// ZIR instruction opcodes
typedef enum {
    IR_NOP = 0,
    IR_PARAM,
    IR_CONST,
    IR_UNDEF,
    IR_SYM_ADDR,
    IR_SLOT_ADDR,

    // Integer arithmetic and bitwise operations
    IR_ADD,
    IR_SUB,
    IR_USUB_SAT,
    IR_MUL,
    IR_PACK_MUL_COEFF, // Pack a signed coefficient's byte magnitude and sample XOR mask
    IR_PACKED_MUL, // Multiply the two bytes after XORing the sample into its selected byte
    IR_UDIV,
    IR_SDIV,
    IR_UMOD,
    IR_SMOD,
    IR_AND,
    IR_OR,
    IR_XOR,
    IR_SHL,
    IR_LSHR,
    IR_ASHR,
    IR_NEG,
    IR_NOT,
    IR_POPCOUNT8,
    IR_CRC8, // Eight shifts (MSB-first or reflected LSB-first) with polynomial feedback
    IR_TABLE_LOOKUP, // Read an immutable byte or word using a masked input or a byte offset

    // Floating-point arithmetic
    IR_FADD,
    IR_FSUB,
    IR_FMUL,
    IR_FDIV,
    IR_FNEG,

    // Comparisons and selections
    IR_CMP,
    IR_SELECT,

    // Conversions
    IR_ZEXT,
    IR_SEXT,
    IR_TRUNC,
    IR_BOOL,
    IR_PTR_TO_INT,
    IR_INT_TO_PTR,
    IR_NEAR_TO_FAR,
    IR_FAR_TO_NEAR,
    IR_FTOI,
    IR_ITOF,
    IR_FEXT,
    IR_FTRUNC,

    // Address arithmetic
    IR_PTR_ADD,
    IR_PTR_DIFF, // Near pointer difference in bytes before division by element size

    // Memory and local slot operations
    IR_LOAD,
    IR_STORE,
    IR_SLOT_LOAD,
    IR_SLOT_STORE,
    IR_MEMCPY,
    IR_MEMSET, // Near byte fill with a nonzero 16-bit count
    IR_ADJACENT_BYTE_PASS, // Compare and exchange each ascending pair in a near byte array
    IR_BYTE_SUM, // Unsigned near byte sum, with a 16-bit seed and a count that wraps at zero
    IR_BITFIELD_GET,
    IR_BITFIELD_SET,

    // Calls, divmod pairing, and special markers
    IR_CALL,
    IR_VA_START,
    IR_RESULT_ADDR,
    IR_INLINE_ASM,
    IR_INLINE_MARK,
    IR_DIVMOD_REM,

    // Block terminators (must be the final instruction in a block)
    IR_BR,
    IR_COND_BR,
    IR_SWITCH,
    IR_RET,
    IR_UNREACHABLE
} IrOp;

typedef uint32_t IrValId;
typedef uint32_t IrBlockId;
typedef uint32_t IrSlotId;

#define IR_VAL_NONE 0u
#define IR_BLOCK_NONE 0xFFFFFFFFu
#define IR_SLOT_NONE 0xFFFFFFFFu

typedef struct IrInst IrInst;
typedef struct IrBlock IrBlock;
typedef struct IrFunc IrFunc;

// Recomputable known-bits and signed/unsigned value-range facts for one SSA value
typedef struct {
    uint32_t zero_mask; // bits proven to be 0
    uint32_t one_mask; // bits proven to be 1
    int32_t min;
    int32_t max;
    uint32_t umin;
    uint32_t umax;
    uint8_t valid;
    uint8_t signed_valid; // 1 when [min..max] is a sound signed 32-bit bound
} IrKnown;

// SSA value definition record (index 0 is reserved as IR_VAL_NONE)
typedef struct {
    IrValId id;
    IrType type;
    IrAddrSpace addr_space;
    uint8_t is_param; // 1 for block parameter, 0 for instruction result
    IrBlockId def_block;
    uint32_t def_param_index;
    IrInst *def_inst;
    uint32_t use_count;
    IrKnown known;
} IrValue;

// Explicit local stack slot (locals, parameters, aggregates, copy temps)
typedef struct {
    IrSlotId id;
    uint32_t size;
    uint32_t align;
    IrType scalar_type;
    IrAddrSpace scalar_addr_space;
    uint8_t addr_taken;
    uint8_t is_volatile;
    uint8_t is_param;
    uint8_t is_copy_temp;
    uint8_t uses_incoming_stack;
    uint8_t is_aggregate;
    uint8_t promoted; // set to 1 after ir_mem2reg promotes this slot to SSA
    int32_t param_index; // -1 if not an incoming C parameter
    Symbol *symbol;
    char name[64];
} IrSlot;

// Switch jump table arm
typedef struct {
    int64_t value;
    IrBlockId target;
} IrSwitchCase;

// Instruction argument list used by branches and calls
typedef struct {
    IrValId *items;
    uint32_t count;
    uint32_t capacity;
} IrValList;

// Single ZIR instruction in a block's doubly-linked list
struct IrInst {
    uint32_t id;
    IrOp op;
    IrType type;
    IrAddrSpace addr_space;
    IrValId result; // IR_VAL_NONE if void / no SSA result
    IrBlockId block_id;

    // Primary SSA operands (up to 3 inline for fast common-case access)
    IrValId ops[3];
    uint8_t op_count;

    // Extra operation-specific payload
    union {
        struct {
            uint32_t index;
        } param;

        struct {
            uint64_t u64;
        } imm;

        struct {
            uint8_t reflected; // 0 = MSB-first left shift, 1 = reflected LSB-first right shift
        } crc;

        struct {
            const uint8_t *bytes;
            uint16_t size;
            uint8_t mask;
        } lookup;

        struct {
            Symbol *sym;
            String *str;
            const char *name;
            int32_t offset;
            int32_t fixed_bank; // -1 if unknown
            uint8_t is_func_adapter;
            uint8_t is_wide_adapter;
        } sym;

        struct {
            IrSlotId slot_id;
            int32_t offset;
            uint32_t mem_flags;
        } slot;

        struct {
            IrCmpPred pred;
        } cmp;

        struct {
            int32_t imm_offset;
            uint32_t scale;
            uint32_t flags;
        } ptr_add;

        struct {
            uint32_t flags;
            uint8_t access_bytes;
            uint8_t declared_array_element; // This access must stay inside its named array
        } mem;

        struct {
            uint32_t size_bytes;
            const Symbol *src_bank_symbol; // ROM array bank for a counted byte copy
            IrAddrSpace dst_as;
            IrAddrSpace src_as;
            int32_t dst_bank;
            int32_t src_bank;
            uint8_t is_volatile;
        } copy;

        struct {
            uint8_t bit_shift;
            uint8_t bit_width;
            uint8_t is_signed;
            IrType storage_type;
            uint32_t mem_flags;
        } bitfield;

        struct {
            Symbol *callee;
            const char *callee_name;
            Expr *source_call; // Original call provides the callback signature and argument extents
            IrValId callee_val; // IR_VAL_NONE for direct calls
            IrValList args;
            IrType *arg_types;
            uint32_t *arg_sizes; // non-zero for aggregate-by-value args
            uint16_t fixed_param_count;
            uint8_t is_variadic;
            uint8_t is_long_call;
            uint8_t is_helper;
            uint8_t has_sret;
            IrValId sret_ptr; // destination near address pushed for aggregate return
            uint8_t req_float_fmt;
            uint8_t req_int64_fmt;
        } call;

        struct {
            uint32_t fixed_arg_bytes;
        } va;

        struct {
            const char *asm_text;
        } inline_asm;

        struct {
            Symbol *callee;
            const char *name;
            uint32_t mark_id;
        } inline_mark;

        struct {
            IrBlockId target;
            IrValList args;
        } br;

        struct {
            IrBlockId true_target;
            IrBlockId false_target;
            IrValList true_args;
            IrValList false_args;
        } cond_br;

        struct {
            IrBlockId default_target;
            IrSwitchCase *cases;
            uint32_t case_count;
            uint32_t case_cap;
        } sw;

        struct {
            uint32_t sret_size;
        } ret;
    } u;

    IrInst *prev;
    IrInst *next;
};

// Basic block with SSA block parameters
struct IrBlock {
    IrBlockId id;
    char name[32];

    IrValId *params;
    uint32_t param_count;
    uint32_t param_cap;

    IrInst *first;
    IrInst *last;
    uint32_t inst_count;

    // Recomputable CFG and dominance metadata
    IrBlockId *preds;
    uint32_t pred_count;
    IrBlockId *succs;
    uint32_t succ_count;

    IrBlockId idom;
    uint32_t dom_depth;
    uint32_t dom_tin;
    uint32_t dom_tout;
    uint32_t rpo_index;
    uint32_t loop_depth;
    uint8_t reachable;
    uint8_t cold;
};

// Affine induction variable metadata discovered by ir_loops.c
typedef struct {
    IrValId header_param;
    IrValId base_val;
    int32_t step;
    uint8_t width_bytes;
    uint8_t nowrap;
} IrIndVar;

// Natural loop descriptor discovered by ir_loops.c
typedef struct {
    uint32_t id;
    IrBlockId header;
    IrBlockId preheader;
    uint32_t depth;
    uint32_t parent_loop; // 0xFFFFFFFFu if top-level
    IrBlockId *blocks;
    uint32_t block_count;
    IrIndVar *ivs;
    uint32_t iv_count;
} IrLoop;

// Complete ZIR function owning all of its blocks, values, slots, and memory pool
struct IrFunc {
    IrPool pool;

    char name[128];
    uint32_t func_id;
    Symbol *symbol;
    Function *ast_func;
    const Parser *parser;

    IrType ret_type;
    IrAddrSpace ret_addr_space;
    uint32_t ret_size; // byte size for aggregate-by-value return

    uint8_t is_variadic;
    uint8_t is_interrupt;
    uint8_t interrupt_kind;
    uint8_t is_internal;
    uint8_t is_long_return;
    uint8_t has_sret;
    uint8_t has_volatile;
    uint8_t inlined_calls;
    uint8_t exposes_inlined_frame;
    uint8_t uses_varargs;
    uint8_t uses_wide;

    IrSlot *slots;
    uint32_t slot_count;
    uint32_t slot_cap;

    IrValue *values;
    uint32_t value_count;
    uint32_t value_cap;

    IrBlock **blocks;
    uint32_t block_count;
    uint32_t block_cap;

    uint32_t next_inst_id;

    // Recomputable CFG order and loop table
    IrBlockId *rpo_order;
    uint32_t rpo_count;
    uint8_t cfg_valid;
    uint8_t dom_valid;

    IrLoop *loops;
    uint32_t loop_count;
};

// Type helper queries
int ir_type_is_int(IrType t);
int ir_type_is_signed(IrType t);
int ir_type_is_float(IrType t);
int ir_type_is_ptr(IrType t);
uint32_t ir_type_bytes(IrType t);
uint32_t ir_type_bits(IrType t);
int ir_op_is_terminator(IrOp op);
int ir_op_has_side_effect(IrOp op);
const char *ir_type_name(IrType t);
const char *ir_addr_space_name(IrAddrSpace as);
const char *ir_op_name(IrOp op);
const char *ir_cmp_pred_name(IrCmpPred pred);

// Function lifecycle
IrFunc *ir_func_create(const char *name, IrType ret_type, IrAddrSpace ret_as);
void ir_func_destroy(IrFunc *f);

// Slot and block creation
IrSlotId ir_func_add_slot(IrFunc *f, const char *name, uint32_t size, uint32_t align,
                          IrType scalar_type, IrAddrSpace scalar_as);
IrBlock *ir_func_add_block(IrFunc *f, const char *name);
IrValId ir_block_add_param(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as);

// Instruction creation and list editing
IrInst *ir_inst_create(IrFunc *f, IrOp op, IrType type, IrAddrSpace as);
void ir_block_append(IrBlock *b, IrInst *inst);
void ir_block_insert_before(IrBlock *b, IrInst *pos, IrInst *inst);
void ir_block_remove(IrBlock *b, IrInst *inst);

// Convenience instruction builders (allocate and append to block b)
IrInst *ir_build_param(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as, uint32_t param_index);
IrInst *ir_build_const(IrFunc *f, IrBlock *b, IrType type, uint64_t u64);
IrInst *ir_build_undef(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as);
IrInst *ir_build_sym_addr(IrFunc *f, IrBlock *b, IrType ptr_type, IrAddrSpace as,
                          Symbol *sym, String *str, const char *name, int32_t offset,
                          int32_t fixed_bank);
IrInst *ir_build_slot_addr(IrFunc *f, IrBlock *b, IrSlotId slot_id, int32_t offset);
IrInst *ir_build_fixed_memcpy(IrFunc *f, IrBlock *b, IrValId dst, IrValId src,
                              IrAddrSpace dst_as, IrAddrSpace src_as, uint32_t size);
IrInst *ir_build_unary(IrFunc *f, IrBlock *b, IrOp op, IrType type, IrValId src);
IrInst *ir_build_binary(IrFunc *f, IrBlock *b, IrOp op, IrType type, IrValId lhs, IrValId rhs);
IrInst *ir_build_cmp(IrFunc *f, IrBlock *b, IrCmpPred pred, IrValId lhs, IrValId rhs);
IrInst *ir_build_select(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace as,
                        IrValId cond, IrValId tval, IrValId fval);
IrInst *ir_build_cast(IrFunc *f, IrBlock *b, IrOp op, IrType dst_type, IrAddrSpace dst_as,
                      IrValId src);
IrInst *ir_build_ptr_add(IrFunc *f, IrBlock *b, IrType ptr_type, IrAddrSpace as,
                         IrValId base, IrValId index, int32_t imm_offset, uint32_t scale,
                         uint32_t flags);
IrInst *ir_build_load(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace val_as, IrValId ptr,
                      IrAddrSpace mem_as, uint32_t mem_flags, uint8_t access_bytes);
IrInst *ir_build_store(IrFunc *f, IrBlock *b, IrValId ptr, IrValId val,
                       IrAddrSpace mem_as, uint32_t mem_flags, uint8_t access_bytes);
IrInst *ir_build_slot_load(IrFunc *f, IrBlock *b, IrType type, IrAddrSpace val_as,
                           IrSlotId slot_id, int32_t offset, uint32_t mem_flags);
IrInst *ir_build_slot_store(IrFunc *f, IrBlock *b, IrSlotId slot_id, int32_t offset,
                            IrValId val, uint32_t mem_flags);
IrInst *ir_build_br(IrFunc *f, IrBlock *b, IrBlockId target,
                    const IrValId *args, uint32_t arg_count);
IrInst *ir_build_cond_br(IrFunc *f, IrBlock *b, IrValId cond,
                         IrBlockId true_target, const IrValId *true_args, uint32_t true_count,
                         IrBlockId false_target, const IrValId *false_args, uint32_t false_count);
IrInst *ir_build_switch(IrFunc *f, IrBlock *b, IrValId val, IrBlockId default_target);
void ir_switch_add_case(IrFunc *f, IrInst *sw_inst, int64_t value, IrBlockId target);
IrInst *ir_build_ret(IrFunc *f, IrBlock *b, IrValId val);
IrInst *ir_build_unreachable(IrFunc *f, IrBlock *b);

// Value list helpers
void ir_vallist_push(IrFunc *f, IrValList *list, IrValId val);

// Every instruction that reads each value, so finding a value's consumers does not
// rescan the whole function. Each list follows block order and names an instruction once
typedef struct {
    uint32_t *first;   // value -> start of its readers in readers[]
    uint32_t *count;   // value -> number of distinct reading instructions
    IrInst **readers;
    uint32_t value_count;
} IrValueReaders;

void ir_value_readers_build(IrValueReaders *vr, const IrFunc *f);
void ir_value_readers_free(IrValueReaders *vr);

// SSA rewriting, CFG, dominators, and use counts
int ir_inst_uses_value(const IrInst *inst, IrValId value);
void ir_block_replace_uses(IrBlock *b, IrValId old_val, IrValId new_val);
void ir_func_replace_all_uses(IrFunc *f, IrValId old_val, IrValId new_val);
void ir_func_apply_remap(IrFunc *f, IrValId *remap, uint32_t remap_count);
void ir_func_recompute_uses(IrFunc *f);
void ir_func_rebuild_cfg(IrFunc *f);
void ir_func_compute_doms(IrFunc *f);
int ir_block_dominates(const IrFunc *f, IrBlockId a, IrBlockId b);
int ir_inst_may_stop_control(const IrInst *inst);
IrBlockId ir_next_certain_block(const IrFunc *f, const IrBlock *block);
void ir_dce(IrFunc *f);
void ir_cfg_simplify(IrFunc *f);
int ir_thread_jumps(IrFunc *f);

// Printing and mechanical verification
void ir_func_print(const IrFunc *f, FILE *out);
int ir_func_verify(IrFunc *f, FILE *err);

#endif
