#ifndef ZICC_IR_BACKEND_H
#define ZICC_IR_BACKEND_H

#include <stddef.h>
#include <stdint.h>
#include "../headers/ast.h"
#include "ir.h"
#include "mir.h"

// Callbacks bridging src/ir/ emission to the host program emitter without touching cg
typedef struct {
    void (*append_asm)(void *ctx, const char *text, size_t len);
    void (*need_helper)(void *ctx, const char *name);
    void (*need_arithmetic)(void *ctx);
    void (*need_float_format)(void *ctx);
    void (*need_int64_format)(void *ctx);
    unsigned (*alloc_label)(void *ctx);
    unsigned (*alloc_inline_label)(void *ctx);
    int (*lookup_dp_summary)(void *ctx, const char *name, uint32_t *writes);
    void (*record_dp_summary)(void *ctx, const char *name, uint32_t writes);
    const char *(*bank_call_entry)(Expr *call);
    int (*callback_signature_matches)(const Expr *call, const Symbol *target);
    const char *(*shift_table)(void *ctx, const uint8_t *bytes, size_t len);
} IrEmitCallbacks;

// Top-level compilation driver for one C function
void ir_driver_reset_caches(void);
void ir_compile_function(Parser *p, Function *f, int frame_address_visible,
                         const IrEmitCallbacks *cb, void *ctx);
void ir_seed_static_ranges(Parser *p);
void ir_prepare_private_arguments(Parser *p);
void ir_release_private_arguments(Parser *p);
void ir_apply_private_arguments(IrFunc *ir, int narrow);
int ir_private_argument_is_near(const Function *f, unsigned index);
Type ir_private_argument_type(const Function *f, unsigned index);
void ir_plan_private_abi(Parser *p);
void ir_apply_private_abi(IrFunc *ir, const Parser *p);

static inline unsigned ir_abi_param_count(const IrFunc *ir)
{
    if (ir->ast_func && ir->ast_func->private_abi.active) {
        return ir->ast_func->private_abi.count;
    }

    return ir->symbol && ir->symbol->param_count > 0 ? (unsigned)ir->symbol->param_count : 0;
}

// Individual ZIR and MIR pipeline passes (also callable directly by unit tests)
IrFunc *ir_lower_function(Parser *p, Function *f, char *reason, size_t reason_cap);
IrFunc *ir_preview_function(Parser *p, Function *f);
void ir_prepare_inlining(Parser *p, int (*prepare)(Function *),
                         void (*diagnose)(Location, const char *, ...));
unsigned ir_measure_natural_loops(IrFunc *f);
int ir_can_inline_for_loop_fusion(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn);
int ir_can_inline_fixed_fields(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn);
int ir_can_inline_local_addresses(Parser *p, const IrFunc *caller, const IrInst *call,
                                  Function *fn, int allow_partial);
unsigned ir_count_literal_call_arguments(const IrFunc *caller, const IrInst *call);
int ir_has_fixed_inline_address(const IrFunc *caller, IrValId argument);
unsigned ir_bind_literal_call_arguments(IrFunc *callee, const IrFunc *caller, const IrInst *call);
const IrInst *ir_aggregate_forward_target(const IrFunc *wrapper, const IrInst *call,
                                          uint8_t *source);
// A null block checks eligibility without changing the call
int ir_inline_fixed_aggregate_copy(Parser *p, IrFunc *caller, IrBlock *block, IrInst *call, Function *fn);
int ir_can_project_aggregate_arguments(Parser *p, const IrFunc *caller, const IrInst *call, Function *fn,
                                       unsigned cost, unsigned growth);
typedef enum {
    IR_ENTRY_CHECK_INLINE,
    IR_ENTRY_FORWARD_INLINE,
    IR_ENTRY_FOLD_CALL
} IrEntryStoreAction;

const IrInst *ir_find_call_entry_store(const IrFunc *caller, const IrInst *call);
int ir_forward_call_entry_store(const Parser *p, const IrFunc *caller, const IrInst *store,
                                IrFunc *callee, IrEntryStoreAction action);
IrFunc *ir_lower_inlined_function(Parser *p, Function *f, char *reason, size_t reason_cap);
void ir_mem2reg(IrFunc *f);
int ir_recover_scalar_slots(IrFunc *f);
void ir_legalize(IrFunc *f, const Parser *p);
void ir_legalize_switches(IrFunc *f);
void ir_known_optimize(IrFunc *f, const Parser *p);
int ir_compress_wide_counters(IrFunc *f);
int ir_collapse_counted_recurrences(IrFunc *f, const Parser *p);
int ir_fold_crc_shift_chains(IrFunc *f);
int ir_fold_periodic_stores(IrFunc *f);
int ir_fold_rom_table_selects(IrFunc *f, const Parser *p);
int ir_select_byte_sum(IrFunc *f);
int ir_select_adjacent_byte_pass(IrFunc *f);
int ir_forward_tested_loads(IrFunc *f);
void ir_compact_memory_loops(IrFunc *f, const Parser *p);
uint64_t ir_unsigned_max_at(const IrFunc *f, IrValId value, IrBlockId use_block);
typedef struct IrGuardIndex IrGuardIndex;
IrGuardIndex *ir_guard_index_create(const IrFunc *f);
void ir_guard_index_destroy(IrGuardIndex *index);
uint64_t ir_unsigned_max_with_guards(const IrFunc *f, const IrGuardIndex *guards, IrValId value,
                                     IrBlockId use_block);
void ir_early_exit_optimize(IrFunc *f, const Parser *p);
void ir_fold_exact_binary32_loops(IrFunc *f, const Parser *p);
int ir_same_read_expression(const IrFunc *f, IrValId a, IrValId b,
                            const Symbol *const *written_syms, uint32_t written_count,
                            int depth, IrValId iv_a, IrValId iv_b);
int ir_gvn_optimize(IrFunc *f, const Parser *p);
void ir_order_near_word_reads(IrFunc *f);
void ir_share_copy_offsets(IrFunc *f, const Parser *p);
void ir_delay_join_cursor_steps(IrFunc *f);
void ir_sink_single_use_loads(IrFunc *f);
void ir_split_global_reloads(IrFunc *f);
void ir_split_shared_compares(IrFunc *f);
int ir_return_known_flags(IrFunc *f);
int ir_hoist_shared_values(IrFunc *f);
int ir_share_neighbour_indexes(IrFunc *f);
int ir_version_bounded_word_rings(IrFunc *f);
void ir_loops_optimize(IrFunc *f, const Parser *p);
int ir_try_fuse_inlined_loop(IrFunc *f, IrBlockId inline_entry, const Parser *p);
int ir_unroll_short_loops(IrFunc *f);
int ir_version_near_byte_guards(IrFunc *f);
int ir_version_near_index_regions(IrFunc *f, const Parser *p);
int ir_version_word_divide_loops(IrFunc *f);
int ir_test_scaled_countdowns(IrFunc *f);
int ir_split_zero_quotient_prefix(IrFunc *f);
int ir_version_parallel_near_loops(IrFunc *f, const Parser *p);
int ir_const_integer(const IrFunc *f, IrValId id, uint64_t *constant);
int ir_compare_constants(IrCmpPred pred, IrType type, uint64_t left, uint64_t right);
const Symbol *ir_resolve_sym_root(const IrFunc *f, IrValId v);
MirFunc *mir_isel(IrFunc *f, const Parser *p, const IrEmitCallbacks *cb, void *ctx);
int mir_inst_writes_vreg(const MirInst *inst, uint32_t *out_vr);
int mir_inst_reads_vreg(const MirInst *inst, uint32_t *out_vr);
void mir_split_cold_call_values(MirFunc *mf);
void mir_drop_saves_kept_at_home(MirFunc *mf);
int mir_accumulator_live_after(const MirInst *inst);
void mir_find_param_homes(const MirFunc *mf, uint32_t *home_slot, MirInst **home_store);
void mir_prefer_param_slots(const MirFunc *mf, const uint32_t *home_slot, MirInst *const *home_store,
                            uint8_t *prefer_slot);
void mir_drop_param_home_copy(MirFunc *mf, MirInst *store);
uint32_t mir_block_weight(const MirBlock *block);
uint32_t *mir_estimate_frequency(const MirFunc *mf);
uint32_t *mir_count_slot_penalty(const MirFunc *mf, const uint32_t *frequency);
void mir_regalloc(MirFunc *mf, const Parser *p, const IrEmitCallbacks *cb, void *ctx);
void mir_peephole_optimize(MirFunc *mf, const Parser *p);
void mir_width_place(MirFunc *mf);
void mir_frame_lower(MirFunc *mf);
void mir_peephole_post(MirFunc *mf, const Parser *p);
void mir_fold_near_tail_calls(MirFunc *mf, const Parser *p);
void mir_emit_function(const MirFunc *mf, const Parser *p, const IrEmitCallbacks *cb, void *ctx);

#endif
