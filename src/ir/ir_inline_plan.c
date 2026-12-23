// Select ordinary calls on ZIR and keep the bodies still referenced after inlining

#include "ir_backend.h"
#include <stdlib.h>
#include <string.h>

enum { INLINE_REFERENCE = 1, INLINE_EXPANSION = 2 };

typedef struct {
    IrFunc *body;
    unsigned calls;
    unsigned cost, index_cost, words, frame;
    unsigned local_frame; // frame bytes other than plain scalar parameters
    unsigned growth, depth;
    uint8_t recursive, state, live;
    unsigned loops, loop_branches;
    unsigned call_insts; // calls made by the body itself
    uint8_t has_calls, has_switch, has_asm, termination_wrapper;
    uint8_t prepared;
} InlineBody;

typedef struct {
    Parser *parser;
    InlineBody *bodies; // one per symbol present when planning began, plus one spare
    unsigned body_count;
    void (*diagnose)(Location, const char *, ...);
} InlineUnit;

static void report_forced_failure(const InlineUnit *unit, const Expr *site, const char *reason)
{
    unit->diagnose(site->location, "cannot always_inline '%s': %s", site->symbol->name, reason);
}

static InlineBody *inline_symbol(const InlineUnit *unit, const Symbol *symbol)
{
    unsigned index = (unsigned)(symbol - unit->parser->symbols);

    // Temporaries made while planning are never functions, so they share an empty spare entry
    if (index >= unit->body_count) {
        InlineBody *spare = &unit->bodies[unit->body_count];

        memset(spare, 0, sizeof *spare);
        return spare;
    }

    return &unit->bodies[index];
}

static InlineBody *inline_target(const InlineUnit *unit, const IrInst *inst)
{
    if (inst->op != IR_CALL || !inst->u.call.callee || inst->u.call.callee_val) {
        return NULL;
    }

    return inline_symbol(unit, inst->u.call.callee);
}

static unsigned instruction_cost(const IrFunc *body, const IrInst *inst)
{
    switch (inst->op) {
    case IR_NOP:
    case IR_PARAM:
    case IR_UNDEF:
    case IR_INLINE_MARK:
    case IR_BR:
    case IR_UNREACHABLE:
        return 0;
    case IR_SLOT_STORE: {
        const IrInst *value = body->values[inst->ops[0]].def_inst;

        return !value || value->op != IR_PARAM;
    }
    case IR_CALL:
        return 13;
    case IR_COND_BR:
        return 3;
    case IR_LOAD:
    case IR_STORE:
        // A volatile access cannot disappear through ordinary load or store folding
        return inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO) ? 3 : 1;
    case IR_MUL:
    case IR_UDIV:
    case IR_SDIV:
    case IR_UMOD:
    case IR_SMOD:
        return 9;
    case IR_ZEXT:
    case IR_SEXT:
    case IR_TRUNC:
        return ir_type_bits(inst->type) != ir_type_bits(body->values[inst->ops[0]].type);
    default:
        return 1;
    }
}

static int termination_wrapper(const IrFunc *body)
{
    const IrInst *ret = body->blocks[0]->last;
    const IrInst *call = ret ? ret->prev : NULL;
    const Symbol *target;
    uint64_t status;

    if (body->block_count != 1 || body->slot_count || body->symbol->param_count ||
        body->ret_type != IR_VOID || !ret || ret->op != IR_RET ||
        !call || call->op != IR_CALL || call->u.call.callee_val || call->type != IR_VOID) {
        return 0;
    }

    target = call->u.call.callee;
    if (!target || target->defined || target->internal || target->variadic ||
        target->interrupt || target->old_style) {
        return 0;
    }

    if (!strcmp(target->name, "abort")) {
        return !target->param_count && !call->u.call.args.count && !call->prev;
    }

    if (strcmp(target->name, "exit") || target->param_count != 1 ||
        call->u.call.args.count != 1 || target->params[0].base != TY_INT ||
        target->params[0].pointers || target->params[0].is_unsigned ||
        !ir_const_integer(body, call->u.call.args.items[0], &status)) {
        return 0;
    }

    for (const IrInst *inst = body->blocks[0]->first; inst != call; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_ZEXT && inst->op != IR_SEXT && inst->op != IR_TRUNC) {
            return 0;
        }
    }

    return 1;
}

static void measure_body(InlineBody *info)
{
    IrFunc *body = info->body;
    unsigned loops = ir_measure_natural_loops(body);

    info->loops = loops;
    info->termination_wrapper = (uint8_t)termination_wrapper(body);
    info->cost = loops * 32;

    for (unsigned i = 0; i < body->slot_count; ++i) {
        const IrSlot *slot = &body->slots[i];

        info->frame += (slot->size + 1u) & ~1u;

        if (!slot->promoted && (!slot->is_param || slot->addr_taken || slot->is_aggregate)) {
            info->local_frame += (slot->size + 1u) & ~1u;
        }

        if (!slot->is_aggregate) {
            info->words += (slot->size + 1u) / 2u;
        }
    }

    for (unsigned i = 0; i < body->block_count; ++i) {
        for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
            info->has_asm |= inst->op == IR_INLINE_ASM;

            if (body->blocks[i]->reachable) {
                uint64_t index;

                info->cost += instruction_cost(body, inst);
                if (inst->op == IR_PTR_ADD && inst->op_count == 2 &&
                    !ir_const_integer(body, inst->ops[1], &index)) {
                    info->index_cost += 2;
                }
                info->has_calls |= inst->op == IR_CALL;
                info->call_insts += inst->op == IR_CALL;
                info->has_switch |= inst->op == IR_SWITCH;
                info->loop_branches += inst->op == IR_COND_BR && body->blocks[i]->loop_depth != 0;
            }
        }
    }
}

static int simplify_inline_preview(Parser *p, IrFunc *preview)
{
    const IrInst *entry = preview->blocks[0]->last;
    int entry_guard = entry && entry->op == IR_COND_BR;

    ir_known_optimize(preview, p);
    entry_guard = entry_guard && preview->blocks[0]->last && preview->blocks[0]->last->op == IR_BR;
    ir_cfg_simplify(preview);
    ir_gvn_optimize(preview, p);
    ir_known_optimize(preview, p);
    ir_cfg_simplify(preview);
    return entry_guard;
}

static int literal_loop_inline(Parser *p, const IrFunc *caller, const IrInst *call,
                               const InlineBody *callee, unsigned growth)
{
    IrFunc *preview = ir_preview_function(p, callee->body->ast_func);
    InlineBody unbound = { .body = preview };
    InlineBody bound = { .body = preview };
    int profitable = 0;

    if (!preview) {
        return 0;
    }

    ir_legalize(preview, p);
    ir_mem2reg(preview);
    simplify_inline_preview(p, preview);
    measure_body(&unbound);

    // Count only branches that remain until the call's literal arguments are bound
    if (unbound.loop_branches >= 4 && ir_bind_literal_call_arguments(preview, caller, call)) {
        simplify_inline_preview(p, preview);
        measure_body(&bound);
        profitable = bound.loops && bound.loop_branches + 3 <= unbound.loop_branches &&
                     bound.cost <= 224 && growth + bound.cost <= 288;
    }

    ir_func_destroy(preview);
    return profitable;
}

static int literal_result_inline(Parser *p, const IrFunc *caller, const IrInst *call, const IrFunc *body)
{
    IrFunc *preview;
    unsigned argc = call->u.call.args.count;
    int scalar_result = 0;

    if (!body->has_sret || body->has_volatile || !call->u.call.has_sret ||
        !body->ret_size || body->ret_size > 4) {
        return 0;
    }

    for (unsigned i = 0; i < argc; ++i) {
        IrValId arg = call->u.call.args.items[i];
        uint64_t bits;

        if (!ir_type_is_int(caller->values[arg].type) || !ir_const_integer(caller, arg, &bits)) {
            return 0;
        }
    }

    preview = ir_preview_function(p, body->ast_func);
    if (!preview) {
        return 0;
    }

    ir_bind_literal_call_arguments(preview, caller, call);
    ir_legalize(preview, p);
    ir_recover_scalar_slots(preview);
    ir_mem2reg(preview);
    simplify_inline_preview(p, preview);

    const IrBlock *entry = preview->blocks[0];
    if (preview->block_count == 1 && entry->last && entry->last->op == IR_RET) {
        // One store must initialize the entire result without any other observable work
        for (const IrInst *inst = entry->first; inst != entry->last; inst = inst->next) {
            if (inst->op == IR_CONST || inst->op == IR_RESULT_ADDR || inst->op == IR_NOP) {
                continue;
            }

            if (inst->op != IR_STORE || scalar_result || inst->u.mem.access_bytes != body->ret_size ||
                (inst->u.mem.flags & (IR_MEM_VOLATILE | IR_MEM_MMIO))) {
                scalar_result = 0;
                break;
            }

            const IrInst *address = preview->values[inst->ops[0]].def_inst;
            IrValId value = inst->ops[1];
            IrType type = preview->values[value].type;
            uint64_t bits;

            scalar_result = address && address->op == IR_RESULT_ADDR && ir_type_is_int(type) &&
                            ir_type_bytes(type) == body->ret_size && ir_const_integer(preview, value, &bits);
            if (!scalar_result) {
                break;
            }
        }
    }

    ir_func_destroy(preview);
    return scalar_result;
}

static int smaller_than_call(const InlineBody *body, unsigned cost, unsigned argc);

static int literal_control_inline(Parser *p, const IrFunc *caller, const IrInst *call,
                                  const InlineBody *callee, int try_unroll)
{
    IrFunc *preview = ir_preview_function(p, callee->body->ast_func);
    int profitable = 0;

    if (!preview) {
        return 0;
    }

    unsigned bound = ir_bind_literal_call_arguments(preview, caller, call);

    // The selector alone can remove the switch even if a ROM address stays a far parameter
    if (bound) {
        ir_legalize(preview, p);
        ir_mem2reg(preview);

        int entry_guard = simplify_inline_preview(p, preview);

        if (try_unroll && ir_unroll_short_loops(preview)) {
            ir_known_optimize(preview, p);
            ir_gvn_optimize(preview, p);
            ir_cfg_simplify(preview);
        }

        if (callee->has_switch) {
            const IrInst *ret = preview->blocks[0]->last;
            uint64_t value;

            // Charge only the selected arm, even when it still has observable work
            if (preview->block_count == 1 && ret && ret->op == IR_RET) {
                InlineBody selected = { .body = preview };

                measure_body(&selected);

                if (bound == call->u.call.args.count &&
                    (!ret->op_count || ir_const_integer(preview, ret->ops[0], &value))) {
                    profitable = selected.cost <= 96;
                } else if (!preview->has_volatile && !selected.has_calls) {
                    // A fixed arm can reduce to one ROM read even when the data is external
                    profitable = smaller_than_call(&selected, selected.cost, call->u.call.args.count);
                }
            }
        } else if (entry_guard || try_unroll) {
            InlineBody selected = { .body = preview };
            unsigned guard_savings = callee->calls == 1 && callee->cost <= 96 ? 8u : 16u;

            measure_body(&selected);
            profitable = (entry_guard && selected.cost <= 112 && selected.cost + guard_savings <= callee->cost) ||
                         (try_unroll && !selected.loops && selected.cost <= 96);
        }
    }

    ir_func_destroy(preview);
    return profitable;
}

// Measure the callee after binding the call's literal arguments, so a site is priced by the code
// that remains once those constants fold
static int literal_site_body(Parser *p, const IrFunc *caller, const IrInst *call,
                             const InlineBody *callee, InlineBody *out)
{
    IrFunc *preview = ir_preview_function(p, callee->body->ast_func);
    int measured = 0;

    if (!preview) {
        return 0;
    }

    if (ir_bind_literal_call_arguments(preview, caller, call)) {
        ir_legalize(preview, p);
        ir_mem2reg(preview);
        simplify_inline_preview(p, preview);

        InlineBody bound = { .body = preview };

        measure_body(&bound);
        bound.body = NULL;
        *out = bound;
        measured = 1;
    }

    ir_func_destroy(preview);
    return measured;
}

// A body no larger than the call sequence it replaces cannot grow the caller. Any call it makes
// takes the place of the one removed here
static int smaller_than_call(const InlineBody *body, unsigned cost, unsigned argc)
{
    return !body->loops && !body->has_switch && body->call_insts <= 1u && !body->local_frame &&
           cost <= 13u * body->call_insts + 4u + 2u * argc;
}

static int terminal_wrapper_call(const IrFunc *caller, const IrInst *call)
{
    const IrInst *ret = caller->blocks[0]->last;
    uint64_t status;

    if (caller->block_count != 1 || !ret || ret->op != IR_RET) {
        return 0;
    }

    if (caller->ret_type != IR_VOID &&
        (strcmp(caller->symbol->name, "main") || call->type != IR_VOID || ret->op_count != 1 ||
         !ir_const_integer(caller, ret->ops[0], &status) || status)) {
        return 0;
    }

    for (const IrInst *inst = call->next; inst != ret; inst = inst->next) {
        if (inst->op != IR_CONST && inst->op != IR_NOP) {
            return 0;
        }
    }

    return 1;
}

static int straight_call_wrapper(const IrFunc *body)
{
    const IrBlock *entry = body->blocks[0];
    const IrInst *ret = entry->last;
    unsigned calls = 0;
    uint64_t ignored;

    if (body->block_count != 1 || body->has_volatile || !ret || ret->op != IR_RET ||
        (ret->op_count && !ir_const_integer(body, ret->ops[0], &ignored))) {
        return 0;
    }

    for (const IrInst *inst = entry->first; inst != ret; inst = inst->next) {
        if (inst->op == IR_CALL) {
            if (!inst->u.call.callee || inst->u.call.callee_val || ++calls > 2) {
                return 0;
            }
        } else if (ir_op_has_side_effect(inst->op) && inst->op != IR_INLINE_MARK &&
                   (inst->op != IR_SLOT_STORE || body->slots[inst->u.slot.slot_id].is_aggregate)) {
            return 0;
        }
    }

    return calls != 0;
}

static int direct_call_dispatch(const IrFunc *body)
{
    const IrInst *test = body->blocks[0]->last;
    unsigned branches = 0, calls = 0;

    if (body->ret_type != IR_VOID || !test || test->op != IR_COND_BR) {
        return 0;
    }

    for (unsigned i = 0; i < body->block_count; ++i) {
        for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
            if (inst->op == IR_CALL) {
                if (!inst->u.call.callee || inst->u.call.callee_val ||
                    (i != test->u.cond_br.true_target && i != test->u.cond_br.false_target)) {
                    return 0;
                }

                ++calls;
            } else if (inst->op == IR_COND_BR) {
                ++branches;
            } else if (ir_op_has_side_effect(inst->op) &&
                       !ir_op_is_terminator(inst->op) && inst->op != IR_SLOT_STORE) {
                return 0;
            }
        }
    }

    return branches == 1 && calls == 2;
}

static int wide_scalar_leaf(Parser *p, const InlineBody *callee)
{
    IrFunc *preview = ir_preview_function(p, callee->body->ast_func);
    unsigned parameters = 0, wide_parameters = 0, comparisons = 0;
    int compare_only = 1;
    int scalar = 1;

    if (!preview) {
        return 0;
    }

    ir_mem2reg(preview);
    ir_cfg_simplify(preview);
    ir_func_recompute_uses(preview);

    for (unsigned i = 0; i < preview->block_count && scalar; ++i) {
        for (const IrInst *inst = preview->blocks[i]->first; inst; inst = inst->next) {
            switch (inst->op) {
            case IR_PARAM:
                if (preview->values[inst->result].use_count) {
                    ++parameters;
                    wide_parameters += ir_type_is_int(inst->type) && ir_type_bytes(inst->type) == 8;
                }
                break;
            case IR_CMP:
                ++comparisons;
                break;
            case IR_NOP:
            case IR_CONST:
            case IR_SELECT:
            case IR_BOOL:
            case IR_ZEXT:
            case IR_SEXT:
            case IR_TRUNC:
            case IR_BR:
            case IR_COND_BR:
            case IR_RET:
                break;
            case IR_ADD:
            case IR_SUB:
            case IR_AND:
            case IR_OR:
            case IR_XOR:
            case IR_SHL:
            case IR_LSHR:
            case IR_ASHR:
            case IR_NEG:
            case IR_NOT:
            case IR_FNEG:
            case IR_FTOI:
            case IR_ITOF:
            case IR_FEXT:
            case IR_FTRUNC:
                compare_only = 0;
                break;
            default:
                scalar = 0;
                break;
            }
        }
    }

    ir_func_destroy(preview);
    return scalar && (parameters <= 1 || (compare_only && comparisons == 1 && parameters == 2 &&
                                           wide_parameters == 2 && ir_type_is_int(callee->body->ret_type) &&
                                           ir_type_bytes(callee->body->ret_type) <= 2));
}

static int cheap_inline_budget(const Parser *p, const InlineBody *caller, const InlineBody *callee,
                               const IrBlock *block, unsigned argc, unsigned literals,
                               unsigned fixed, unsigned cost)
{
    const IrFunc *body = callee->body;
    const Symbol *symbol = body->symbol;
    int cheap_leaf;
    int literal_site;
    int loop_leaf;
    int private_address_leaf;
    unsigned site_budget;
    unsigned caller_budget;
    unsigned pressure;
    unsigned benefit;

    cheap_leaf = ir_type_is_int(body->ret_type) && callee->words <= 3 &&
                 !callee->has_calls && !callee->loops && !body->has_volatile &&
                 (block->loop_depth || (symbol->internal && !symbol->address_taken && callee->calls == 1));

    if (cheap_leaf && cost <= (block->loop_depth ? 40u : 28u) &&
        caller->growth + cost <= (block->loop_depth ? 192u : 128u)) {
        return 1;
    }

    // Literal arguments can simplify computations, but volatile accesses still have to run
    literal_site = argc && argc == literals && callee->words <= 12 && !callee->loops &&
                   !body->has_volatile && !p->no_body_optimizations && !p->no_strength_reduction;
    loop_leaf = block->loop_depth && body->ret_type == IR_VOID && argc >= 2 && argc <= 4 &&
                !callee->loops && !callee->has_calls && !body->has_volatile;
    site_budget = symbol->inline_hint || literal_site || loop_leaf ? 96u : 32u;
    caller_budget = symbol->inline_hint ? 384u : literal_site || loop_leaf ? 192u : 128u;
    pressure = caller->words + callee->words;
    pressure = pressure > 14 ? (pressure - 14) * 8 : 0;
    benefit = 18 + argc * 4 + literals * 4 + (callee->frame ? 6 : 0) + (symbol->inline_hint ? 16 : 0);
    benefit += loop_leaf ? 12 : 0;

    if (cost <= site_budget && caller->growth + cost <= caller_budget && pressure + cost / 4 < benefit) {
        return 1;
    }

    private_address_leaf = fixed > literals && symbol->internal && !symbol->address_taken &&
                           callee->calls == 1 && !callee->has_calls && cost <= 96;

    if (fixed && (fixed + 1 >= argc || private_address_leaf) && !callee->loops && !body->has_volatile &&
        !p->no_body_optimizations && !p->no_strength_reduction &&
        cost <= 224 && caller->growth + cost <= 288) {
        // A bound address can turn indirect accesses into direct operands in the expanded body
        if (literals && cost <= 64 && callee->has_calls && direct_call_dispatch(body)) {
            return 1;
        }

        if (!callee->has_calls && (literals || cost <= 48 || private_address_leaf) &&
            (fixed == argc || fixed > literals || block->loop_depth)) {
            return 1;
        }
    }

    return 0;
}

static int ordinary_inline(const InlineUnit *unit, const InlineBody *caller,
                           const IrBlock *block, IrInst *call, const InlineBody *callee)
{
    const Parser *p = unit->parser;
    const IrFunc *body = callee->body;
    const Symbol *symbol = body->symbol;
    unsigned argc = call->u.call.args.count;
    unsigned literals = 0, fixed = 0;
    unsigned cost;
    int try_unroll;

    if (p->no_inline || symbol->noinline || symbol->always_inline ||
        !symbol->defined || symbol->old_style || body->is_variadic || body->uses_varargs ||
        body->is_interrupt || caller->body->is_interrupt ||
        callee->has_asm || callee->recursive || callee->state != 2 ||
        body->ast_func->jump_label_count || caller->body->ast_func->jump_label_count ||
        !strcmp(symbol->name, "main") || argc != (unsigned)symbol->param_count ||
        callee->depth + 1 >= INLINE_MAX_DEPTH || caller->frame + callee->frame + 64 > 764) {
        return 0;
    }

    if (body->uses_wide || caller->body->uses_wide) {
        unsigned total = callee->cost + callee->growth;

        if (!body->uses_wide || body->ast_func->aggregate_abi || body->ast_func->uses_bitfields ||
            caller->body->ast_func->aggregate_abi || body->has_volatile || callee->has_switch || callee->loops ||
            p->no_body_optimizations || p->no_strength_reduction || caller->growth + total > 288) {
            return 0;
        }

        // Preserve the evaluated arguments even if the clone uses only one of them
        return (argc && !p->no_known_values && total <= 128 &&
                ir_count_literal_call_arguments(caller->body, call) == argc) ||
               (!callee->has_calls && total <= 48 &&
                (ir_type_is_int(body->ret_type) || ir_type_is_float(body->ret_type)) &&
                wide_scalar_leaf(unit->parser, callee));
    }

    if (body->ast_func->aggregate_abi && !p->no_body_optimizations && !p->no_strength_reduction) {
        if (callee->cost <= 224 && caller->growth + callee->cost <= 288 &&
            (ir_aggregate_forward_target(body, call, NULL) ||
             ir_inline_fixed_aggregate_copy(unit->parser, caller->body, NULL, call, body->ast_func) ||
             (!p->no_known_values && !p->no_copy_selection &&
              literal_result_inline(unit->parser, caller->body, call, body)))) {
            return 1;
        }

        if (!caller->has_asm && callee->cost <= 512 && caller->growth + callee->cost <= INLINE_MAX_GROWTH &&
            ir_can_project_aggregate_arguments(unit->parser, caller->body, call, body->ast_func,
                                               callee->cost, caller->growth)) {
            return 1;
        }
    }

    unsigned local_growth = caller->growth + callee->cost + callee->growth;
    int partial_locals = !p->no_strength_reduction && !callee->has_switch && local_growth <= 112;

    if (!body->has_sret && !p->no_body_optimizations && !caller->has_asm && local_growth <= 128 &&
        ir_can_inline_local_addresses(unit->parser, caller->body, call, body->ast_func, partial_locals)) {
        return 1;
    }

    if (!body->ast_func->aggregate_abi && !caller->body->ast_func->aggregate_abi &&
        !p->no_body_optimizations && !p->no_strength_reduction && !body->has_volatile) {
        unsigned limit = body->ast_func->uses_bitfields ? 128 : 192;
        unsigned size = callee->cost + callee->growth;
        int candidate = body->ast_func->uses_bitfields ? !callee->loops && !callee->has_switch :
                                                       callee->calls == 1;

        if (candidate && size <= limit && caller->growth + size <= 288 &&
            ir_can_inline_fixed_fields(unit->parser, caller->body, call, body->ast_func)) {
            return 1;
        }
    }

    if (body->ast_func->aggregate_abi || body->ast_func->uses_bitfields ||
        caller->body->ast_func->aggregate_abi || caller->body->ast_func->uses_bitfields) {
        return 0;
    }

    cost = callee->cost + callee->growth;
    // In a loop, inlining lets induction and address reuse share runtime indexes
    if (!block->loop_depth) {
        cost += callee->index_cost;
    }

    if (callee->has_switch) {
        return argc && !callee->loops && (body->ret_type == IR_VOID || ir_type_is_int(body->ret_type)) &&
               !p->no_body_optimizations && !p->no_strength_reduction && !p->no_known_values &&
               cost <= 2048 && caller->growth + cost <= INLINE_MAX_GROWTH &&
               ir_count_literal_call_arguments(caller->body, call) == argc &&
               literal_control_inline(unit->parser, caller->body, call, callee, 0);
    }

    if (callee->loops == 1 && caller->loops && body->ret_type == IR_VOID && symbol->internal &&
        !callee->has_calls && !caller->has_asm && !p->no_body_optimizations &&
        !p->no_strength_reduction && !p->no_indexed_operands &&
        cost <= 224 && caller->growth + cost <= 288 &&
        ir_can_inline_for_loop_fusion(unit->parser, caller->body, call, body->ast_func)) {
        return 1;
    }

    // A private helper reached only here can lose its call and frame without duplicating code
    if (symbol->internal && !symbol->address_taken && callee->calls == 1 && callee->words <= 12 &&
        !caller->growth && !caller->has_asm && cost <= 192 && terminal_wrapper_call(caller->body, call)) {
        return 1;
    }

    if (block->loop_depth && callee->has_calls && cost <= 80 && caller->growth + cost <= 192 &&
        !p->no_body_optimizations && straight_call_wrapper(body)) {
        return 1;
    }

    if (!argc && (call->result || callee->calls == 1) && !callee->loops && !caller->has_asm && cost <= 96 &&
        (!call->result || (ir_type_is_int(call->type) && ir_type_bytes(call->type) <= 2)) &&
        caller->growth + cost <= 160 && !p->no_body_optimizations &&
        !p->no_strength_reduction && !p->no_known_values) {
        const IrInst *store = ir_find_call_entry_store(caller->body, call);

        if (ir_forward_call_entry_store(p, caller->body, store, callee->body, IR_ENTRY_CHECK_INLINE)) {
            return 1;
        }
    }

    for (unsigned i = 0; i < argc; ++i) {
        IrValId arg = call->u.call.args.items[i];
        uint64_t value;

        if (ir_const_integer(caller->body, arg, &value)) {
            ++literals;
            ++fixed;
        } else if (ir_type_is_ptr(caller->body->values[arg].type) &&
                   ir_has_fixed_inline_address(caller->body, arg)) {
            ++fixed;
        }
    }

    // Pressure in the caller does not matter when the body is no larger than its call
    if (!body->has_volatile && !caller->has_asm && caller->growth + cost <= INLINE_MAX_GROWTH &&
        !p->no_body_optimizations && smaller_than_call(callee, cost, argc)) {
        return 1;
    }

    // Try cheap cost heuristics before running a speculative literal-argument preview
    if (cheap_inline_budget(p, caller, callee, block, argc, literals, fixed, cost)) {
        return 1;
    }

    // Literal arguments can remove branches and arithmetic, so price the site by what remains
    if (literals && !callee->loops && !body->has_volatile && !caller->has_asm && cost <= 224 &&
        !p->no_body_optimizations && !p->no_strength_reduction && !p->no_known_values) {
        InlineBody bound;

        if (literal_site_body(unit->parser, caller->body, call, callee, &bound)) {
            unsigned bound_cost = bound.cost + callee->growth;

            // The removed call sequence pushed all argc arguments, including literals
            if (caller->growth + bound_cost <= INLINE_MAX_GROWTH &&
                smaller_than_call(&bound, bound_cost, argc)) {
                return 1;
            }

            // Nearly every argument folds into the body, which removes the stack arguments too
            if (fixed + 1u >= argc && bound_cost < cost && bound_cost <= 128u && callee->calls <= 4u &&
                caller->growth + bound_cost <= 288u) {
                return 1;
            }

            if (bound_cost < cost) {
                cost = bound_cost;

                if (cheap_inline_budget(p, caller, callee, block, argc, literals, fixed, cost)) {
                    return 1;
                }
            }
        }
    }

    if (literals && callee->calls == 1 && callee->loop_branches >= 4 && !body->has_volatile &&
        !p->no_body_optimizations && !p->no_strength_reduction && !p->no_known_values &&
        cost <= 384 && caller->growth + cost <= INLINE_MAX_GROWTH &&
        literal_loop_inline(unit->parser, caller->body, call, callee, caller->growth)) {
        return 1;
    }

    try_unroll = callee->loops && !p->no_loop_unroll &&
                 ((argc <= 2 && body->ret_type == IR_VOID && cost <= 144) ||
                  (!callee->has_calls && callee->loops == 1 && fixed == argc && literals));
    return argc && cost <= 224 && caller->growth + cost <= 288 &&
           (try_unroll || (body->blocks[0]->last && body->blocks[0]->last->op == IR_COND_BR)) &&
           !p->no_body_optimizations && !p->no_strength_reduction && !p->no_known_values &&
           ir_count_literal_call_arguments(caller->body, call) &&
           literal_control_inline(unit->parser, caller->body, call, callee, try_unroll);
}

static const char *forced_inline_problem(const InlineUnit *unit, const InlineBody *caller,
                                         const IrInst *call, const InlineBody *callee)
{
    const Symbol *symbol = call->u.call.callee;
    const IrFunc *body = callee->body;

    if (!body) {
        if (symbol->defined) {
            return "definition could not be lowered to ZIR";
        }

        return unit->parser->source_lto ? "definition is not available in source LTO inputs"
                                     : "definition is not available in this translation unit";
    }

    if (body->ast_func->jump_label_count) {
        return "function contains goto or labels";
    }

    if (callee->recursive || callee->state != 2) {
        return "recursive expansion";
    }

    if (symbol->old_style || body->is_variadic || body->uses_varargs ||
        call->u.call.args.count != (unsigned)symbol->param_count) {
        return "variadic or unknown argument list";
    }

    if (body->is_interrupt || caller->body->is_interrupt) {
        return "interrupt boundary";
    }

    if (!strcmp(symbol->name, "main")) {
        return "main is not an inline candidate";
    }

    if (callee->has_switch) {
        return "switch bodies are not supported for substitution";
    }

    if (callee->cost > 2048) {
        return "hard expansion budget";
    }

    return NULL;
}

static void plan_body(const InlineUnit *unit, InlineBody *caller)
{
    const Parser *p = unit->parser;
    IrFunc *body = caller->body;
    int allow_termination = !p->no_inline && !p->no_body_optimizations && !p->no_strength_reduction;

    if (!body || caller->state) {
        return;
    }

    caller->state = 1;

    for (unsigned i = 0; i < body->block_count; ++i) {
        IrBlock *block = body->blocks[i];

        for (IrInst *inst = block->first; inst; inst = inst->next) {
            InlineBody *callee = inline_target(unit, inst);
            Expr *site;
            int expand_termination;

            if (!callee) {
                continue;
            }

            plan_body(unit, callee);
            site = inst->u.call.source_call;
            if (!site || !block->reachable) {
                continue;
            }

            if (!site->inline_in_zir && inst->u.call.callee->always_inline) {
                const char *problem = forced_inline_problem(unit, caller, inst, callee);

                if (problem) {
                    report_forced_failure(unit, site, problem);
                    continue;
                }

                site->inline_in_zir = INLINE_ZIR_FORCED;
                site->inline_weight = (uint16_t)callee->cost;
                ++callee->body->symbol->inline_instances;
            }

            if (!callee->body) {
                continue;
            }

            expand_termination = allow_termination && callee->termination_wrapper &&
                                 !callee->body->symbol->noinline && !callee->body->is_interrupt &&
                                 !body->is_interrupt && !caller->has_asm && !inst->u.call.args.count;

            if (!site->inline_in_zir &&
                (expand_termination || ordinary_inline(unit, caller, block, inst, callee))) {
                site->inline_in_zir = INLINE_ZIR_AUTOMATIC;
                site->inline_weight = (uint16_t)callee->cost;
                ++callee->body->symbol->inline_instances;
            }

            if (site->inline_in_zir && callee->state == 2) {
                caller->growth += site->inline_weight + callee->growth;
                if (caller->depth <= callee->depth) {
                    caller->depth = callee->depth + 1;
                }
            }
        }
    }

    caller->state = 2;
}

typedef struct {
    unsigned remaining;
    unsigned frame;
    Expr *last_optional;
    Symbol *optional_target;
    Expr *overflow;
    const char *problem;
} InlineBudget;

static int fit_expansions(const InlineUnit *unit, const IrFunc *body, unsigned depth,
                          InlineBudget *budget)
{
    for (unsigned i = 0; i < body->block_count; ++i) {
        for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
            InlineBody *callee = inline_target(unit, inst);
            Expr *site = callee && callee->body ? inst->u.call.source_call : NULL;

            if (!site || !site->inline_in_zir) {
                continue;
            }

            if (site->inline_in_zir == INLINE_ZIR_AUTOMATIC) {
                budget->last_optional = site;
                budget->optional_target = callee->body->symbol;
            }

            int charge = depth || site->inline_in_zir == INLINE_ZIR_FORCED;

            budget->frame += callee->frame;
            if (depth >= INLINE_MAX_DEPTH) {
                budget->problem = "inline depth limit";
            } else if (charge && site->inline_weight > budget->remaining) {
                budget->problem = "hard expansion budget";
            } else if (budget->frame + 64 > 764 &&
                       (budget->last_optional || site->inline_in_zir == INLINE_ZIR_FORCED)) {
                budget->problem = "symbol/frame budget";
            }

            if (budget->problem) {
                budget->overflow = site;
                return 0;
            }

            if (charge) {
                budget->remaining -= site->inline_weight;
            }

            if (!fit_expansions(unit, callee->body, depth + 1, budget)) {
                return 0;
            }
        }
    }

    return 1;
}

static void trim_automatic_expansions(const InlineUnit *unit)
{
    for (const Function *f = unit->parser->functions; f; f = f->next) {
        const InlineBody *caller = inline_symbol(unit, f->symbol);

        if (!caller->body) {
            continue;
        }

        // A forced expansion may also pull in calls that were optional in its own body
        for (;;) {
            InlineBudget budget = { .remaining = INLINE_MAX_GROWTH, .frame = caller->frame };

            if (fit_expansions(unit, caller->body, 0, &budget)) {
                break;
            }

            if (!budget.last_optional) {
                if (budget.overflow->inline_in_zir == INLINE_ZIR_FORCED) {
                    report_forced_failure(unit, budget.overflow, budget.problem);
                }

                break;
            }

            budget.last_optional->inline_in_zir = 0;
            budget.last_optional->inline_weight = 0;
            --budget.optional_target->inline_instances;
        }
    }
}

static void keep_out_of_line_bodies(const InlineUnit *unit)
{
    Parser *p = unit->parser;
    int changed;

    for (unsigned i = 0; i < p->symbol_count; ++i) {
        for (const Relocation *r = p->symbols[i].relocations; r; r = r->next) {
            if (r->symbol) {
                inline_symbol(unit, r->symbol)->live |= INLINE_REFERENCE;
            }
        }
    }

    for (Function *f = p->functions; f; f = f->next) {
        const Symbol *s = f->symbol;

        if ((!s->internal && (!s->inline_hint || s->inline_external)) || s->interrupt ||
            (s->internal && (s->address_taken ||
                             (!s->inline_instances && !s->inline_hint && !s->always_inline)))) {
            inline_symbol(unit, s)->live |= INLINE_REFERENCE;
        }
    }

    do {
        changed = 0;

        for (Function *f = p->functions; f; f = f->next) {
            InlineBody *caller = inline_symbol(unit, f->symbol);
            const IrFunc *body = caller->body;

            if (!body || !caller->live) {
                continue;
            }

            for (unsigned i = 0; i < body->block_count; ++i) {
                for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
                    InlineBody *callee = inline_target(unit, inst);
                    unsigned kind = INLINE_REFERENCE;

                    if (callee && inst->u.call.source_call && inst->u.call.source_call->inline_in_zir) {
                        kind = INLINE_EXPANSION;
                    } else if (inst->op == IR_SYM_ADDR && inst->u.sym.sym && inst->u.sym.sym->function) {
                        callee = inline_symbol(unit, inst->u.sym.sym);
                    }

                    if (callee && !(callee->live & kind)) {
                        callee->live |= (uint8_t)kind;
                        changed = 1;
                    }
                }
            }
        }
    } while (changed);

    for (Function *f = p->functions; f; f = f->next) {
        Symbol *s = f->symbol;

        s->inline_omit = s->internal && !s->address_taken &&
                         (s->inline_instances || s->inline_hint || s->always_inline) &&
                         !(inline_symbol(unit, s)->live & INLINE_REFERENCE);
    }
}

static void select_inline_calls(const InlineUnit *unit)
{
    Parser *p = unit->parser;
    unsigned n = p->function_count;
    uint8_t *reach = calloc(n, n);

    if (!reach) {
        fputs("zicc: out of memory planning ZIR inlining\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (Function *f = p->functions; f; f = f->next) {
        InlineBody *caller = inline_symbol(unit, f->symbol);
        const IrFunc *body = caller->body;

        if (!body) {
            continue;
        }

        measure_body(caller);

        for (unsigned i = 0; i < body->block_count; ++i) {
            for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
                InlineBody *callee = inline_target(unit, inst);

                if (callee && callee->body) {
                    ++callee->calls;
                    reach[(f->id - 1) * n + callee->body->func_id - 1] = 1;
                }
            }
        }
    }

    for (unsigned k = 0; k < n; ++k) {
        for (unsigned i = 0; i < n; ++i) {
            if (reach[i * n + k]) {
                for (unsigned j = 0; j < n; ++j) {
                    reach[i * n + j] |= reach[k * n + j];
                }
            }
        }
    }

    for (Function *f = p->functions; f; f = f->next) {
        unsigned i = f->id - 1;

        inline_symbol(unit, f->symbol)->recursive = reach[i * n + i];
    }

    for (Function *f = p->functions; f; f = f->next) {
        plan_body(unit, inline_symbol(unit, f->symbol));
    }

    trim_automatic_expansions(unit);
    free(reach);
}

static int prepare_automatic_callers(const InlineUnit *unit, int (*prepare)(Function *))
{
    Parser *p = unit->parser;
    int found = 0;

    for (Function *f = p->functions; f; f = f->next) {
        InlineBody *caller = inline_symbol(unit, f->symbol);
        const IrFunc *body = caller->body;

        if (!body) {
            continue;
        }

        for (unsigned i = 0; i < body->block_count && !caller->prepared; ++i) {
            for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
                if (inst->op == IR_CALL && inst->u.call.source_call &&
                    inst->u.call.source_call->inline_in_zir == INLINE_ZIR_AUTOMATIC) {
                    caller->prepared = 1;
                    found = 1;
                    break;
                }
            }
        }
    }

    if (!found) {
        return 0;
    }

    // Replan both kinds of call after structured preparation changes the source nodes
    for (Function *f = p->functions; f; f = f->next) {
        InlineBody *caller = inline_symbol(unit, f->symbol);
        IrFunc *body = caller->body;

        if (!body) {
            continue;
        }

        for (unsigned i = 0; i < body->block_count; ++i) {
            for (const IrInst *inst = body->blocks[i]->first; inst; inst = inst->next) {
                InlineBody *callee = inline_target(unit, inst);
                Expr *site = callee ? inst->u.call.source_call : NULL;

                if (site && (site->inline_in_zir == INLINE_ZIR_AUTOMATIC ||
                             site->inline_in_zir == INLINE_ZIR_FORCED)) {
                    site->inline_in_zir = 0;
                    site->inline_weight = 0;
                    --callee->body->symbol->inline_instances;
                }
            }
        }

        *caller = (InlineBody){ .body = body, .prepared = caller->prepared };
    }

    for (Function *f = p->functions; f; f = f->next) {
        InlineBody *caller = inline_symbol(unit, f->symbol);

        if (caller->prepared && prepare(f)) {
            ir_func_destroy(caller->body);
            caller->body = ir_preview_function(p, f);
        }
    }

    return 1;
}

void ir_prepare_inlining(Parser *p, int (*prepare)(Function *),
                         void (*diagnose)(Location, const char *, ...))
{
    InlineUnit unit = { .parser = p, .diagnose = diagnose };

    if (!p->function_count) {
        return;
    }

    unit.body_count = p->symbol_count;
    unit.bodies = calloc(unit.body_count + 1, sizeof *unit.bodies);
    if (!unit.bodies) {
        fputs("zicc: out of memory planning ZIR inlining\n", stderr);
        exit(EXIT_FAILURE);
    }

    for (Function *f = p->functions; f; f = f->next) {
        inline_symbol(&unit, f->symbol)->body = ir_preview_function(p, f);
    }

    select_inline_calls(&unit);
    if (!p->no_inline && !p->no_body_optimizations && prepare_automatic_callers(&unit, prepare)) {
        select_inline_calls(&unit);
    }

    keep_out_of_line_bodies(&unit);

    for (unsigned i = 0; i < unit.body_count; ++i) {
        if (unit.bodies[i].body) {
            ir_func_destroy(unit.bodies[i].body);
        }
    }

    free(unit.bodies);
}
