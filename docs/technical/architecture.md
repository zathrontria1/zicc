# Compiler architecture and pass pipeline

Zicc compiles C into ca65 assembly for the 65816. It lowers ordinary function
bodies to ZIR, selects 65816 instructions into MIR, and emits assembly from MIR.

For examples, see the [optimization guide](../optimizations.md). For the target
ABI and memory model, see [operations](../operations.md).

## Translation-unit pipeline

```mermaid
flowchart TD
    A["Preprocess and parse each C file"] --> B["Merge typed ASTs when source LTO is enabled"]
    B --> C["Prepare the translation unit and emit data"]
    C --> D["Lower function ASTs to ZIR"]
    D --> E["Optimize ZIR"]
    E --> F["Select 65816 instructions into MIR"]
    F --> G["Allocate registers and lower frames"]
    G --> H["Emit ca65 assembly"]
    H --> I["Finalize assembly and relax branches"]
```

| Stage | Implementation | Result |
| --- | --- | --- |
| Preprocessing | [preprocess.c](../../src/preprocess.c) | Expanded source, including file dependencies |
| Parsing and type checking | [parser.inc](../../src/parser.inc), [initializer.inc](../../src/initializer.inc) | Typed AST, symbols, object layouts, and static initializer data |
| Source LTO | [source_lto.inc](../../src/source_lto.inc) | A single set of symbols and functions from the supplied translation units |
| Translation-unit preparation and emission | [program_emit.inc](../../src/codegen/program_emit.inc) | Storage segments, linkage, and the functions to emit |
| Function compilation | [ir_driver.c](../../src/ir/ir_driver.c) | Function assembly and runtime helper references |
| Finalization | [program_emit.inc](../../src/codegen/program_emit.inc), [relax.c](../../src/relax.c) | Near-address relocations, imports, string data, and branches that fit their encodings |

The driver in [main.c](../../src/main.c) owns command-line parsing,
optimization preset/override selection (`-O0`..`-O4`, `--loop-unroll`,
`--lut-synthesis`, and discrete `--no-*` toggles; see
[optimization selection](optimization-selection.md)), and source loading.
[ast.h](../../src/headers/ast.h) defines the AST and symbol types
shared by the frontend and lowering. The compiler builds the IR passes under
[src/ir](../../src/ir) as separate C translation units.

## ZIR

ZIR stores typed SSA values, basic blocks with parameters, and stack slots
for C objects that still need an address. Address-space and access-width
information survives lowering so the optimizer can distinguish near RAM,
far addresses, ROM and volatile accesses. [ir.h](../../src/ir/ir.h) defines the
representation.

| Pass | Implementation | Work |
| --- | --- | --- |
| Lowering and legalization | [ir_lower.c](../../src/ir/ir_lower.c), [ir_legalize.c](../../src/ir/ir_legalize.c) | Build control flow and typed operations, and express operations the target needs as legal ZIR |
| Inlining | [ir_inline_plan.c](../../src/ir/ir_inline_plan.c), [ir_inline.c](../../src/ir/ir_inline.c) | Select ordinary calls, track which functions still need a separate body, and expand selected calls |
| Memory promotion | [ir_mem2reg.c](../../src/ir/ir_mem2reg.c) | Replace eligible slot loads and stores with SSA values and block parameters |
| Known values and CFG simplification | [ir_known.c](../../src/ir/ir_known.c), [ir_core.c](../../src/ir/ir_core.c) | Prove constants, ranges, and known bits, fold branches, and remove unreachable paths |
| Value numbering | [ir_gvn.c](../../src/ir/ir_gvn.c) | Fold expressions, reuse values and loads, and simplify address computations |
| Loop optimization | [ir_loops.c](../../src/ir/ir_loops.c) | Simplify induction variables, hoist invariant operations, and specialize loops under proven bounds |
| Final cleanup and layout preparation | [ir_driver.c](../../src/ir/ir_driver.c) | Apply remaining target-aware ZIR transforms and prepare values for instruction selection |

A check or rewrite can expose new facts, so the driver revisits known values,
CFG simplification, value numbering and dead-code elimination at several points.

[Value placement](../../src/ir/ir_sink.c) moves eligible word shifts and expressions
made from free operands into the guarded blocks that use them, without moving an
outer computation into a repeating inner loop. This extension does not broaden
sinking for dependent arithmetic, avoiding the extra saves and reloads observed
when a computed bound was moved after the value being compared.
It can reload an updated word counter on a guarded path when every
path to that use leaves the counter's named object unchanged. This lets a hot
`--array[index] == 0` test use indexed `DEC` even when a later branch needs the
updated value. Unknown aliases, calls and volatile accesses keep the saved value.

High-byte equality tests cancel matching page-aligned word adjustments before
testing the differing high bits. This includes wrapping addition and subtraction;
ordered comparisons and adjustments that can carry out of the low byte keep
their original arithmetic. Near-index region and parallel-pointer loop versioning
also limit the copied body to 96 cost units, counting memory accesses twice and
other instructions once, with constants and symbol addresses free. Larger bodies
keep their existing pointer code instead of gaining a duplicate fallback loop.

## MIR

MIR describes 65816 instructions, operands, addressing modes, and register
effects. It also models accumulator and index widths, stack slots, labels and
branches. [mir.h](../../src/ir/mir.h) defines the representation.

1. [Instruction selection](../../src/ir/mir_isel.c) chooses instructions and
   addressing modes, and applies the call and return ABI.
2. [Register allocation](../../src/ir/mir_regalloc.c) assigns values to
   registers, direct-page scratch, and stack slots.
3. [MIR peepholes](../../src/ir/mir_peephole.c) use the recorded instruction
   effects to rewrite redundant or expensive sequences.
4. [Width placement](../../src/ir/mir_width.c) inserts accumulator-width
   transitions required by the selected instructions.
5. [Frame lowering](../../src/ir/mir_frame.c) resolves stack offsets and
   generates the prologue and epilogue. A final MIR peephole pass sees the
   concrete frame and register widths. MIR also folds near calls that go
   straight to a compatible return, preserving shared return targets.
6. [Assembly emission](../../src/ir/mir_emit.c) prints the instructions,
   labels and symbol operands for ca65.

Allocation weights repeated uses by loop depth and discounts blocks marked cold
by one loop level, so a versioned fallback competes less strongly for direct-page
scratch. Small-stride register preferences and retained offset cursors handle
steps through four bytes. When two non-overlapping word stores share a base and
index, MIR can place the store whose value is needed next last, keeping that value
in the accumulator for the next operation. Volatile and overlapping stores keep
their order.

[mir_core.c](../../src/ir/mir_core.c) describes instruction effects and the
direct-page words read and written by arithmetic helpers. The helper clobber
check compares the integer helper masks with the runtime assembly.

## Translation-unit optimization

[ir_private_arguments.c](../../src/ir/ir_private_arguments.c) reads direct calls
in ZIR to find private parameters with a uniform value or a provably near
pointer encoding. The IR driver also collects scalar argument ranges.
[ir_private_abi.c](../../src/ir/ir_private_abi.c) packs live private parameters
into the call ABI after argument expressions have been evaluated.

[ir_inline_plan.c](../../src/ir/ir_inline_plan.c) reviews direct calls in ZIR. It
uses instruction cost, frame space, loop nesting, and the call graph to decide
where to inline ordinary calls. It diagnoses invalid forced expansions and
follows calls and address references to decide which functions still need a
separate body. A private helper at the end of a straight-line caller can be
inlined more freely when it has one call site and its address is unused. Small
wrappers around one or two calls can also expand inside a caller's loop.
[ir_inline.c](../../src/ir/ir_inline.c) expands eligible automatic and
`always_inline` calls in ZIR. It binds evaluated operands to fresh callee
values and routes returns into a continuation in the caller. Nested forced calls
can expand too, and an inlined body can retain external or same-unit `noinline`
calls. Each inlined by-value aggregate parameter gets a separate local copy.
An inlined aggregate return writes through the result address provided by the
caller. When a read-only copy stays private, ZIR captures only the fields the
callee reads. ZIR also recognizes trivial termination wrappers, forwards an
entry store into a callee when the callee's writes are provably disjoint, and
eliminates redundant by-value copies in direct argument-forwarding wrappers.
For a small copy with fixed source and destination ranges, ZIR can avoid an
intermediate snapshot when those ranges are disjoint or identical. Partial
overlap keeps a separate snapshot. ZIR can select read-only field projections
after the call's argument expressions have been evaluated. Guard actions use
those captured values even when they modify the original object. For larger
guard helpers, the planner tries expansion in temporary caller ZIR and selects
the call when it can prove that none of the actions can run.
The planner can bind literal arguments in a temporary callee to see which
branch is taken, whether a short loop can be unrolled, or whether a fixed mask
removes branches from a loop. It also checks if a small aggregate return reduces
to a single constant store covering the result. ZIR expands the original body
with the caller's evaluated arguments and applies the normal optimization passes.
When every use of a pointer parameter reads or writes the scalar passed by the
caller, inlining can expose those accesses as ordinary uses of that local.
ZIR follows fixed pointer offsets for small local arrays and for accesses to
record fields, including bit-fields.
A fixed address can also justify expanding a small private leaf reached from one
site, and fixed inputs can justify expanding a loop that ZIR proves it can unroll.
A temporary expansion can also prove that a helper's counted loop can fuse with
the caller's next loop. The planner uses the same fusion rules as the loop pass.
The same ZIR inliner handles small wide comparisons and scalar conversion
helpers. ZIR folds exact binary32 and 64-bit integer conversions after binding
the arguments.
[inline.inc](../../src/codegen/inline.inc) normalizes source bodies before ZIR
plans calls. ZIR performs call expansion, literal-call folding, and removal of
proven effect-free calls whose results are unused.
[narrow_rodata.inc](../../src/codegen/narrow_rodata.inc) adjusts internal
read-only struct arrays before emitting their storage.

[bank_calls.inc](../../src/codegen/bank_calls.inc) detects known-bank calls and
emits linker assertions for object and bank placement. [mir_bank.c](../../src/ir/mir_bank.c)
selects the private entry bodies into MIR. The shared verifier and assembly
emitter handle those bodies.

## Inspection and verification

Use `--ir-dump=zir` or `--ir-dump=mir` to inspect the selected representation.
`--ir-stats` reports instruction counts, frame size and direct-page use.
`--ir-verify` checks invariants at several pipeline boundaries.

`make check` builds the fixtures and runs the full suite. For a targeted run,
use `python tools/run-checks.py --suite NAME` with the fixtures already built.
`make check CHECK_NO_CACHE=1` runs the emulators again even when their inputs match.
