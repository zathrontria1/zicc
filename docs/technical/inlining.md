# Same-translation-unit inlining

Inlining replaces a function call with the body of the function. zicc can then
optimize that body in the context of its caller. ZIR handles ordinary and forced
calls and evaluates calls with constant inputs. A definition can appear
anywhere in the same C file, even below the call. Enable
[source LTO](source-lto.md) to include definitions from other C files. Indirect
calls and definitions in separately compiled files stay ordinary calls.

## Policies and linkage

| Declaration | Selection policy |
| --- | --- |
| Ordinary function | Automatically inline profitable eligible calls |
| `inline`, `__inline`, `__inline__` | Hint: increase the profitability/growth allowance |
| `__attribute__((always_inline))`, `__forceinline` | Force eligible calls; diagnose failures |
| `__attribute__((noinline))`, `__noinline` | Never substitute this function |

The GCC double-underscore attribute names `__always_inline__` and
`__noinline__` are also accepted. Attributes can precede the declaration or
follow its parameter list, and merge across declarations. Forced and prohibited
policies conflict and produce an error. `inline` plus `noinline` retains the
inline linkage rules but prohibits substitution.

`--no-inline` disables automatic and hinted selection. Explicit forced calls
still expand or produce a diagnostic. It is useful when a test or profiler
requires actual ABI call boundaries.

Plain `inline` is not forced. An external inline definition whose file-scope
declarations are all inline without extern supplies an inline body but no
external definition. A call left out of line imports the external symbol.
`extern inline`, or a non-inline file-scope declaration of the same function,
provides the external definition. `static inline` has internal linkage. An
internal body made unreachable by substitution can be omitted; externally
visible ordinary definitions remain available to other translation units.

## Selection and limits

Selection is per call site. The initial target model estimates call/setup/frame
savings, extra private word homes and code expansion. Arguments known at the
site earn a simplification allowance. Estimated pressure above fourteen private
words incurs a spill penalty. This is a conservative heuristic, not a proof
that final allocation is spill-free or a trial compilation of both alternatives.

Ordinary calls have a 32-point body limit and a 128-point caller growth budget.
Hints raise these to 96 and 384. In suitable cases, literal arguments or a call
inside a loop raise the body limit to 96 and the caller budget to 192. ZIR
charges for instructions, with extra weight for calls, multiplication, division,
volatile memory accesses, and loop bodies. The same helper can therefore expand
in a small caller and remain a call in a crowded caller.

A private helper reached by one terminal call can expand with a higher budget
because the separate helper body can disappear. Small wrappers around other
calls can expand inside loops to avoid their own call overhead. When arguments
are addresses of local scalars, ZIR checks if the helper uses them only for
direct reads and writes. Those accesses can then use the caller's scalar values.
The same check follows fixed offsets into small local byte arrays. For field
accesses, the planner checks the backing object and offset after substituting the
call's pointer arguments. A small bit-field helper can expand when all of its
bit-field accesses have fixed addresses.

ZIR also selects small calls when fixed arguments expose direct operands. A
small private leaf reached by a single call can expand around a fixed address.
A short loop with fixed inputs can expand when the planner verifies that its
loop can be removed.

Forced selection bypasses profitability limits. It retains an eight-level
expansion limit, a 2,048-point per-body and 4,096-point caller hard limit, and
the frame limit. ZIR diagnoses forced expansions that would cross an interrupt
boundary, enter a recursive call group, or require an unavailable definition.
It also diagnoses variadic or unknown argument lists and callees with unresolved
goto labels or switch bodies.

## Semantics and optimization

Arguments are evaluated once in the existing right-to-left call order. ZIR
binds the evaluated arguments to fresh values and clones the callee's blocks
and local slots. Each return branches to the caller's continuation and passes
its value there. Normal ZIR passes simplify the result before instruction
selection.

Typed conversions, volatile qualification, near and far pointer widths, and
aggregate alignment are retained. A by-value aggregate gets its own copy before
the expanded body runs. Aggregate returns write through the caller's result
address. A constant stored immediately before a call can replace matching loads
in the expanded body when its writes cannot change those bytes. When a wrapper
only forwards each argument once to another call, ZIR reuses the evaluated
arguments and their order of evaluation, and the receiving function still owns
its by-value copies. ZIR can also select a call when literal arguments make a
switch or entry branch inexpensive, or make a short loop small enough to unroll.
A fixed mask can make a loop cheap enough to inline by removing branches.
The planner compares the simplified loop with and without the literal inputs.
Any observable work on the paths taken still runs.

A private helper with one counted loop can expand when its loop can share a
traversal with the caller's next loop. The planner tries the normal fusion pass
on a temporary expansion of that call and checks the cloned loop. The loops must
have the same bounds, and their memory accesses must allow interleaving.

For a small copy between fixed objects, ZIR checks the source and destination
byte ranges before removing the temporary. Partial overlaps keep their own copy
of the argument. When a callee only reads selected fields, ZIR can capture those
fields at the snapshot and discard the rest of the copy. This also works when
the callee reads a field after doing other work. For a larger guarded call, the
planner uses a temporary expansion to see whether the caller's writes prove that
all guarded actions are unreachable.

ZIR can select a call with a small aggregate result when its literal arguments
reduce the callee to one constant store that initializes the entire result. The
usual copy and value passes can then write the scalar directly into the caller's
destination. Separately compiled callers retain the aggregate return ABI.

Small wide scalar helpers can also expand in ZIR. This covers comparisons
between two wide arguments and simple arithmetic or conversions that use one
argument. Evaluation of every actual argument still runs. Exact conversions
between binary32 and a 64-bit integer can fold to constants. Inexact conversions
retain their runtime rounding and floating-point exception behavior.

ZIR can remove a call to a straight-line private helper when its result is
unused and the helper has no observable effects. The caller still evaluates
the arguments in the usual order.

## Execution evidence and tests

Generated assembly identifies substitutions with `; inlined call: caller callee`
and exported zero-byte `__inlined_*` entry labels. ZIR introduces the markers
when it expands a body, and the emitter retains them through MIR selection.
Markers add no machine instructions.

The Dhrystone verifier counts actual ABI entries and substituted entry markers.
ABI input assertions remain attached to real calls; the same per-iteration
array, string, record, result, stack, interrupt and screen checks remain active.
Markers describe execution of substituted source regions, not a guarantee that
every original operation survived legitimate constant folding. Generated
assembly and opaque runtime workloads remain necessary for throughput claims.

`python tests/check-compiler.py --part inlining` runs automatic, hinted, forced,
prohibited, pressure, forward-definition, recursive fallback, sequencing,
aliasing, local-array/struct, aggregate-value, byte/word/wide/far, early-return,
loop/continue/break, external-inline linkage and stage-4 JSL/RTL tests. Forced
failures have explicit diagnostic checks. Opaque drivers are separate C units,
and semantic results also have an MSVC reference.

Older tests whose purpose is an ABI boundary now explicitly prohibit inlining:
console/checkpoint hooks, assembly-reference case hooks, the divmod opacity
helper, the banked sum-call probe and the widened-product call barrier. Frame
instruction-shape checks use `--no-inline`; normal inlining remains enabled in
semantic, arithmetic and sample comparisons.

The 3,000-iteration Dhrystone interval drops from 62,747,618 to 61,042,722
FastROM master clocks (2.72%) and from 73,013,668 to 71,227,870 SlowROM clocks
(2.45%). Application code grows 92 bytes, from 2,686 to 2,778. Public out-of-line
definitions remain available; the ROM container stays 64 KiB. Matched runtime
sample rows are unchanged, as their driver/kernel calls cross C files.

The required full check used the default twenty hardware workers, retaining all
200,873 arithmetic cases. Initial failures exposed destination/old-value
sequencing and aggregate-address issues, now covered by explicit regressions.
The nine affected suites were rerun; the remaining scalar/DP shape and
checkpoint checks then passed their focused parts. Final forced/forward-void
and conservative early-return-cost fixes passed the complete inlining part.
The original full and recovery summaries are retained separately; combined
evidence does not replace the original failed full-command exit status.

Each compiler matrix has 51 builds and 102 completed repeated measurements.
The void-step fix rebuilt all 34 zicc ROM variants byte-identically, allowing
successful measurements to remain valid. The final cost correction changed
only the two original structures ROM variants; all four of their measurements
were rerun. Directory/READY failures were resumed individually. Fresh final
Dhrystone NTSC/PAL runs additionally check state, ABI and screen pixels.
Raw source/compiler/runtime/ROM hashes, previous variants and replay logs are
retained under `build/inlining/`, including `rebuild-proof.json`,
`cost-rebuild-proof.json` and `verification.json`.
