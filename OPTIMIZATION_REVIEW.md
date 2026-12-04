# Optimization commit review and repairs

Reviewed on 4 December 2026.

Commit: `42e1ebce2d959a0abea85f195a05fab446a1171b`, **Add loop unswitching, jump tables, shift ladders, and ROM loop indexing**.

Comparison baseline: its parent, `9eeecfec037c10f0b21a0f6c77fccd85a33f1f09`.

Five actionable issues were confirmed against this commit: four correctness or compiler-crash bugs and one performance regression. The four P1 issues and the shift-selection regression are now repaired in the working tree.

This document records the review findings and suggested remedies against the reviewed commit. The remedies are now implemented in the working tree, with regression and performance evidence in [optimization-review repair verification](docs/technical/optimization-review-evidence/README.md). Source line numbers below refer to the reviewed commit.

## Findings at a glance

| Priority | Finding | Observed result | Suggested action |
| --- | --- | --- | --- |
| P1 | Read-only-data growth frees live jump-table storage | Compiler process crashes | Remove the unrelated free and add a regression covering both table kinds in one function |
| P1 | Signed switch constants are compared without sign extension | Generated function returns 67 instead of 34 | Compare constants using the selector width and signedness |
| P1 | Unswitch cloning and arm remapping omit call operands | IR dominance verification fails | Copy and remap all call value fields |
| P1 | Unswitch escape analysis omits call operands outside the loop | IR dominance verification fails | Include call operands in the escape check |
| P2 | Shift ladders override a cheaper two-value specialization | Timed calls take about 40 to 49 percent longer | Prefer the cheaper specialization or use a proportional cost check |

P1 means a correctness or crash issue that should be fixed promptly. P2 means a performance regression in a valid workload.

## Live jump tables are freed during read only data growth

**Location:** [src/ir/mir_core.c](src/ir/mir_core.c), line 1074, in `mir_func_add_rodata()`.

The function grows `mf->rodata_tables`, but also calls `free(mf->jump_tables)`. Those arrays have separate ownership. The jump-table pointer, count, and capacity remain populated after this free, so later compiler passes can read freed storage. Function destruction can free it again.

A dense five-case switch followed by a small constant-base shift lookup reliably crashes the compiler. The previous commit compiles the same source successfully. The important shape is:

```c
unsigned f(unsigned key, unsigned n)
{
    unsigned r;

    switch (key) {
    case 0: r = 11; break;
    case 1: r = 22; break;
    case 2: r = 33; break;
    case 3: r = 44; break;
    case 4: r = 55; break;
    default: r = 66; break;
    }

    return r + (1u << (n & 7u));
}
```

**Suggested action:** Remove the jump-table free from the read-only-data growth path. Keep the existing free in function destruction. Add a focused regression that creates a jump table before adding read-only data, checks that the jump-table entries survive, and destroys the function normally. Keep an end-to-end case combining the dense switch and shift lookup to exercise their interaction.

**Acceptance:** The repro compiles with IR verification enabled, and its generated ROM returns the expected values for case and default inputs.

Saved evidence: [mixed_tables.c](logs/review-latest/mixed_tables.c), [compiler dump](logs/review-latest/mixed_tables.dump), and [previous-commit assembly](logs/review-latest/mixed_tables_parent.s).

## Signed constant switches can fold to the wrong result

**Location:** [src/ir/ir_known.c](src/ir/ir_known.c), line 3420, in the new `IR_SWITCH` handling.

The constant lattice stores a signed 16-bit `-1` as the width-masked bit pattern `65535`. Casting that value directly to `int64_t` leaves it positive. Both branches of the new signed/unsigned conditional effectively perform the same conversion, so the signed case does not restore the sign.

The switch analysis therefore treats the default edge as executable for a negative constant selector. A later merge can fold using the default result even though the matching negative case should have been selected.

The repro computes `key = (x & 0) - 1` and switches over cases `-3`, `-2`, `-1`, `0`, and `1`. The `-1` case assigns 33, the default assigns 66, and the function returns the selected value plus one. The reviewed commit emits `lda #$0043`, returning **67**. The previous commit emits `lda #$0022`, returning the correct **34**. This wrong result is visible in generated assembly even with IR verification enabled.

**Suggested action:** Use the existing `sign_extend_n()` helper with the selector's bit width, or match the width-masked comparison already used by `fold_constant_switch()`. Keep switch edge selection consistent between these paths.

**Acceptance:** A regression checks the selected edge and merged result for a negative constant selector in a switch retained for jump-table lowering. The repro must return 34. Include signed boundary and unsigned high-bit values in the focused constant-switch checks.

Saved evidence: [signed_constant.c](logs/review-latest/signed_constant.c), [current assembly](logs/review-latest/signed_constant.s), and [previous-commit assembly](logs/review-latest/signed_constant_parent.s).

## Unswitch cloning does not remap function call values

**Locations:** [src/ir/ir_loops.c](src/ir/ir_loops.c), line 15226 in `clone_block_insts_unswitch()`, and the operand-remapping loop starting at line 15303 in `remap_block_vals_and_latch()`.

Calls keep their arguments in `u.call.args`, separate from the ordinary instruction operand array. The cloning helper handles branches and switches explicitly, then shallow-copies the union for other instructions. It does not copy and remap call arguments. The subsequent remapping of moved arm blocks also omits those fields.

For this loop shape, the cloned header retains a call using the original loop's counter:

```c
extern void use(unsigned x);

void f(unsigned mode, unsigned n)
{
    unsigned i = 0;

    do {
        use(i);

        if (mode == 1u) {
            use(i + 1);
        } else {
            use(i + 2);
        }
    } while (++i < n);
}
```

`--ir-verify` rejects the result after loop optimization because the original counter does not dominate its use in the cloned header. The previous commit compiles the same source successfully. A runtime miscompile was not separately measured for this case; the confirmed failure is invalid IR and rejection with verification enabled.

**Suggested action:** Copy call argument lists into independent storage and remap their values. Cover the other value-bearing call fields, including indirect callee values and aggregate-return storage pointers. Apply the same value traversal to moved arm blocks. Reuse existing traversal and remapping helpers where they fit, so calls do not require another incomplete list of special cases.

**Acceptance:** The repro passes IR verification. A runtime regression checks both dispatch outcomes and the arguments observed by the callees. A focused cloning check should confirm that remapping a copied call does not alter the original call's argument list.

Saved evidence: [unswitch_calls.c](logs/review-latest/unswitch_calls.c), [verification diagnostic and IR](logs/review-latest/unswitch_calls.dump), and [previous-commit assembly](logs/review-latest/unswitch_calls_parent.s).

## Unswitch escape analysis misses calls after the loop

**Location:** [src/ir/ir_loops.c](src/ir/ir_loops.c), line 15241, in `loop_values_escape()`.

The escape check examines ordinary instruction operands and branch arguments outside the loop. It does not examine values passed through `u.call.args`.

A loop followed by `use(i)` can therefore pass the check even though its final counter is used outside the loop. Unswitching creates two loop versions that reach a shared exit, but the exit call still refers only to the original loop's final counter. That value is unavailable on the cloned loop's exit path.

The repro uses an invariant `mode == 1u` branch to choose between two array stores, increments `i` until the loop exits, then calls `use(i)`. IR verification fails at the exit call because the original loop value does not dominate the use. The previous commit compiles it successfully.

**Suggested action:** Include every value-bearing call field in the escape check. Preserve the current conservative policy of skipping unswitching when values escape, unless exit values are explicitly merged. Fix this check separately from cloning: remapping calls inside a cloned loop does not repair a call at a shared exit.

**Acceptance:** The repro either remains unswitched or receives correct exit-value merging. It must pass IR verification, and a runtime check must observe the correct final counter for both dispatch outcomes.

Saved evidence: [unswitch_escape_call.c](logs/review-latest/unswitch_escape_call.c), [verification diagnostic and IR](logs/review-latest/unswitch_escape_call.dump), and [previous-commit assembly](logs/review-latest/unswitch_escape_call_parent.s).

## Shift ladders can displace cheaper existing code

**Location:** [src/ir/mir_isel.c](src/ir/mir_isel.c), line 2993, before the existing specialization for shifts with two possible counts.

The new ladder is selected for bounded shifts inside loops before the two-value specialization is considered. For `c = (c & 1u) | 6u`, only counts 6 and 7 are possible. The previous compiler keeps the count in X and branches between fixed shift sequences. The new code instead saves the value, reloads and adjusts the count, forms a jump-table index, restores the value, and jumps on every iteration.

The comment describing two cycles per bit captures the shifts themselves, but the complete operation also pays dispatch and register-handling costs.

### Measured performance

The comparison uses identical kernel source and an identical driver compiled as separate translation units without LTO. Both kernels use `-O3 --no-inline`. The shared driver is compiled with the current compiler. The ROMs use the same FastROM layout, the `near7e-far24pad32` ABI, 16-bit near pointers, and the same linked runtime. Each timed call processes 128 words.

| Measurement | Previous commit | Reviewed commit | Increase |
| --- | ---: | ---: | ---: |
| Timed call with shift count 6 | 37,510 to 37,550 master clocks | 55,710 to 55,750 master clocks | About 48.5 percent |
| Timed call with shift count 7 | 40,702 master clocks | 57,326 master clocks | 40.8 percent |
| Whole test program | 523,720 master clocks | 628,232 master clocks | 20.0 percent |
| Kernel code size | 61 bytes | 68 bytes | 7 bytes |

The timed-call region runs from entry to the start marker through entry to the end marker. It includes the same marker and caller overhead on both sides. Whole-program timing runs from `main` entry to the normal exit checkpoint, excluding startup. The absolute increase for the whole test is 104,512 master clocks.

Each emulator run executes six calls, alternating counts 6 and 7. Hooks verify the pointer, length, shift count, call count, all 128 stores per call, store addresses, and shifted results. The driver also checks every output word. Two separate emulator runs per variant produced the same timing sequences. The small 40-clock variation between some calls is retained in the ranges above.

**Suggested action:** Consider the existing two-value specialization before the general ladder. If a cost check is added, include setup, spills, and loss of an invariant register value. Keep it simple and use the existing specialization where it already produces cheaper code.

**Acceptance:** The two-value repro retains its efficient selection or demonstrates comparable measured cost. Repeat the same matched workload and retain successful input, iteration, and result assertions. Also keep a broader count-range case to verify that the ladder remains available where it helps.

Saved evidence: [kernel source](logs/review-latest/shift_two_values.c), [current assembly](logs/review-latest/shift_two_values.s), [previous-commit assembly](logs/review-latest/shift_two_values_parent.s), [timing runner](logs/review-latest/runtime.py), and [timing logs and hashes](logs/review-latest/timing_manifest.json).

## Verification completed

| Check | Result |
| --- | --- |
| `make build/zicc.exe` | Compiler was up to date |
| `python tools/run-checks.py --suite ir` | Passed all 32 IR unit tests |
| `python tools/run-checks.py --part switch` | Passed, including three cached emulator runs |
| Focused repro compilation at the reviewed commit | Confirmed the compiler crash, wrong constant result, and both dominance failures |
| Same repro sources compiled with the previous commit | All compiled successfully; the signed-switch case emitted the correct return value |
| Matched shift comparison in Mesen | Two runs per variant passed all workload and result assertions and confirmed the slowdown |

The full `make check` was not run. Passing the existing focused suites does not cover the failures above. The report makes no claim that these five findings exhaust every possible issue in the commit.

## Suggested repair sequence

1. Remove the unrelated jump-table free and fix signed switch constant matching. Add focused regressions for both failures.
2. Repair call-value cloning and remapping, then repair the separate escape check. Add checks for calls inside cloned loops and calls consuming final values after the loop.
3. Restore the cheaper two-value shift selection and repeat the matched performance comparison.
4. Register the regressions with the existing IR unit tests or compiler verification parts so they run with the normal checks.
5. Run the affected checks after each fix. Before committing compiler changes, run `make check` as required by the repository guidelines.

## Evidence and reproduction

The review's machine-readable findings are in [review-results.json](logs/review-latest/review-results.json). Supporting source, assembly, diagnostics, compiler binaries, comparison hashes, and timing logs are under [logs/review-latest](logs/review-latest/).

Focused compiler repros use this command shape from the repository root:

```powershell
build/zicc.exe logs/review-latest/signed_constant.c -o logs/review-latest/signed_constant.s -O3 --no-inline --ir-verify --ir-dump=all
```

Substitute `mixed_tables.c`, `unswitch_calls.c`, or `unswitch_escape_call.c` for the other correctness repros. The [review runner](logs/review-latest/review.py) regenerates the sources and compiler dumps. The [comparison runner](logs/review-latest/compare.py) uses the saved previous-commit compiler, and the [runtime runner](logs/review-latest/runtime.py) reproduces the matched shift measurement.

The original review outputs in `logs/review-latest` remain local ignored artifacts. The committed shift comparison evidence is under [docs/technical/optimization-review-evidence](docs/technical/optimization-review-evidence/README.md). Correctness repros now have registered coverage in [tests/check-optimization-review.py](tests/check-optimization-review.py), [tests/ir/test_unswitch_calls.c](tests/ir/test_unswitch_calls.c), and the existing known-value and MIR core checks.
