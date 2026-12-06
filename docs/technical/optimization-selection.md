# Optimization selection and flags

This reference explains how zicc picks which optimizations to run, how `-O0`
through `-O4` work under the hood, and how to override individual passes from
the command line or through `tools/build-rom.py`.

For a quick high-level overview, see [Optimization levels](../../README.md#optimization-levels)
in the README or [Selecting optimizations](../optimizations.md#selecting-optimizations).

## How selection works

Option parsing in [main.c](../../src/main.c) uses a **preset + override** model:

1. Start with the chosen `-O` preset (default is `-O3` when no `-O` flag is given).
2. Track every discrete flag on the command line as a 3-state override
   (`default`, `off`, or `on`).
3. Apply the `-O` preset first, then apply every explicit override on top.

Because overrides are applied after the preset, argument order does not trip
you up: `-O3 --no-loop-unroll` and `--no-loop-unroll -O3` produce the exact
same settings. If you pass multiple `-O` flags, the last `-O` flag sets the
baseline preset.

## Preset matrix (`-O0` through `-O4`)

| Level | Goal | Loop unrolling | ROM LUT synthesis | Cross-file LTO |
| :--- | :--- | :--- | :--- | :--- |
| **`-O0`** | Fastest compile, easiest assembly to read and debug | `off` | `off` | off |
| **`-O1`** | Fast, compact code with no code-size blowup | `off` | `off` | off |
| **`-O2`** | Strong speed without large ROM tables or partial unrolls | `full` | `small` | off |
| **`-O3`** | Maximum single-file speed (**default**) | `all` | `all` | off |
| **`-O4`** | Whole-program speed (`-O3` + source LTO across C files) | `all` | `all` | on (multi-file) |

### What `-O0` keeps enabled

Even at `-O0`, zicc still runs the mandatory lowering passes required to emit
valid 65816 assembly:
- ZIR lowering, legalization (`ir_legalize`), memory-to-register promotion
  (`ir_mem2reg`), and dead-block CFG cleanup (`ir_cfg_simplify`).
- MIR instruction selection, register allocation, accumulator-width placement
  (`mir_width_place`), and frame lowering (`mir_frame_lower`).
- **Branch relaxation** (`relax.c`) stays on by default at `-O0` so `ca65` does
  not fail on out-of-range relative branches. Pass `--no-branch-relaxation` if
  you explicitly want to disable it.

All optional ZIR optimization passes (known-value propagation, GVN, loop
passes, constant-argument call folding, early-exit rewrites, single-use load
sinking, private ABI packing, and near tail-call folding) are skipped at `-O0`
unless you explicitly turn one back on with a positive override flag.

## Mode flags

### Loop unrolling (`--loop-unroll`)

Controls ZIR loop unrolling in [ir_loops.c](../../src/ir/ir_loops.c) and
[ir_driver.c](../../src/ir/ir_driver.c):

- `--loop-unroll=off` (alias: `--no-loop-unroll`): disables all loop unrolling.
- `--loop-unroll=full`: runs only small constant-trip full unrolling
  (`unroll_small_constant_loop`, `ir_unroll_short_loops`,
  `unroll_local_array_fill`). These remove the loop completely and often shrink
  code once constant folding runs.
- `--loop-unroll=all` (alias: `--loop-unroll`): also runs speed-oriented
  partial and pattern unrollers (`unroll_pointer_scan_loop` 2x or 4x,
  `unroll_pointer_reduction_loop` 2x or 4x,
  `unroll_strided_word_fill` 4x, `unroll_counted_update`,
  `unroll_small_indexed_scan`, `widen_constant_array_fill`).

### ROM lookup-table synthesis (`--lut-synthesis`)

Controls compiler-generated ROM tables (`add_rodata_table()` in
[mir_isel.c](../../src/ir/mir_isel.c)):

- `--lut-synthesis=off` (alias: `--no-lut-synthesis`): disables all synthesized
  ROM lookup tables.
- `--lut-synthesis=small`: allows only small ROM tables:
  - Constant-base variable shift tables (`shift`, up to 32 bytes)
  - Pre-inverted small `const` byte tables (`complement`, up to 32 bytes)
  - Periodic loop expression tables ([ir_periodic.c](../../src/ir/ir_periodic.c), up to 128 bytes)
  - Constant ROM-table select folding ([ir_rom_select.c](../../src/ir/ir_rom_select.c), up to 256 bytes)
- `--lut-synthesis=all` (alias: `--lut-synthesis`): also allows the larger
  256-entry tables:
  - Byte popcount table (`bit_count`, 257 bytes)
  - CRC-16 and CRC-32 feedback tables ([ir_crc.c](../../src/ir/ir_crc.c), 512 bytes for CRC-16 or 1,024 bytes for CRC-32)

#### Generalized CRC pattern matching

[ir_crc.c](../../src/ir/ir_crc.c) matches general 8-bit CRC chains for any
constant 16-bit or 32-bit polynomial (not hardcoded to a specific CRC standard):
- **MSB-first (left-shifting):** `(crc & MSB) ? ((crc << 1) ^ poly) : (crc << 1)`
- **Reflected LSB-first (right-shifting):** `(crc & 1) ? ((crc >> 1) ^ poly) : (crc >> 1)`
- **Alternative C spellings:** 2-block `if`/`else` (either `!= 0` or `== 0`
  condition polarity), straight-line ternary (`IR_SELECT`), and branchless
  mask/multiply forms such as `(crc >> 1) ^ (-(crc & 1) & poly)` or
  `(crc >> 1) ^ ((crc & 1) * poly)`.

Because an 8-iteration bit loop is unrolled into an 8-step chain before
`ir_fold_crc_shift_chains()` runs, disabling loop unrolling also prevents
8-iteration CRC loops from turning into CRC LUTs.

## Discrete feature toggles

Every boolean feature in `opt_toggle_specs[]` ([main.c](../../src/main.c))
accepts both `--no-<feature>` (force off) and `--<feature>` (force on):

| Minimum `-O` | Feature name | What it controls |
| :---: | :--- | :--- |
| `0` | `branch-relaxation` | Rewrite out-of-range relative branches in [relax.c](../../src/relax.c) |
| `1` | `strength-reduction` | Shift/multiply/address strength reduction and recurrence folding |
| `1` | `indexed-dpage` | Direct-page indexed addressing (`dp,x` / `dp,y`) |
| `1` | `direct-dpage` | Direct-page pointer dereferences |
| `1` | `indexed-operands` | Indexed addressing modes in instruction selection |
| `1` | `known-values` | Known-bit, constant, and range propagation ([ir_known.c](../../src/ir/ir_known.c)) |
| `1` | `value-reuse` | Global value numbering and load reuse ([ir_gvn.c](../../src/ir/ir_gvn.c)) |
| `1` | `dp-homes` | Direct-page register/home allocation ([mir_regalloc.c](../../src/ir/mir_regalloc.c)) |
| `1` | `stack-frames` | Hardware stack-relative frame layout (off falls back to Y-indexed frames) |
| `1` | `line-passes` | MIR peephole optimization passes ([mir_peephole.c](../../src/ir/mir_peephole.c)) |
| `1` | `copy-selection` | `MVN`/inline copy and memset selection |
| `2` | `body-optimizations` | Broader ZIR body rewrites, hoisting, and loop specializations |
| `2` | `register-loops` | Register-resident loop counters and cursor promotion |
| `2` | `loop-index-retention` | Retaining loop indices in X/Y and wide-counter compression |
| `2` | `index-elimination` | Removing redundant induction variables after cursor conversion |
| `2` | `divmod-reuse` | Sharing quotient/remainder pairs from a single division |
| `2` | `store-fusion` | Combining adjacent narrow stores |
| `2` | `byte-shuffles` | `XBA` and byte-lane shuffle rewrites |
| `2` | `dp-summaries` | Interprocedural direct-page clobber summaries |
| `2` | `inline` | Automatic and hinted function inlining (`always_inline` still expands) |
| `3` | `bank-specialization` | Bank-specialized call and loop paths |

Four retired legacy switches (`--no-dp-counters`, `--no-register-cursors`,
`--no-region-homes`, `--no-private-regions`) are still accepted as no-ops so
older scripts continue to work.

## Using flags with `tools/build-rom.py`

`tools/build-rom.py` forwards optimization options to application C files:

```text
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O2
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O3 --no-lut-synthesis
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O3 --loop-unroll=full
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O4
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O3 --compiler-flag=--no-dp-homes
```

- `-O0`..`-O4`: sets the optimization preset (`-O4` also turns on `--lto`).
- `--loop-unroll=off|full|all` or `--no-loop-unroll`: overrides loop unrolling.
- `--lut-synthesis=off|small|all` or `--no-lut-synthesis`: overrides ROM LUT synthesis.
- `--no-inline`: disables automatic and hinted inlining.
- `--lto`: enables cross-file source LTO without changing the `-O` level.
- `--compiler-flag=FLAG`: repeatable pass-through for any discrete `zicc` flag.

## Verification

Optimization level selection, override order, loop unrolling modes, LUT
synthesis modes, and MSB-first/reflected CRC matching are verified by
`python tools/run-checks.py --suite opt-flags`
([check-opt-flags.py](../../tests/check-opt-flags.py)).
