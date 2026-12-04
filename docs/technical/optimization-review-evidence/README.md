# Optimization review repair verification

All five findings in the 4 December 2026 review have been repaired. The fixes apply to reviewed commit `42e1ebce2d959a0abea85f195a05fab446a1171b`.

- Read-only table growth preserves independently owned jump tables
- Constant switch analysis sign-extends signed selectors at their actual width
- Unswitch cloning gives calls independent argument lists and remaps arguments, indirect callees, and aggregate-return storage pointers in cloned and moved blocks
- Escape analysis checks those same call fields and skips unswitching when loop values escape
- Two-value shift specialization runs before the broader computed-jump ladder

The registered `optimization-review` compiler part checks mixed table lowering and runtime case/default values, the signed result 34, both unswitch dispatch outcomes and every observed argument, the final counter at a shared exit, both two-value shift counts, and the broader 0..7 ladder. It compiles kernel and driver separately with `-O3 --no-inline --ir-verify`.

The host IR checks cover repeated read-only table growth and normal destruction, signed boundaries and unsigned high bits in constant switches, independent cloned call arguments, indirect callees and return-storage remapping, and escape rejection for each of those call fields. All 33 IR test executables passed.

## Matched shift measurement

The baseline is `9eeecfec037c10f0b21a0f6c77fccd85a33f1f09`, the parent of the reviewed commit. Its saved compiler and the repaired compiler compiled the exact same `shift_two_values.c` separately from the shared driver, without LTO. Both used `-O3 --no-inline --ir-verify`, FastROM, `lorom32.cfg`, 16-bit near pointers, the `near7e-far24pad32` ABI, and the same linked runtime.

| Measurement | Baseline | Repaired |
| --- | ---: | ---: |
| Count 6 timed call | 37,510 to 37,550 master clocks | 37,510 to 37,550 master clocks |
| Count 7 timed call | 40,702 master clocks | 40,702 master clocks |
| Whole program, main entry to exit checkpoint | 523,720 master clocks | 523,720 master clocks |
| Kernel code | 61 bytes | 61 bytes |

The per-call boundary is entry to `measure_start` through entry to `measure_end`, including the same marker and caller overhead. Each run makes six calls, alternating counts 6 and 7, with 128 words per call. Hooks check entry count, pointer, length, count, all initial input words, all 768 stores, their addresses and results. The C driver also checks every resulting word. This restores the baseline cost; the review had measured 55,710 to 55,750 and 57,326 master clocks for the regressed count-6 and count-7 calls, respectively.

Two fresh emulator runs per variant passed with the timing sequences retained in `timing_manifest.json`. `cache.log` records all four cache misses. The final rebuilt compiler generated the same ROM bytes and reused these passing results with caching enabled. Baseline and repaired ROM SHA-256 hashes are identical. Compiler, kernel, driver, ROM and runtime hashes, repeated results, source, assembly and execution assertions are preserved here. The runner remains in `tests/check-shift-selection.py` and is registered as compiler part `shift-selection`.

To repeat using a baseline compiler:

```powershell
python tests/check-shift-selection.py --baseline-compiler path/to/baseline/zicc.exe
```

An existing baseline assembly file can instead be supplied with `--baseline-assembly`; add `--baseline-compiler` to retain its compiler hash. Normal checks measure the current compiler alone. Output goes to `logs/shift-selection-check`, or the selected `ZICC_LOGS_DIR`.

## Verification commands

All passed on the final implementation:

```powershell
make build/zicc.exe
python tools/run-checks.py --suite ir --suite codegen-optimizations --suite opt-flags
python tools/run-checks.py --part switch --part optimization-review --part shift-selection
python tests/check-shift-selection.py --baseline-compiler logs/review-latest/parent/zicc.exe
git diff --check
```

The focused suite runs retained emulator caching. The final `make check` passed all 33 suites and 192 jobs (1,429 emulator cache hits, 0 emulated misses). The complete standalone `python tests/check-compiler.py` corpus also passed.

The `D:/dev/dragon` standard ROM was rebuilt with the repaired compiler. Its SHA-256 stayed byte-identical to the pre-fix ROM (`897841FA3EB44674C501FB51D7A003071FF9E80A09E4C6D7F18C603801F3B02B`). Full Dragon matrices were run on both ROM builds. All 39 SNES and performance jobs passed in each run, including sprite comparisons. The same unrelated host job failed both times: `test_object_processing` links `src/obj.c` without defining `m_smoke_sprite_count` and `m_smoke_sprites`. Across the 15 performance scenarios, 82 measured phases had identical frame counts, lag, OAM state, hitbox workload and busy-clock metrics. The comparison report is under `D:/dev/dragon/build/test_runs/codex-zicc-performance-compare.txt`.
