---
name: check-dev-roms
description: >-
  Build and compare all external SNES projects in D:\dev\ against a zicc compiler change,
  then verify correctness and performance for any ROM whose bytes change. Use when asked to
  check D:\dev\ SNES projects or measure real-world ROM impact after compiler edits.
---

# Checking D:\dev\ SNES Projects with zicc

Use this runbook to compare all 21 `zicc`-built SNES ROMs in `D:\dev\` before and after a compiler change. Do not skip a project just because its upstream Makefile or default branch does not mention `zicc`.

## Projects to Check

1. **`D:\dev\dragon`** (`dragon.sfc`)
   - Build: `cd D:\dev\dragon; make` (outside sandbox).
   - Full tests: `python -B D:\dev\dragon\tools\run_tests.py full --out D:\dev\dragon\build\test_runs\<tag>` (outside sandbox).
   - Profiling: `python -B D:\dev\dragon\tools\profile_run.py run --scenario <name> --rom <rom> --out <dir>` and `profile_run.py compare <base> <new>`.

2. **`D:\dev\sphere`** (`sphere.sfc`)
   - Build: `cd D:\dev\sphere; make` (outside sandbox).

3. **`D:\dev\BouncingSprites`**
   - Upstream Makefile does not list `zicc`, but `zicc` compiles it directly. Ignore the upstream compiler list and build it via `tools/build-rom.py`:
     - Stage `SimpleCDemos/BouncingSprites/mainBankZero.c`, `sprites.png`, and `SimpleCDemos/shared/src/{initsnes.c,initsnes.h,int_snes_xc.h,snes_regs_xc.h}` into a scratch directory.
     - Generate `build/assets/ball16.inc` and `build/assets/ball64.inc` in the scratch directory using `pySnesDevTools` (same calls as `convert.py`).
     - In the staged copy of `initsnes.h` and `initsnes.c`, add `* __far` to `LoadCGRam`, `LoadVram`, `ClearVram` `pSource` parameters and to the `&kZero` casts.
     - Build `mainBankZero.c` and `initsnes.c` with `tools/build-rom.py` + `bin/romtool.exe`.

4. **`D:\dev\snes-compiler-benchmarks`** (15 benchmarks)
   - `zicc` is configured on the `origin/zicc` branch (default flags `[]`, separate TUs). Even if the checkout is on `main`, build every `suite/<name>/bench.c` together with `harness/c/main.c` and `harness/c/done.c` via `tools/build-rom.py` + `bin/romtool.exe`.

5. **`D:\dev\pi`** (`pi-benchmark` and `pi-standalone`)
   - `pi-benchmark`: copy `benchmark/src/{driver.c,buffer.c,snes.c}`, `kernel.c`, and `pi.h` into one staging directory (do not pass a second `-I`, which overrides `zicc`'s standard include path) and build with `--console`.
   - `pi-standalone`: build `main.c`, `kernel.c`, `console.c` with `--console`.

6. **`D:\dev\whetstone`**
   - Build `benchmark.c` with `--console`.

## Comparison & Verification Steps

1. Snapshot baseline ROM SHA-256 hashes before rebuilding (or build a baseline `zicc.exe` from `HEAD` in a temporary `git worktree` under scratch, and remove the worktree when done).
2. Rebuild all 21 ROMs with the updated `bin/zicc.exe` and compare SHA-256 hashes.
3. For any ROM that changed:
   - Diff the generated assembly from the final allocation stage to see what changed.
   - Run correctness tests and performance profiling (before vs after) to verify there are no regressions.
