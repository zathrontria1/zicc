# zicc

zicc turns C programs into ROM files you can run on a Super NES or in an emulator.

zicc runs on Windows and Linux. It turns C into 65816 assembly, ca65 assembles that code,
and ld65 links it into a ROM. The included runtime starts your program and
provides a text console, interrupt support, math routines and a small C library.
Check which C features zicc supports before you port an existing program.
[Supported C features and limits](docs/operations.md#unsupported-c-features)

## Getting started

For the Windows x64 ZIP, extract the entire folder and follow the
[portable SDK guide](docs/windows-sdk.md). It includes the compiler, the
ROM builder, a private Python runtime and the required cc65 tools.

### Building from source on Windows

Install these tools on Windows.

- [MSVC](https://visualstudio.microsoft.com/visual-cpp-build-tools/) with C17 support, discoverable through [`vswhere`](https://github.com/microsoft/vswhere).
- `ca65`/`ld65` and the other [cc65](https://cc65.github.io/) tools (pointed to by `$CC65_BIN`).
- A [native Windows build of GNU Make](https://sourceforge.net/projects/ezwinports/) on `PATH`. Check that `make --version` reports `Built for Windows32`.
- [Python 3](https://www.python.org/downloads/) and [PowerShell](https://learn.microsoft.com/en-us/powershell/scripting/install/installing-powershell-on-windows). Verification also uses [Pillow](https://pypi.org/project/pillow/) and [MesenCE](https://github.com/nesdev-org/MesenCE).

In PowerShell, open the folder containing this README and run `make`.

```powershell
make
```

This builds `bin/zicc.exe`, `bin/romtool.exe`, `bin/libc.a`, and the target
headers in `bin/include/`. The compiler finds these headers beside its
executable. Use `-I` to select a different header directory. Quoted
`#include` and `#embed` names search the including file's folder, then each
`-iquote` folder in order, then the header directory. Intermediate
files and the tools used by the repository's ROM builder stay in `build/`.

Pass `samples` to build the sample ROMs.

```powershell
make samples
```

Open `build/minimal.sfc` for an idle loop or `build/prompt.sfc` for a text
prompt. See the [samples guide](samples/readme.md) for the other ROMs.

Use the `minimal` or `prompt` target to build an individual ROM. Pass
`"CC65_BIN=/path/to/cc65/bin"` if cc65 is installed elsewhere. Other
project guides use `make` for the same native Windows build of GNU Make.

### Linux

On Linux, install GNU Make, a C17 compiler (`cc`, or set `CC`), cc65 and
Python 3. Make uses the cc65 tools on `PATH`. Pass `CC65_BIN=/path/to/cc65/bin`
if they are elsewhere.

```sh
make
make samples
```

## Building your own ROM

[The samples](samples/readme.md) show the supported language and library features.
Use `samples/minimal.c` as a starting point for a program that initializes its own
video and hardware, or `samples/prompt.c` for the bundled text console.

After `make`, the ROM builder accepts one or more C source files. For example:

```text
python tools/build-rom.py samples/minimal.c -o build/my-game.raw
bin/romtool.exe build/my-game.raw build/my-game.sfc tests/title.txt
```

Replace `samples/minimal.c` with your own C files. Give each file a different
name before the `.c` extension, even if the files are in different folders. Add `--console` to the Python command to include
the text console. The second command adds the ROM title and checksum. Supply your
own title file containing 0-21 characters, or use `TITLE_FILE=path/to/title.txt`
with the sample Make targets.

### Packaging the Windows SDK

Run `make release` to build a fresh ZIP and its SHA-256 checksum in `dist/`.
Run `make check-release` to build and test the archive, or
`python tools/run-checks.py --suite release` to retest an existing archive
with the development executables already built. The ordinary build and test
targets do not download SDK dependencies.

Packaging uses Git, the Windows SDK resource compiler and the Windows build
tools above. Point `CC65_BIN` to the bin folder of the pinned Windows cc65
build (Git 80ff9d3) with its sibling asminc folder. Packaging verifies the
hashes in [package-windows.py](tools/package-windows.py). The first run
downloads the pinned CPython embeddable archive and cc65 licence into
`build/release-cache/`. Subsequent runs can use that verified cache offline.
The release builds its own default 32-bit-double library in a temporary tree.
Set the SDK version and Windows file version in [version.h](src/headers/version.h).
The package uses current working files for tracked source paths. Review the
working tree and BUILD.txt before publishing.

A normal build starts with a 64 KiB FastROM HiROM image. If the program needs
more space, the builder doubles the ROM size, up to 4 MiB. It saves the linked
assembly and a map showing where it placed the code and data. It also saves
debugger labels and the details of each placement attempt. See
[ROM building and allocation](docs/rom-allocation.md) for details.

## Optimization levels

Pass `-O0`, `-O1`, `-O2`, `-O3`, or `-O4` to `zicc` or `tools/build-rom.py` to
choose how hard the compiler works to make your ROM faster (`-O3` is the
default):

- **`-O0`**: Turns off optional optimizations. Fastest to compile and easiest
  to step through in a debugger, but the ROM will be much larger and slower.
- **`-O1`**: Turns on basic, safe cleanups (direct-page homes, simple
  peepholes, constant/value reuse, and indexed addressing) without growing
  code size. Good for compact code and quick builds.
- **`-O2`**: Turns on full loop, body, and inlining optimizations plus tiny
  ROM lookup tables and small full-unrolled loops. Strong speed without big
  ROM growth.
- **`-O3`** *(default)*: Maximum single-file speed. Adds partial loop
  unrolling, bank specialization, and larger synthesized ROM lookup tables
  (such as 256-entry CRC and popcount tables).
- **`-O4`**: Everything in `-O3`, plus cross-file source LTO (`--lto`) when
  building multiple C files through `tools/build-rom.py`, letting the compiler
  inline functions across `.c` files.

```text
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O2
python tools/build-rom.py src/main.c src/game.c -o build/game.raw -O3 --no-lut-synthesis
```

You can still turn individual features on or off on top of any `-O` level
(such as `--loop-unroll=off|full|all`, `--lut-synthesis=off|small|all`,
`--no-inline`, or any discrete `--no-*` switch). For the exact per-level
breakdown and every flag, see
[Optimization selection and flags](docs/technical/optimization-selection.md).

## Target essentials

- Integer sizes on the SNES can differ from those on your PC. `char` is
  unsigned and 8 bits wide. `short` and `int` are 16 bits, `long` is 32 bits,
  and `long long` is 64 bits. All floating types use IEEE binary32
  by default. Pass `--binary64` to zicc or the ROM builder, or
  `BINARY64=1` to Make, to select binary64 `double` and `long double`.
- The hardware stack defaults to 1,024 bytes at `$0100`–`$04FF`. Set
  `--stack-size BYTES` in the ROM builder or `STACK_SIZE=BYTES` in Make to
  reserve 256–7,936 bytes. Near globals start immediately above the stack.
  File-scope `__loram` globals allocate first and must fit entirely through
  `$7E1FFF`. See [stack size and low-RAM placement](docs/operations.md#hardware-stack).
- Ordinary pointers are 16-bit addresses into WRAM bank `$7E`. ROM objects and
  literals use 32-bit `__far` pointers. A pointer to `const` alone does not make
  it far.
- Hardware registers require explicit bank-zero far addresses. For example,
  `*(unsigned char * __far)0x004200UL = 0x80;` writes NMITIMEN.
- Startup clears WRAM and copies initialized writable globals before `main()`.
  Linking the console also initializes its display and enables NMI. Other
  applications enable NMI after initializing their handler state.
- Native `__interrupt(nmi)`, `__interrupt(irq)`, `__interrupt(brk)` and
  `__interrupt(cop)` handlers are supported. See the
  [interrupt contracts](docs/operations.md#native-interrupt-functions)
  before writing handlers.

Structures, unions, fixed multidimensional arrays, typedefs, switch statements,
recursion and binary asset inclusion through C23 `#embed` are supported.
The [calling rules](docs/operations.md#calls-frames-and-returns) cover aggregate
arguments and returns by value, including passing a returned aggregate directly
as an argument. The [function pointer rules](docs/operations.md#function-pointers)
cover callbacks and indirect calls. The
[language and target reference](docs/operations.md) describes the exact
rules, including memory layout, `volatile` MMIO and preprocessing.

## Library and console

The [C library reference](docs/libc.md) lists the APIs supported under
each header, including console I/O, allocation, strings, character tests and timing.
`<time.h>` provides an NMI-driven frame clock at 60 Hz NTSC or 50 Hz PAL;
[frame timing](docs/operations.md#frame-timing) explains interrupt ownership.

The optional console displays 64x28 characters in 512x224 Mode 5. Use
`printf` to write text. The console updates the screen during the pause between
frames (VBlank). Use `fflush` to wait for pending updates.
`fgets` currently replays the bundled input file on each call. The samples do not
yet provide interactive keyboard or controller input. See
[text I/O](docs/operations.md#floating-runtime-and-text-io) for formats
and floating-console support.

## Further reading

- [Sample programs](samples/readme.md)
- [Supported C features and target rules](docs/operations.md)
- [Supported C library](docs/libc.md)
- [Compiler optimizations, examples and conditions](docs/optimizations.md)
- [Compiler internals, verification and performance reports](docs/technical.md)
- [Third-party sources and notices](docs/third-party.md)

Compiler development commands, benchmark methodology, optimization history and
verification evidence are documented in the technical guide.
