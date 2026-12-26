# zicc for Windows x64

Extract the entire ZIP. Keep the folders together, including `internal`.
The package includes Python and the required cc65 tools. You can build your
first Super NES game without installing anything else.

Open PowerShell in the extracted folder and run

```powershell
.\bin\zicc-build.exe examples\hello.c --console --title "HELLO WORLD" -o hello.sfc
```

Open `hello.sfc` in a Super NES emulator. You should see “Hello, Super NES!”
You can also run `examples\build.cmd` from a writable project directory.
It writes the ROM and build files into the current directory.

## Start a project

Copy `examples\hello.c` to your own folder. For a project that handles video
itself, start with `examples\minimal.c` and omit `--console`. From your
project folder, adjust the SDK path and run

```powershell
$sdk = 'C:\Tools\zicc'
& "$sdk\bin\zicc-build.exe" hello.c --console -o build\game.sfc
```

The builder creates the output folder. It places the debugger labels, map,
debug data, allocation report and build logs beside the ROM. Use a writable
output folder separate from the SDK if the SDK is installed read-only.
You can put the SDK's `bin` folder on PATH for shorter commands.

For multiple source files, use a different base filename for each one.
This example uses cross-file optimization. Run it from the SDK folder.

```powershell
.\bin\zicc-build.exe examples\main.c examples\square.c -O4 --console -o multi.sfc
```

## Useful options

| Option | Effect |
| --- | --- |
| `--title "MY GAME"` | Write up to 21 printable ASCII characters into the cartridge header. The default is ZICC. |
| `-O0` through `-O4` | Select optimization. The default is `-O3`. |
| `--binary64` | Use 64-bit doubles for the application and selected runtime routines. |
| `--raw` | Leave the title and checksum for a separate finishing step. |
| `--help` | List all options, including memory layout and assembly inputs. |
| `--version` | Print the SDK version. See BUILD.txt for dependency versions. |

## Existing build systems

`bin\zicc.exe` produces 65816 assembly. `bin\romtool.exe` accepts a raw
image, a finished ROM path and a title text file. The Python entry point
`tools\build-rom.py` keeps producing raw images even when the output filename
ends in .sfc. Projects that invoke Python themselves still need their own
Python environment. Set CC65_BIN to use a different assembler toolchain.
Clear it to use the included tools.

See [C language and hardware rules](docs/operations.md),
[library functions](docs/libc.md) and [ROM allocation](docs/rom-allocation.md).
The prebuilt libc.a uses the default 32-bit double ABI.

## Credits

The [zicc licence](LICENSE) covers the project. The SDK includes unmodified
ca65, ld65, od65 and longbranch.mac from [cc65](https://github.com/cc65/cc65)
under the [cc65 licence](internal/cc65/LICENSE). The private
[CPython distribution](https://www.python.org/) includes its
[licence and notices](internal/python/LICENSE.txt). Its module search path
is configured for the bundled tools. These programs run on the PC.
The optional text console uses a converted libnds font in the ROM.
See the [font notice](assets/console/source/libnds_license.txt) and
[conversion notes](assets/console/readme.md).
