# Bank-bounded memory transfers

The far memory routines now use assembly block moves, and the crossing-source
path in ordinary `memcpy` delegates to the same engine. Normal in-bank
`memcpy` retains its existing block-move path. Variable-count near-to-near
calls select the existing near helper without padding the source into a far
argument. The helper forwards a crossing source to the generic chunk engine.
Public signatures and pointer conversions are unchanged.

The private frame stores the instruction bytes, source and destination cursors,
32-bit remaining count, chunk-minus-one, direction and fill seed. Each forward
chunk uses the smaller of the source-bank space, destination-bank space and
remaining count. Backward chunks use the space back to each bank's beginning.
Using count-minus-one represents 65,536 bytes as `$FFFF`. A fill writes one
seed byte from its stack frame, then copies that seed forward through the rest
of the bank-bounded chunk. The next bank gets a fresh seed.

All state survives nested calls without sharing direct-page scratch. The thunk
runs from the hardware stack in bank zero and returns with `RTL` to the code
bank. DBR is restored after the complete operation. The staged linker adjusts
caller-owned argument offsets for long returns without changing private-frame
or thunk offsets.

## Correctness coverage

`tests/check-memory-functions.py` covers variable-count header calls, null
zero-length calls, zero/one/odd counts, exact endings, independent source and
destination crossings, full-bank copies and fills, 65,535/65,536/65,537-byte
fills, 80,000-byte overlapping moves in both directions, identical pointers,
return values, and staged long calls. The full-bank copy reads mapped ROM and
checks each destination byte against that ROM address.

The existing libc suite keeps near-copy/move/fill and low-WRAM mirror coverage.
Its assembly probe now checks far return banks, Y, D, DBR, register widths,
reserved scratch and stack balance. Real NMIs interrupt a long far forward
copy, a backward move and a full-bank fill. The assembly handler saves the
interrupted state and makes nested near and far memory calls. Both NTSC and PAL
runs must see an interrupt inside the stack thunk. Application-WRAM checks
exercise the assembly archive member through manual and staged links.

The ROM builder registers far-memory and far-heap assembly alongside the other
runtime providers. Its normal dependency resolver follows runtime imports, so
`memcpy` can pull in `far_memcpy` without an application reference to a far
routine. Provider regression cases build and execute `memcpy`, `memmove`, and
the near helper with short and long calls, while checking that the unused far
heap stays out of the linked image.

## Matched copy measurements

Run `python tools/measure-memory-functions.py`. The tool retains the driver,
assembly, ROM, callback script, two execution transcripts, SHA-256 hashes and
measurements under `logs/memory-functions-comparison/`. The old assembly is
kept in `tests/fixtures/memory-copy-before.s` solely as comparison input.

The driver and assembly kernels are separate translation units without LTO.
Both versions receive the same runtime source, destination and count. Each
call must return the expected pointer, and the driver checks every copied byte.
Timing covers JSR through return and excludes argument pushes for both versions.
Both runs agreed exactly on 2026-12-02. The configuration is FastROM code,
WRAM data, and the existing near7e-far24pad32 ABI with the same linked runtime.
These are individual call measurements, not whole-program throughput figures.

| Source path | Bytes | Before clocks | After clocks |
| --- | ---: | ---: | ---: |
| In-bank far | 0 | 144 | 144 |
| In-bank far | 17 | 1,946 | 1,946 |
| In-bank far | 4,096 | 220,494 | 220,494 |
| Crossing far | 17 | 4,920 | 6,526 |
| Crossing far | 4,096 | 988,206 | 225,034 |
| Near | 0 | 184 | 326 |
| Near | 1 | 1,114 | 558 |
| Near | 17 | 1,946 | 1,294 |
| Near | 4,096 | 220,494 | 194,568 |

The 4,096-byte crossing copy takes about 4.4 times less time. The 17-byte
crossing copy is slower because two chunk setups outweigh the transfer saving.
The near helper also has a higher zero-count cost than the generic early return.
These small-count costs are retained visibly rather than hidden in aggregate
throughput.

Setup and transfer costs can be distinguished using the 17-byte and 4,096-byte
measurements, which have the same bank-crossing topology. Their average slopes
are about 241.1 clocks per extra byte before and 53.6 after for crossing copies,
and 53.6 before and 47.4 after for near copies. These slopes include bus timing
and refresh effects; they are not isolated instruction timings. The zero-count
rows measure only each early-return path and do not estimate nonzero setup.
Full raw results include the one-byte and zero-byte cases for every path.

## Full verification before commit

On 2026-12-02, `python tools/run-checks.py` under the MSVC environment passed
all 33 suites in 37.72 seconds. Emulator caching remained enabled: 1,413
results were reused and eight ran fresh. The retained run is
`logs/check/20261202T121726.824407Z/`.

`make check` failed before executing recipes because the installed GNU Make
crashed with Windows exception `$C0000008`. Redirecting handles and running
with a terminal did not recover it. The full verification runner was invoked
directly against the previously rebuilt compiler and affected runtime objects;
the Make-driven prerequisite phase was not verified in that run.
