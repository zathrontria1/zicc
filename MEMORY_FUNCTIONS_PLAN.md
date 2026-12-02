# Memory function optimization plan

Status: implemented on 2026-12-02. Runtime, compiler selection, correctness checks and repeatable timing coverage are recorded in `docs/technical/memory-functions.md`.

## Goal

Keep the existing public function signatures and make each implementation choose the fastest safe path. Bank crossings use block-copy chunks instead of forcing the whole operation into a byte loop.

The investigation was prompted by `D:\dev\dragon\wall-overlay-performance.md`. The current `far_memcpy`, `far_memmove`, and `far_memset` implementations in `runtime/far-memory.c` use C byte loops. Ordinary `memcpy` already uses `MVN` for an in-bank source but falls back to a byte loop for a crossing source. A near-only copy helper also exists, but normal header-based calls with variable counts do not select it.

## Public contracts

| Function | Destination | Source | Byte count | Overlap |
| --- | --- | --- | --- | --- |
| `memcpy` | Near WRAM, entirely within bank `$7E` | Near WRAM or far RAM/ROM; may cross physical banks | 16-bit `size_t` | Ranges must not overlap |
| `memmove` | Near WRAM, entirely within bank `$7E` | Near WRAM or far RAM/ROM; may cross physical banks | 16-bit `size_t` | Supported |
| `memset` | Near WRAM, entirely within bank `$7E` | Low byte of `value` | 16-bit `size_t` | Not applicable |
| `far_memcpy` | Far writable RAM; may cross physical banks | Near WRAM or far RAM/ROM; may cross physical banks | 32-bit `unsigned long` | Ranges must not overlap |
| `far_memmove` | Far writable RAM; may cross physical banks | Near WRAM or far RAM/ROM; may cross physical banks | 32-bit `unsigned long` | Supported, subject to the alias qualification below |
| `far_memset` | Far writable RAM; may cross physical banks | Low byte of `value` | 32-bit `unsigned long` | Not applicable |

All functions return their original destination pointer, with the same near or far type as today. Near pointers passed to far parameters widen using the existing pointer conversion rules.

## Copy paths

1. **Both pointers are known to be near WRAM pointers.** Use direct `$7E` to `$7E` `MVN`, including variable counts. Constant-count calls can continue to inline the operation when appropriate.
2. **Far addressing is needed, but both spans stay within their respective banks.** Use one `MVN` with the actual source and destination banks. Determine this once per call, unless the compiler already proves it.
3. **Either span crosses a physical bank boundary.** Copy in chunks. Each chunk ends at the earliest of the source bank boundary, destination bank boundary, or end of the requested copy. Advance the cursors, update the bank numbers, and repeat.

For example, if the source has 16 bytes left in its bank and the destination has 48 bytes left, the first chunk copies 16 bytes. The next chunk uses the next source bank and can copy another 32 bytes before the destination also changes banks.

No caller-supplied non-crossing promise or new API is needed initially. The runtime can discover the appropriate path cheaply. The compiler can skip that work where it already knows the answer.

## Overlapping moves

- Copy forward when the destination is below the source, or the ranges do not overlap.
- Copy backward when the destination starts inside the source range at a higher address.
- Use `MVN` for forward chunks and `MVP` for backward chunks.
- For backward copies, choose chunks based on the space back to each bank's beginning.
- An identical source and destination returns immediately.

Different SNES addresses can refer to the same physical RAM. Preserve ordinary `memmove`'s existing low-WRAM mirror handling. For `far_memmove`, guarantee overlap handling for linearly addressed ranges, including `$7E` to `$7F` crossings, while leaving overlap through different mirror addresses outside its contract. This keeps the initial change focused and avoids claiming support that its current address comparison does not provide.

## Filling

- `memset` keeps its existing seeded `MVN` approach.
- `far_memset` seeds a byte and fills the rest of each bank-bounded chunk with overlapping `MVN`.
- Seed each new destination bank separately, so filling never depends on wrapping within the previous bank.

## Edge cases and execution requirements

- **Zero count:** return the destination without reading or writing memory. Null pointers are acceptable for this case.
- **Exact bank endings:** valid. A span ending immediately after offset `$FFFF` does not require another chunk.
- **65,536-byte chunks:** supported internally, with explicit handling of `MVN`/`MVP`'s count-minus-one convention.
- **Large far counts:** process the full 32-bit count, provided the addressed ranges are valid.
- **Address progression:** advance through physical 24-bit addresses. Crossing a bank does not skip unmapped regions or follow a logical ROM-asset layout.
- **Range validity:** callers supply readable source spans and writable destination spans. These routines target ordinary memory; they do not provide volatile or device-register access semantics.
- **Interrupts:** preserve Y, D, DBR, reserved scratch, and the required register widths. Keep per-call state safe from nested calls by an assembly interrupt handler that preserves the interrupted CPU state. Existing restrictions on C interrupt handlers still apply.

The 16-bit count limit of ordinary `memcpy`, `memmove`, and `memset` remains unchanged. A diagnostic for a constant such as `65536UL` narrowing to zero is a separate compiler improvement and is outside this runtime change.

## Implementation and verification

Implement the runtime changes in 65816 assembly. Improve compiler selection of the near-only copy path where the original source is known to be near.

Verification must cover:

- All three copy paths, including variable-count near copies
- Independently crossing source and destination boundaries, and crossings at different positions
- Exact bank boundaries and full-bank chunks
- Zero, one, odd, and large counts, including counts above 65,535 for far functions
- Overlap in both directions, identical pointers, and existing ordinary `memmove` mirror behavior
- Fill behavior across destination banks
- Return values, register widths, register and scratch preservation, and stack balance
- Interruption during block moves, including nested memory calls from a suitable assembly handler

Use focused checks and register any new coverage in the existing verification workflow. Performance checks should compare matching copies and separate setup cost from transfer cost. Retain the relevant assembly and measurement evidence under the repository's comparison methodology.

## Scope

Included: optimized assembly far-memory implementations, bank-bounded block moves, improved selection of the existing near-only copy path, related verification, and documentation.

Excluded initially: new public non-crossing APIs, general overlap recognition across different far mirror addresses, changing `size_t` or public signatures, and narrowing diagnostics for oversized ordinary-memory counts.
