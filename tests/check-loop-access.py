"""Build the standalone loop access sample and check its result in Mesen."""
import os
import importlib.util
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler_check', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)
if support.OUT == Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'compiler-check':
    support.OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'loop-access-check'


def indexed_reads(assembly):
    offsets = []
    offset = None

    for line in assembly.splitlines():
        op = line.strip()
        immediate = re.fullmatch(r'ldy #\$([\da-fA-F]+)', op)

        if immediate:
            offset = int(immediate[1], 16)
        elif op == 'iny' and offset is not None:
            offset += 1
        elif op == 'dey' and offset is not None:
            offset -= 1
        elif op.startswith('ldy ') or op in ('tay', 'txy', 'ply'):
            offset = None
        elif re.fullmatch(r'lda \[\w+(?:\+\d+)?\],y', op):
            offsets.append(offset)

    return offsets


def check_ir_scans(byte_body, word_body):
    forward, rest = byte_body.split('cmp #$0405', 1)
    backward = rest.split('cmp #$029A', 1)[0]

    # Y retains the final forward offset on the successful comparison edge
    assert indexed_reads(forward) == [2, 3, 4], forward
    assert indexed_reads(forward + '\n' + backward) == [2, 3, 4, 4, 3, 2], backward
    first, rest = word_body.split('cpx #$8AF1', 1)
    second, scans = rest.split('cpx #$C6BE', 1)
    assert indexed_reads(first) == [8, 6, 4], first
    assert indexed_reads(second) == [4, 6, 8], second

    # Each sentinel loop reads one word per iteration and adjusts the bank on wrap
    paths = re.findall(r'^(\w+) = \*\n    lda \[(\w+(?:\+\d+)?)\]\n(.*?)^    bra \1$',
                       scans, re.M | re.S)
    assert len(paths) == 4, scans

    for i, (label, cursor, body) in enumerate(paths):
        advance, edge = ('adc', 'bcc') if i % 2 == 0 else ('sbc', 'bcs')
        assert '    beq ' in body and 'lda [' not in body and 'sep #$20' not in body, body
        assert ('cmp #$BEEF' in body) == (i >= 2), body
        assert f'{advance} #$0002\n    sta z:{cursor}\n    {edge} {label}\n' in body, body


def main():
    raw = support.OUT / 'loop_access.raw'
    rom = raw.with_suffix('.sfc')
    support.run([sys.executable, ROOT / 'tools/build-rom.py', ROOT / 'samples/loop_access.c',
                 '-o', raw], timeout=90, binary64=False)
    support.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])
    labels = {name.removeprefix('__id_'): int(address, 16)
              for address, name in re.findall(r'^al (\w+) \.(\S+)$',
                                              raw.with_suffix('.labels').read_text(), re.M)}
    support.emulate(rom, labels, expected_return=0)
    allocation = json.loads(raw.with_suffix('.allocation.json').read_text())
    assembly = (Path(allocation['evidence']) / f"stage{allocation['stage']}" / '0_loop_access.s').read_text()
    # These kernels run against all four storage sources. Check each lowering
    # separately so a fast loop cannot hide a fallback elsewhere in the sample
    byte_body = assembly.split('__loop_access__check_bytes:\n', 1)[1].split('__size_loop_access__check_bytes', 1)[0]
    word_body = assembly.split('__loop_access__check_words:\n', 1)[1].split('__size_loop_access__check_words', 1)[0]
    if os.environ.get('ZICC_IR') == '1':
        check_ir_scans(byte_body, word_body)
    else:
        assert '; unrolled indexed far doubling sum: 3 elements' in byte_body
        assert '; unrolled far pointer doubling sum: 3 elements' in byte_body
        assert word_body.count('; far load through updated cursor') == 3
    print('PASS: byte and word loop access in ROM, static RAM, stack and heap')


if __name__ == '__main__':
    main()
