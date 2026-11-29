"""Check guarded word reads, scaled ROM indexes, and byte and word updates."""
import importlib.util
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'guarded-reads-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    source = (ROOT / 'tests/guarded_reads_cases.c').read_text()
    objects = [ROOT / 'build' / (name + '.o') for name in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('guarded_reads', source, extra_objects=objects,
                                             flags=('--large-rom-objects',))
    support.emulate(rom, labels, 0)

    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'guarded_reads.s').read_text()
        distance = body(assembly, 'guarded_difference')
        assert distance.index('    beq ') < distance.index('_origin_x'), distance
        assert distance.index('    cmp #$0041') < distance.index('_origin_y'), distance

        tables = body(assembly, 'shared_word_index')
        assert tables.count('    asl a\n') == 1, tables
        assert re.search(r'lda f:_\w+__table_x,x.*adc f:_\w+__table_y,x', tables, re.S), tables
        mixed = body(assembly, 'mixed_index_scales')
        assert mixed.count('    asl a\n') == 3, mixed

        mix = body(assembly, 'mix_word')
        assert re.search(r'    eor a:\.loword\(_\w+__mix_state\)', mix), mix
        assert '    stx z:' not in mix, mix

        ticks = body(assembly, 'step_ticks')
        assert '    dec a:$0004,x\n' in ticks, ticks

    print('guarded read, shared index and update checks passed')


if __name__ == '__main__':
    main()
