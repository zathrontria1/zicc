"""Reads from named objects and direct page globals stay cheap.

One fixture runs in Mesen and as an MSVC host program. A row builder like Dragon's
map_build_row() reads bytes through a far cursor made from a near named grid, and a field
lookup like pathfinding_steps() tests and indexes a direct page pointer global.

The strict IR backend must:
- Read the grid through near addressing with no bank test, since a pointer into a named object
  is never null and its steps stay in that object's bank
- Read each widened byte outside a loop as a masked word, with no width switch
- Read the direct page global where it is used, instead of from a scratch copy
- Step a returned word in A, not through X"""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'object-reads-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/object_reads_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('object_reads', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'object_reads.s').read_text()
        row = body(assembly, 'build_row')
        steps = body(assembly, 'steps')

        # The grid cursor needs no bank, so there is no null test and no long indirect read
        assert '#$007E' not in row and '[' not in row, row

        # Every cell byte is a near word read and a mask, with no width switch
        assert len(re.findall(r'^    lda a:\.loword\(_grid(?:\+\$[0-9A-F]+)?\),x\n    and #\$00FF$',
                              row, re.M)) == 4, row
        assert 'sep #$20' not in row, row

        # The direct page pointer is read where it is tested and where it is added
        assert re.search(r'^    lda z:_ready\n    beq ', steps, re.M), steps
        assert re.search(r'^    adc z:_ready$', steps, re.M), steps

        # The result steps down in A
        assert re.search(r'^    dec a\n    dec a\n    rts$', steps, re.M), steps
        assert not re.search(r'^    tax\n    dex\n', steps, re.M), steps

    print('object reads checks passed')


if __name__ == '__main__':
    main()
