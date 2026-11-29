"""Neighbour reads of two arrays at one moved position, as a flow-field step picks its next cell.

One fixture runs in Mesen and as an MSVC host program, and every cell's choice must match a
plain indexed version. The strict IR backend must read the second array through the shared
position (sym,x) and return that same position, not build a second pointer for it."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'next-cell-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/next_cell_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('next_cell', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        step = body((OUT / 'next_cell.s').read_text(), 'next_cell')
        # Each held-cell test indexes the array by the moved position, which is also the result
        assert len(re.findall(r'^    lda a:\.loword\(_taken\),[xy]$', step, re.M)) == 4, step
        assert not re.search(r'#\.loword\(_taken\)', step), step
        assert not re.search(r'eor #\$FFFF', step), step

    print('PASS: neighbour steps match a plain indexed version, held cells read by the shared position, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
