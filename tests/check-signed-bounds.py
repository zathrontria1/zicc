"""Signed bounds read fresh inside a loop keep the signed subtract.

One fixture runs in Mesen and as an MSVC host program. A box search like Dragon's
map_find_door() tests a fixed point against signed bounds read from a far list, with points and
boxes at both ends of the signed range.

The strict IR backend could flip the sign bit of both sides and compare unsigned. The fixed
point's flip moves out of the loop, but each bound is read fresh and must be flipped in A, so it
is parked in scratch and the point reloaded for every compare. The signed subtract reads the
bound straight from memory instead, so the loop must keep it."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'signed-bounds-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/signed_bounds_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('signed_bounds', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        search = body((OUT / 'signed_bounds.s').read_text(), 'find_box')

        # No bound is flipped and parked in scratch for an unsigned compare
        assert not re.search(r'^    eor #\$8000\n    sta ', search, re.M), search

        # Each bound comes straight from the list, and the carry can be set before entering the block
        assert len(re.findall(r'^    lda \[__arith_\S+\](?:,y)?\n(?:    (?:clc|sec)\n)?    sbc \S+\n    bvc ',
                              search, re.M)) >= 4, search

    print('signed bounds checks passed')


if __name__ == '__main__':
    main()
