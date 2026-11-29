"""Pointers that step together through named arrays share one loop index.

One fixture runs in Mesen and as an MSVC host program. A pool walk like Dragon's
fireball_update_live() moves an item pointer, two word arrays and a low-RAM sprite cursor by one
slot at a time, and removing an item shrinks the end. Its results must match a plain index
version for empty, partial and full pools. A byte scan with a bounded end must match a plain
count. The strict IR backend must give the sprite cursor the shared index too, test the end
against the last slot's offset instead of rebuilding the item pointer and checking a bound on
every pass, and read the bounded byte scan by index with no separate pointer."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'lockstep-loop-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/lockstep_loop_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('lockstep_loop', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'lockstep_loop.s').read_text()
        walk = body(assembly, 'update_items')

        # The sprite cursor uses the shared index like the three arrays
        assert re.search(r'^    sta a:\.loword\(_sprite_bytes\),[xy]$', walk, re.M), walk
        assert re.search(r'^    sta a:\.loword\(_sprite_bytes\+\$0002\),[xy]$', walk, re.M), walk
        assert '    dec a:.loword(_item_life),x' in walk, walk

        # The last slot's offset plus one is worked out where the end changes, and checked
        # against the bound there, so the pass test is one compare with no item pointer built
        assert walk.count('    sbc #.loword(_items+$0003)') >= 2, walk

        # The rare guard is laid out of the way, so the body follows the test directly
        head = re.search(r'^(cg_\S+) = \*\n    (?:cp[xy] z:\S+|lda z:\S+\n    cmp z:\S+)\n'
                         r'    (?:bcs \S+|bcc :\+\n    jmp \S+\n:)\n    (?:ldx z:|tyx|txy)', walk, re.M)
        assert head, walk
        loop_label = re.escape(head[1])
        assert re.search(r'^    (?:bra|jmp|bcc|bcs) (?:\.loword\()?' + loop_label + r'\)?$', walk, re.M), walk

        # The "below" test leaves the carry clear, so the first add in the body needs no clc
        assert re.search(r'^    lda a:\.loword\(_items\),([xy])\n    adc a:\.loword\(_item_vel\),\1$', walk, re.M), walk

        # The bounded scan reads the group array by index and keeps no pointer in DP
        scan = body(assembly, 'hide_phase')
        assert re.search(r'^    lda a:\.loword\(_groups\),[xy]$', scan, re.M), scan
        assert '(__arith' not in scan and 'adc #.loword(_groups)' not in scan, scan

    print('lockstep loop checks passed')


if __name__ == '__main__':
    main()
