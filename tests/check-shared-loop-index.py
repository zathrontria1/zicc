"""Two named byte arrays walked by one counter up to a count held in memory.

One fixture runs in Mesen and as an MSVC host program, and every write must match a plain
reference, including repeated slots where the later entry wins. The strict IR backend must read
both arrays through one index register (sym,y) instead of stepping a pointer for each."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'shared-loop-index-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/shared_loop_index_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('shared_loop_index', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'shared_loop_index.s').read_text()

        # Both arrays are read by the one counter, and no pointer is built for either
        for name, arrays in (('restore', ('saved_slot', 'saved_y')), ('copy_bytes', ('copy_from', 'copy_to'))):
            loop = body(assembly, name)

            for array in arrays:
                assert re.search(r'^    (lda|sta) a:\.loword\(_' + array + r'\),([xy])$', loop, re.M), (array, loop)
                assert not re.search(r'#\.loword\(_' + array + r'\)', loop), (array, loop)

        scan = body(assembly, 'scan_words')
        assert re.search(r'ora f:_[a-z_]+__word_bits\+\$0010,x', scan), scan
        assert re.search(r'inx\n    inx\n    cpx #\$0010\n    bcc ', scan), scan
        assert scan.count('and #$00FF\n    dec a\n    dec a\n    cmp #$0009') == 2, scan

        clear = body(assembly, 'clear_slot')
        assert re.search(r'bit #\$0007\n    beq (\w+)\n    stx z:[^\n]+\n    and #\$000F\n'
                         r'(?:[^\n]*\n)*?    ldx z:[^\n]+\n\1 = \*', clear), clear

        pick = body(assembly, 'pick_available')
        assert 'eor #$FFFF' in pick.split('cmp #$0002', 1)[0], pick

    print('PASS: two arrays walked by one counter match a plain reference and share one index, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
