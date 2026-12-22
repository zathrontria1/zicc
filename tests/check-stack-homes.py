"""Values that need no copy are used where they already are.

One fixture runs in Mesen and as an MSVC host program and both must arrive at the same number.
Stack arguments read once or twice stay in their incoming slot, while a loop still copies its mask
to direct page. A value kept on the stack across calls is not loaded and stored back on a path
that leaves it alone. An equality flag that only steers branches is kept as the difference of the
two words, so nothing builds a 0/1, but a flag that is also returned stays 0 or 1."""
import importlib.util
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'stack-homes-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = '#define EXPECTED_MIX 0x126Fu\n' + (ROOT / 'tests/stack_home_cases.c').read_text()
HELPER = '''#include <stdint.h>

uint16_t history;

uint16_t remember(uint16_t value)
{
    history = (uint16_t)(history * 3u + value);

    return (uint16_t)(value ^ history);
}
'''


def body(assembly, name):
    return assembly.split('\n' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def check_assembly(assembly):
    # Neither the lower limit nor the upper one is copied from the stack to direct page
    arguments = body(assembly, 'few_reads')
    assert not re.search(r'lda \d+,s\n    sta z:', arguments), arguments
    assert re.search(r'^    cmp 5,s$', arguments, re.M), arguments

    # The mask is read from the stack once, before the loop
    loop = body(assembly, 'loop_reads')
    assert re.search(r'lda 7,s\n    sta z:', loop) and loop.count('7,s') == 1, loop

    # The best value is changed in its stack home, with no copy in X that later goes back
    kept = body(assembly, 'kept_across_calls')
    assert not re.search(r'lda 1,s\n    tax', kept) and '    bra ' not in kept, kept

    # The difference goes straight to its home and no 0/1 is built from it
    for name in ('differ_twice', 'equal_twice'):
        flag = body(assembly, name)
        assert re.search(r'eor \d,s\n    (sta|tax|tay)', flag), flag
        assert 'lda #$0001' not in flag and 'ldx #$0001' not in flag, flag


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    helper = OUT / 'helper.c'
    helper.write_text(HELPER)
    support.run([ROOT / 'build/zicc.exe', helper, '-o', OUT / 'helper.s'])
    support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-o', OUT / 'helper.o', OUT / 'helper.s'])
    extra = [OUT / 'helper.o'] + [ROOT / 'build' / (name + '.o') for name in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('stack_homes', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT) + os.sep, '/Fe' + str(exe), cfile, helper])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        check_assembly((OUT / 'stack_homes.s').read_text())

    print('PASS: stack values are read in place, loops still copy, shared flags stay as differences, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
