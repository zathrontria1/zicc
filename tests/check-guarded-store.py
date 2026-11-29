"""Verify a guarded global store and a shift loop with its result kept in A."""
import importlib.util
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'guarded-store-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    source = (ROOT / 'tests/guarded_store_cases.c').read_text()
    objects = [ROOT / 'build' / (name + '.o') for name in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('guarded_store', source, extra_objects=objects)
    support.emulate(rom, labels, 0)

    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'guarded_store.s').read_text()
        finish = assembly.split('_finish_slots:\n', 1)[1].split('__size_finish_slots', 1)[0]

        # The guard before the shift loop can skip it without saving Y
        assert '    phy\n' not in finish and '    ply\n' not in finish, finish
        assert re.search(r'^(\w+) = \*\n    lsr a\n    lsr a\n    inx\n    cpx #\$0004\n    bne \1$', finish, re.M), finish

        # The same-end path can skip both the scratch word and the global write
        guard = re.search(r'    cmp a:\.loword\(_\w*saved_end\)\n    beq (\w+)\n    bcs (\w+)\n'
                          r'    sta z:__arith_lhs', finish)
        assert guard, finish
        assert f'{guard[1]} = *\n    rts\n' in finish, finish
        assert re.search(rf'^{guard[2]} = \*\n    sta a:\.loword\(_\w*saved_end\)', finish, re.M), finish

    print('guarded store and accumulator loop checks passed')


if __name__ == '__main__':
    main()
