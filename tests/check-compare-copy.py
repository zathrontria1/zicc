"""A compare takes a global straight from memory even when the global is used again later.

One fixture runs in Mesen and as an MSVC host program: a camera clamp and a pointer walk must
match a plain version. The strict IR backend must compare against the global with cpx or cmp
and read it again in the later block instead of parking it in DP, while a store or a call
between the compare and the later use keeps the old value."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'compare-copy-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/compare_copy_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('compare_copy', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'compare_copy.s').read_text()

        # The clamp compares and reloads each limit from memory, with nothing parked in DP
        clamp = body(assembly, 'clamp_camera')
        assert 'z:__arith' not in clamp, clamp

        for axis, reg in (('x', 'x'), ('y', 'y')):
            assert f'    cp{reg} a:.loword(_cam_max_{axis})\n' in clamp, clamp
            assert f'    ld{reg} a:.loword(_cam_max_{axis})\n' in clamp, clamp

        # The loop compares against the end pointer, and the exit reads it again for its sum
        walk = body(assembly, 'fill_words')
        assert 'z:__arith' not in walk, walk
        assert '    cpx a:.loword(_walk_end)\n' in walk, walk
        assert re.search(r'^    adc a:\.loword\(_walk_end\)$', walk, re.M), walk

        # A store or a call before the later use keeps the value read for the compare
        for name, limit in (('store_between', 'guard_limit'), ('call_between', 'call_limit')):
            kept = body(assembly, name)
            assert kept.count('lda a:.loword(_' + limit + ')') == 1, kept
            assert 'sta z:__arith_lhs' in kept and 'lda z:__arith_lhs' in kept, kept

    print('PASS: compares take their global from memory, later uses reread it, stores and calls keep the old value, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
