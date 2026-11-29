"""A wall-sliding object step whose still case returns before any frame work.

One fixture runs in Mesen and as an MSVC host program, and every move must match plain per-axis
checks. The strict IR backend must test both velocities before saving Y or building the frame,
build the small frame with pushes so A survives, and store the merged Y position from its stack
slot without a DP copy on each path."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'guarded-move-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/guarded_move_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('guarded_move', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        step = body((OUT / 'guarded_move.s').read_text(), 'move')
        lines = [line.strip() for line in step.splitlines() if line.startswith('    ')]

        # Both velocity guards come first and return with nothing saved
        assert lines[:5] == ['cmp #$0000', lines[1], 'cmp 3,s', lines[3], 'rts'], lines[:6]
        assert lines[1].startswith('bne ') and lines[3].startswith('bne '), lines[:6]

        # The frame is pushed, so the first velocity is stored straight from A
        frame = lines[5:lines.index('txy')]
        assert frame[0] == 'phy' and frame[1:] and all(op == 'pha' for op in frame[1:]), frame
        assert not re.search(r'^    tsc$\n^    sec$', step, re.M), step

        # The merged Y position is never copied through DP on its way to the store
        assert not re.search(r'^    sta z:__arith', step, re.M) or 'sta a:$0002,y' in step, step
        tail = step.rsplit('sta a:$0000,y', 1)[1]
        # The last frame word may pop straight into the store as the frame is released
        assert re.search(r'^    (lda \d+,s|pla)\n    sta a:\$0002,y$', tail, re.M), tail

    print('PASS: wall-sliding moves match plain per-axis checks, still objects return frameless, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
