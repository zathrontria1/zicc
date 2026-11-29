"""A word ring that a loop reads and writes a few entries per call, as a breadth-first flood does.

One fixture runs in Mesen and as an MSVC host program, and each flood must match a
plain single-pass flood. The ring starts near its end so both positions wrap during
a flood, which runs both the fast copy of the loop and the guarded original. The
strict IR backend must also read the ring through a cursor in X in the fast copy."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'ring-queue-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/ring_queue_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('ring_queue', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        step = body((OUT / 'ring_queue.s').read_text(), 'flood_step')
        # The fast copy pops through X and stops when the read cursor meets the write cursor
        assert re.search(r'^    lda a:\$0000,x\n(?:    .*\n){0,2}    inx\n    inx$', step, re.M), step
        assert re.search(r'^    cpx z:', step, re.M), step

    print('PASS: ring floods match a plain flood across wraps, fast copy pops through X, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
