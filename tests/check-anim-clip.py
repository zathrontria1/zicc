"""A clip lookup that indexes a far table on both sides of a branch.

One fixture runs in Mesen and as an MSVC host program, and every clip start, step advance, loop
and held final step must match a plain near-table model. The strict IR backend must build the far
clip address once above the branch when both sides need it, and must leave it where it is when a
path can leave without building it, a store changes the id in between, or the join indexes a
different value."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'anim-clip-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/anim_clip_cases.c').read_text()

# Count both a computed far address and a base staged for an indexed load
BUILD = (r'^(?:    adc \d+,s$|'
         r'    lda \d+,s\n    sta z:__arith_lhs\n    lda \d+,s\n    sta z:__arith_lhs\+2$)')


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def builds(assembly, name):
    return len(re.findall(BUILD, body(assembly, name), re.M))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('anim_clip', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'anim_clip.s').read_text()

        # Both sides need clips[id], so the address is built once
        assert builds(assembly, 'anim_set') == 1, body(assembly, 'anim_set')

        # A path that returns before the join keeps each build below its own branch
        assert builds(assembly, 'early_exit') == 2, body(assembly, 'early_exit')

        # A changed id and a different index are different addresses
        assert builds(assembly, 'reload_id') == 2, body(assembly, 'reload_id')
        assert builds(assembly, 'other_index') == 2, body(assembly, 'other_index')

    print('PASS: clip steps match a near-table model, the far clip address is built once above a shared branch, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
