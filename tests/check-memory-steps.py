"""Counters step in memory and back to back stack releases merge.

One fixture runs in Mesen and as an MSVC host program. Spawn counters like Dragon's
item_spawn() and explosion_spawn() read the old count and step the global, and a call with
stack arguments right before return frees its arguments and then the frame.

The strict IR backend must:
- Read the old word count straight into X and step the global in place, with no scratch copy
- Step a byte global in place while A keeps its old value for the mask
- Keep the scratch copy when the old value is read again, but still step the global in place,
  also when the copy is read back into X
- Free the call arguments and the frame with a single stack adjust"""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'memory-steps-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/memory_steps_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('memory_steps', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'memory_steps.s').read_text()
        add_slot = body(assembly, 'add_slot')
        mark_group = body(assembly, 'mark_group')
        add_sprite = body(assembly, 'add_sprite')
        log_pair = body(assembly, 'log_pair')
        run = body(assembly, 'run')

        # The old count goes straight to X and the global steps in place
        assert re.search(r'^    ldx a:\.loword\(_count\)\n    inc a:\.loword\(_count\)$', add_slot, re.M), add_slot
        assert 'inc a\n' not in add_slot, add_slot

        # The byte toggle keeps its old value in A for the mask
        assert re.search(r'^    lda a:\.loword\(_group\)\n    inc a:\.loword\(_group\)\n    and #\$01$',
                         mark_group, re.M), mark_group

        # The old sprite count is read twice, so its copy stays while the global steps in place
        assert re.search(r'^    sta z:__arith_lhs\+2\n    inc a:\.loword\(_sprite_count\)$', add_sprite, re.M), add_sprite
        assert 'inc a\n' not in add_sprite, add_sprite

        # The copy is read back into X and again later, while the global steps in place
        assert re.search(r'^    sta z:__arith_lhs\n    inc a:\.loword\(_log_count\)\n    ldx z:__arith_lhs$',
                         log_pair, re.M), log_pair
        assert 'inc a\n' not in log_pair, log_pair

        # One stack adjust frees both the arguments and the frame
        assert len(re.findall(r'^    tcs$', run, re.M)) == 2, run
        assert re.search(r'^    adc #\$0010\n    tcs\n    rts$', run, re.M), run

    print('memory steps checks passed')


if __name__ == '__main__':
    main()
