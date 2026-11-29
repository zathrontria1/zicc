"""Shared tests, fixed table scans and shared steps stay cheap.

One fixture runs in Mesen and as an MSVC host program. A mover like Dragon's
func_player_move() tests vel_y in a branch and in its result, a scan like
video_boss_prepare() checks twelve fixed slots of one table, and a pacing counter like
map_update_water_anim() wraps a new sum.

The strict IR backend must:
- Test vel_y again where the result needs it, instead of keeping a stored 0/1 flag
- Check the fixed slots two at a time with no entry check and no single step left over
- Wrap the counter from the new sum, without keeping the old value alive for a second add
- Still fold a step that cancels out, reusing the value it started from"""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'shared-steps-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/shared_steps_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('shared_steps', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'shared_steps.s').read_text()
        step = body(assembly, 'step')
        prepare = body(assembly, 'prepare')
        tick = body(assembly, 'tick')
        place = body(assembly, 'place')

        # No 0/1 flag is built for vel_y != 0, so 1 is only ever loaded to return it
        assert not re.search(r'^    lda #\$0000\n    bra ', step, re.M), step
        assert all(re.match(r'\s*ply\n\s*rts', rest) for rest in step.split('lda #$0001\n')[1:]), step

        # The scan starts straight in the pair loop, which ends exactly at slot 13
        assert re.match(r'\s*ldx #\.loword\(_frames\+\$0004\)\n[a-z_0-9]+ = \*\n', prepare), prepare
        assert prepare.count('cpx #.loword(_frames+$0034)') == 1, prepare
        assert 'sbc #' not in prepare and 'z:__arith' not in prepare, prepare
        assert prepare.count('adc #$0004') == 0, prepare

        # The wrap subtracts from the sum still in A, with the carry set by the test
        assert re.search(r'^    bcs [a-z_0-9]+\n', tick, re.M), tick
        assert re.search(r'^    sbc #\$000F$', tick, re.M), tick
        assert '#$FFFC' not in tick and 'txa' not in tick, tick

        # Adding the 16 back reuses x - cam, so the later block does no arithmetic
        assert 'adc' not in place, place

    print('shared steps checks passed')


if __name__ == '__main__':
    main()
