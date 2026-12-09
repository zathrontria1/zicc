"""A hit test that returns its flag after maybe using up a hit point.

One fixture runs in Mesen and as an MSVC host program, and every hit, miss and hit point must
match a plain box check. The strict IR backend must send the paths that already proved the flag
to their own return of 1, so the flag never goes through DP, move the first word argument into X
as soon as it is computed, and compute the accumulator argument after the stack pushes instead
of parking it in DP. A pointer walk whose hit path calls out keeps its cursor in X and saves it
only around that call, and a two-sided range test builds the y side only after x passes."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'hit-flag-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/hit_flag_cases.c').read_text()


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('hit_flag', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'hit_flag.s').read_text()
        test = body(assembly, 'hit_by_shot')

        # Nothing is parked in DP: not the flag, the left edge or the top edge
        assert not re.search(r'^    (sta|stx|ldx|lda) z:__arith', test, re.M), test

        # The left edge goes straight to X, and the top edge is computed after the pushes
        assert re.search(r'^    adc a:\$0000,y\n    tax$', test, re.M), test
        assert re.search(r'^    pha\n    lda \d+,s\n    clc\n    adc a:\$0002,y\n    jsr ', test, re.M), test

        # A miss returns the flag already in A, a hit returns 1 on its own path
        assert re.search(r'^    tax\n    beq (\S+)$', test, re.M), test
        assert re.search(r'^    lda #\$0001\n    ply\n    rts$', test, re.M), test
        assert re.search(r'^__cg_\S+ = \*\n    ply\n    rts\n$', test, re.M), test

        # The walk keeps its cursor in X and saves it only around the call on the hit path
        walk = body(assembly, 'any_shot_hits')
        assert 'phy' not in walk and 'lda a:$0000,x' in walk, walk
        assert re.search(r'^    stx z:(\S+)\n    jsr \.loword\(spend_shot\)\n    ldx z:\1$', walk, re.M), walk

        # A box that misses on x never builds the y side
        bounds = body(assembly, 'in_shot_range')
        x_side = bounds.split(' = *\n', 1)[0]
        assert 'shot_range+$0006' not in x_side and 'lda 5,s' not in x_side, bounds

        # The forward scan checks four 4-byte records before stepping, with a scalar remainder
        assert 'sbc #$000C' in walk and 'adc #$000F' in walk, walk
        assert all('lda a:$%04X,x' % offset in walk for offset in range(0, 16, 2)), walk

        # The successful bound test forwards the original stack arguments by jumping
        wrapper = body(assembly, 'bounded_shot_test')
        assert re.search(r'^    jmp \.loword\(any_shot_hits\)$', wrapper, re.M), wrapper
        assert '    pha' not in wrapper and '    plx' not in wrapper, wrapper

        # Both sums use their saved addends in A and read the other input through ADC
        assert re.search(r'^    adc a:\.loword\(shot_range\+\$0004\)$', wrapper, re.M), wrapper
        assert re.search(r'^    adc a:\.loword\(shot_range\+\$0006\)$', wrapper, re.M), wrapper

        # Four positions are written with one offset advance and one countdown, each off the table symbol
        fill = body(assembly, 'hide_sprite_positions')
        assert '    ldy #$0008\n' in fill and '    adc #$0010\n' in fill, fill
        assert all('    sta a:.loword(sprite_words+$%04X),x\n' % offset in fill for offset in (4, 8, 12, 16)), fill

        # The two ROM words use the same scaled index
        direction = body(assembly, 'read_direction_pair')
        assert re.search(
            r'^    lda f:direction_words\+\$0002,x\n    sta z:\S+\n    lda f:direction_words,x$',
            direction, re.M), direction

    print('PASS: hit tests and hit points match a plain box check, the flag stays out of DP, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
