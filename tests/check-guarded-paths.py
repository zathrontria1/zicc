"""Guarded paths keep their common case short.

One fixture runs in Mesen and as an MSVC host program. Its functions follow Dragon's losers
after the post-audit pass: saturating adds, sentinel guards, counted resets, far spawn records,
byte lookups, bounded counters, dirty range commits and frames built with pushes.

The strict IR backend must:
- Branch on the add's own carry when a sum is compared with one of its addends
- Test the $FFFF sentinel with inc a and let the guarded arm fall through to a shared rts
- Clear carry once before a loop that steps a pointer exactly onto its end, exiting on bcc
- Stage a far stack argument once while later reads reuse it
- Test a byte in word mode with and #$00FF, and not mask it again after the branch
- Step a bounded counter in memory while X keeps the old count
- Lay out the larger arm of a diamond first, so the small arm only takes a branch
- Build a frame with pushes that already leave A and X in their slots
- Set constant bits with ora while the value is in A, without parking it in direct page"""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'guarded-paths-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/guarded_paths_cases.c').read_text()

# An extern callee keeps the arguments live across real calls, so the frame needs four words
FRAME_SOURCE = '''int blocked(int x, int y, int fall);

int keep_args(int x, int y, int velocity, int other)
{
    int a = x + velocity;
    int b = y - other;
    int r = blocked(a, b, 0);

    r += blocked(b, a, 0);
    return r + x + y + a + b;
}

struct point {
    int x;
    int y;
};

void move_point(struct point *o, int vx, int vy)
{
    int nx = o->x + vx;
    int ny;

    if (vx != 0 && blocked(nx, o->y, 0)) {
        nx = o->x;
    }

    ny = o->y + vy;

    if (vy != 0 && blocked(nx, ny, 0)) {
        ny = o->y;
    }

    o->x = nx;
    o->y = ny;
}
'''


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('guarded_paths', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'guarded_paths.s').read_text()
        pending_add = body(assembly, 'pending_add')
        release_cell = body(assembly, 'release_cell')
        reset_sprites = body(assembly, 'reset_sprites')
        place = body(assembly, 'place')
        steps_left = body(assembly, 'steps_left')
        add_shot = body(assembly, 'add_shot')
        commit = body(assembly, 'commit')
        draw_digits = body(assembly, 'draw_digits')
        sprite = body(assembly, 'set_guarded_sprite')
        bounds = body(assembly, 'record_point_bounds')

        # The add's carry answers sum < n, so n is neither saved nor compared
        assert re.search(r'^    adc a:\.loword\(pending\)\n    tax\n    bcc ', pending_add, re.M), pending_add
        assert 'cpx' not in pending_add and 'stx z:' not in pending_add, pending_add

        # The sentinel test steps the dead A, and the release falls through to the shared rts
        assert re.search(r'^    tax\n    inc a\n    beq (\w+)\n', release_cell, re.M), release_cell
        assert len(re.findall(r'^    rts$', release_cell, re.M)) == 1, release_cell

        # Carry is cleared once before the loop, which steps an offset off the table and exits on bcc
        assert re.search(r'^    ldx #\$0000\n    clc\n', reset_sprites, re.M), reset_sprites
        assert reset_sprites.count('clc') == 1 and re.search(r'^    bcc ', reset_sprites, re.M), reset_sprites

        # The far spawn record is staged once for both reads
        assert place.count('lda 5,s') == 1 and place.count('lda 7,s') == 1, place

        # The byte is tested in word mode and arrives masked after the branch
        assert re.search(r'^    lda a:\$0000,x\n    and #\$00FF\n    cmp #\$0002$', steps_left, re.M), steps_left
        assert 'sep' not in steps_left and steps_left.count('and #$00FF') == 1, steps_left

        # The bounded counter steps in memory while X keeps the old count
        assert re.search(r'^    bcs \w+\n[^\n]*\n    inc a:\.loword\(shot_count\)\n    txa$', add_shot, re.M), add_shot
        assert 'inc a\n' not in add_shot, add_shot

        # The large dirty arm comes first, and the small arm only takes the branch
        assert commit.index('lda #$0380') < commit.index('stz a:.loword(upload_on)'), commit
        assert re.search(r'^    cmp a:\.loword\(dirty_end\)\n    bcs ', commit, re.M), commit

        # Each digit gets its bits in A and goes straight to its cell
        assert draw_digits.count('ora #$2000') == 4 and 'tsb' not in draw_digits, draw_digits
        assert not re.search(r'^    ora #\$2000\n    sta z:', draw_digits, re.M), draw_digits

        # Both guards branch to the hidden sprite and the visible path reuses its biased Y
        assert re.search(r'cmp #\$011F\n    bcs (\w+)\n    lda 3,s\n    adc #\$0020\n'
                         r'    cmp #\$0100\n    bcs \1\n', sprite), sprite
        assert re.search(r'sep #\$20\n\.a8\n    sbc #\$1F\n    xba\n', sprite), sprite

        # Both bounds compare the second coordinate without putting it in scratch, from A or from Y
        assert re.search(r'(?:lda a:\$0002,x\n    cmp|ldy a:\$0002,x\n    cpy) z:[^\n]+\n    bcs (\w+)\n'
                         r'    st[ay] z:[^\n]+\n\1 = \*\n    (?:cmp|cpy) z:[^\n]+\n    bcc ', bounds), bounds

        # The pushes leave A and X in their frame slots, with no stores after them
        frame_c = OUT / 'frame_pushes.c'
        frame_s = OUT / 'frame_pushes.s'
        frame_c.write_text(FRAME_SOURCE)
        support.run([ROOT / 'build/zicc.exe', frame_c, '-o', frame_s])
        keep_args = body(frame_s.read_text(), 'keep_args')
        assert re.match(r'    phy\n    pha\n    phx\n    pha\n    pha\n', keep_args), keep_args
        setup = keep_args.split('pea', 1)[0]
        assert 'txa' not in setup and 'sta 5,s' not in setup and 'sta 7,s' not in setup, keep_args

        # The new coordinates pop off the frame as they are stored, so no release is left
        move_point = body(frame_s.read_text(), 'move_point')
        assert re.search(r'^    pla\n    sta a:\$0000,y\n    pla\n    sta a:\$0002,y\n', move_point, re.M), move_point
        assert 'tcs' not in move_point.rsplit('jsr', 1)[1], move_point

    print('guarded paths checks passed')


if __name__ == '__main__':
    main()
