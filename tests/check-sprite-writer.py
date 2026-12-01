"""A loop that appends through cursors kept in a static struct keeps the struct in registers.

One fixture runs in Mesen and as an MSVC host program. A sprite packer like Dragon's
obj_draw_objects() walks an order list of byte offsets into a named object array and appends
each visible section through a static writer struct, then a second loop carries on from where
the first stopped. Its OAM output must match a plain index version for several pools, and a
plain walk over the same objects must match a plain sum.

The strict IR backend must keep the writer's fields out of memory inside both loops, writing
them back only after each loop, keep the order cursor in Y and the output cursor in one place,
and read the size bits straight into the OR that packs them. Object fields read by plain offset
need no guarded copy of the loop body."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'sprite-writer-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/sprite_writer_cases.c').read_text()


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('sprite_writer', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'sprite_writer.s').read_text()
        pack = body(assembly, 'pack_sprites')
        lines = [line for line in pack.splitlines() if not line.startswith(';')]
        loops = [i for i, line in enumerate(lines) if re.match(r'^__cg_\S+ = \*$', line)]
        first, last = loops[0], max(i for i, line in enumerate(lines) if re.match(r'^    (?:bra|jmp|bne|bcc|bcs|beq) ', line))
        inside = '\n'.join(lines[first:last + 1])

        # Writer fields are read before the loops and written after them, never inside. A
        # write-back block between the two loops may store them, but never reload them
        assert not re.search(r'^    (?:lda|ldx|ldy|inc|adc|ora) a:\.loword\(__sprite_writer__writer', inside, re.M), inside
        assert pack.count('sta a:.loword(__sprite_writer__writer)') + pack.count('stx a:.loword(__sprite_writer__writer)') + \
            pack.count('sty a:.loword(__sprite_writer__writer)') <= 3, pack

        # The size bits are read where they are packed, not parked in scratch first
        assert re.search(r'^    ora a:\.loword\(objects\+\$[0-9A-F]+\),x$', pack, re.M), pack

        # The order list walk keeps its cursor in Y, so each object's offset loads straight into X
        assert re.search(r'^    ldx a:\$0000,y$', pack, re.M), pack

        # The output cursor keeps one home, with no copy on the path that skips the sprite
        assert not re.search(r'^    lda z:(\S+)\n    sta z:(?!\1$)\S+\n    (?:bra|jmp) ', pack, re.M), pack

        # A plain field walk needs no guarded copy of its body either
        visible = body(assembly, 'sum_visible')
        assert not re.search(r'^    cp[xy] #\$[0-9A-F]{4}\n    bcc', visible, re.M), visible
        assert re.search(r'^    lda a:\.loword\(objects\+\$[0-9A-F]+\),x$', visible, re.M), visible

    print('sprite writer checks passed')


if __name__ == '__main__':
    main()
