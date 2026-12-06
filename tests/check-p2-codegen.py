"""Exercise guarded indexed counters and page comparisons on the 65816."""

import importlib.util
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'p2-codegen-check'
spec = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

SOURCE = r'''
#include <stdint.h>

unsigned life[8], positions[16];
volatile unsigned expired, input;

__noinline unsigned page_equal(unsigned x, unsigned y)
{
    return ((unsigned)(x + 0x100) >> 8) == ((unsigned)(y + 0x100) >> 8);
}

__noinline unsigned page_different(unsigned x, unsigned y)
{
    return ((unsigned)(x - 0x100) >> 8) != ((unsigned)(y - 0x100) >> 8);
}

__noinline unsigned unaligned(unsigned x, unsigned y)
{
    return ((unsigned)(x + 0x101) >> 8) == ((unsigned)(y + 0x101) >> 8);
}

__noinline unsigned ordered(unsigned x, unsigned y)
{
    return ((unsigned)(x + 0x100) >> 8) < ((unsigned)(y + 0x100) >> 8);
}

__noinline void tick(unsigned index, unsigned hit)
{
    index &= 7;

    if (--life[index] == 0) {
        ++expired;
        return;
    }

    if (hit) {
        life[index] >>= 1;

        if (life[index] == 0) {
            life[index] = 1;
        }
    }
}

__noinline unsigned alias_snapshot(unsigned index, unsigned *alias)
{
    unsigned next = --life[index];

    if (input) {
        *alias = 9;
        return next >> 1;
    }

    return next;
}

__noinline unsigned save_positions(unsigned offset, unsigned x, unsigned y)
{
    unsigned *p = (unsigned *)((unsigned char *)positions + offset);

    p[0] = x;
    p[1] = y;
    return (x >> 4) + (y >> 4);
}

__noinline void stride_four(unsigned end)
{
    unsigned offset;

    for (offset = 0; offset < end; offset += 4) {
        unsigned *p = (unsigned *)((unsigned char *)positions + offset);

        p[0] ^= 7;
    }
}

int main(void)
{
    unsigned page, low, x, y, i;

    input = 0;

    for (page = 0; page < 256; ++page) {
        for (low = 0; low < 4; ++low) {
            x = (page << 8) | (low == 0 ? 0 : low == 1 ? 1 : low == 2 ? 254 : 255);
            y = x + input;

            if (!page_equal(x, y) || page_different(x, y)) return 1;

            y = x + 1;

            if (page_equal(x, y) != ((x >> 8) == (y >> 8)) ||
                page_different(x, y) != ((x >> 8) != (y >> 8))) return 2;
        }
    }

    if (unaligned(0x00fe, 0x00ff) || !unaligned(0xff00, 0xff01)) return 3;
    if (ordered(0xfe00, 0xff00) || !ordered(0xff00, 0xfe00)) return 4;

    for (i = 0; i < 8; ++i) {
        life[i] = 3;
    }

    tick(input, 0);
    if (life[0] != 2 || expired) return 5;
    tick(input, 1);
    if (life[0] != 1 || expired) return 6;
    tick(input, 0);
    if (life[0] || expired != 1) return 7;
    tick(input, 1);
    if (life[0] != 32767 || expired != 1) return 8;
    life[2] = 65535;
    tick(2, 1);
    if (life[2] != 32767 || life[1] != 3 || life[3] != 3) return 9;
    life[2] = 2;
    tick(2, 1);
    if (life[2] != 1) return 10;
    input = 1;
    life[2] = 17;
    if (alias_snapshot(2, life + 2) != 8 || life[2] != 9) return 11;
    if (save_positions(4, 0x1234, 0xabcd) != 0x0bdf ||
        positions[2] != 0x1234 || positions[3] != 0xabcd) return 12;

    for (i = 0; i < 16; ++i) {
        positions[i] = i;
    }

    stride_four(0);
    if (positions[0] != 0) return 13;
    stride_four(24);

    for (i = 0; i < 16; ++i) {
        unsigned expected = i < 12 && !(i & 1) ? i ^ 7 : i;

        if (positions[i] != expected) return 14;
    }

    return 0;
}
'''


def body(assembly, name):
    return assembly.split(f'\n{name}:\n', 1)[1].split(f'__size_{name}', 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT

    for level in ('-O0', '-O3', '-O4'):
        name = f'p2_{level[1:]}'
        _, rom, labels = support.compile_case(name, SOURCE, flags=(level, '--ir-verify'))
        support.emulate(rom, labels, 0)

        if level == '-O3':
            assembly = rom.with_suffix('.s').read_text()
            text = body(assembly, 'tick')
            assert re.search(r'dec a:(?:\.loword\(life\)|\$0000),x', text), text

            for function in ('page_equal', 'page_different'):
                text = body(assembly, function)
                assert 'adc ' not in text and 'sbc ' not in text, text

            text = body(assembly, 'stride_four')
            assert 'inx\n    inx\n    inx\n    inx' in text or 'iny\n    iny\n    iny\n    iny' in text, text

    print('PASS guarded counters, alias snapshots, page wrap, ordered fallbacks and stride-four loops (O0/O3/O4)')


if __name__ == '__main__':
    main()
