"""Check shared shift data, indexed word accesses and backwards far scans."""
import importlib.util
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'indexed-words'
spec = importlib.util.spec_from_file_location('support', Path(__file__).with_name('check-compiler.py'))
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

SOURCE = """
__noinline unsigned bit_a(unsigned n)
{
    return 1u << (n & 15);
}

__noinline unsigned bit_b(unsigned n)
{
    return 1u << (n & 15);
}

unsigned bins[32];

__noinline unsigned read31(unsigned y)
{
    return bins[(y >> 9) & 31];
}

__noinline void write31(unsigned y)
{
    bins[(y >> 9) & 31] = 73;
}

__noinline unsigned read15(unsigned y)
{
    return bins[(y >> 9) & 15];
}

__noinline void write15(unsigned y)
{
    bins[(y >> 9) & 15] = 73;
}

extern const unsigned tiles[256];
unsigned dst[128];

__noinline void columns(unsigned n, unsigned i)
{
    dst[n] = tiles[i + 4];
    dst[n + 1] = tiles[i + 6];
    dst[n + 32] = tiles[i + 5];
    dst[n + 33] = tiles[i + 7];
}

__noinline void eight(unsigned n, unsigned i)
{
    dst[n] = tiles[i + 4];
    dst[n + 1] = tiles[i + 6];
    dst[n + 32] = tiles[i + 5];
    dst[n + 33] = tiles[i + 7];
    dst[n + 2] = tiles[i + 8];
    dst[n + 3] = tiles[i + 10];
    dst[n + 34] = tiles[i + 9];
    dst[n + 35] = tiles[i + 11];
}

__noinline unsigned frame(const unsigned * __far table, unsigned id)
{
    return table[id];
}

unsigned fly(void)
{
    return frame(tiles, 3);
}

unsigned allow_inline(const unsigned * __far table, unsigned id)
{
    return table[id];
}

unsigned folded(void)
{
    return allow_inline(tiles, 3);
}

unsigned pick(const unsigned * __far table, unsigned id)
{
    switch (id) {
    case 0: return table[21];
    case 1: return table[42];
    case 2: return table[17];
    case 3: return table[3];
    case 4: return table[54];
    case 5: return table[35];
    case 6: return table[16];
    case 7: return table[47];
    default: return 0;
    }
}

unsigned fixed_frame(void)
{
    return pick(tiles, 3);
}

typedef struct {
    unsigned char x, y, pad[18];
} slope_t;

const slope_t * __far slopes;

__noinline const slope_t * __far at_word(unsigned i)
{
    return slopes + i;
}

__noinline const slope_t * __far at_long(long i)
{
    return slopes + i;
}

__noinline const slope_t * __far find_slope(unsigned end, unsigned x)
{
    while (end) {
        const slope_t * __far p = &slopes[--end];

        if (p->x == x) {
            return p;
        }
    }

    return 0;
}

__noinline const slope_t * __far changing_base(unsigned end, const slope_t * __far replacement)
{
    while (end) {
        const slope_t * __far p = &slopes[--end];

        if (p->x == 7) {
            return p;
        }

        slopes = replacement;
    }

    return 0;
}

int main(void)
{
    unsigned n, i, bit = 1;
    slope_t * __far data = (slope_t * __far)0x7efff8UL;

    for (i = 0; i < 16; ++i) {
        if (bit_a(i) != bit || bit_b(i + 16) != bit || frame(tiles, i) != i + 1) {
            return 1;
        }

        bit += bit;
    }

    eight(92, 244);

    if (fixed_frame() != 4 || pick(tiles, dst[92] - 245) != 55 || pick(tiles, dst[92])) {
        return 8;
    }

    if (dst[92] != 249 || dst[127] != 256 || fly() != 4 || folded() != 4) {
        return 6;
    }

    for (i = 0; i < 128; ++i) {
        dst[i] = 0;
    }

    for (n = 0; n <= 94; ++n) {
        for (i = 0; i <= 248; ++i) {
            columns(n, i);

            if (dst[n] != i + 5 || dst[n + 1] != i + 7 ||
                dst[n + 32] != i + 6 || dst[n + 33] != i + 8 ||
                dst[n + 2] || dst[n + 31] || (n && dst[n - 1]) ||
                (n < 94 && dst[n + 34])) {
                return 2;
            }

            dst[n] = dst[n + 1] = dst[n + 32] = dst[n + 33] = 0;
        }
    }

    columns(0, 65532u);

    if (dst[0] != 1 || dst[1] != 3 || dst[32] != 2 || dst[33] != 4) {
        return 3;
    }

    slopes = data;
    data[0].x = 7;
    data[1].x = 11;
    data[2].x = 11;

    if (find_slope(0, 7) || find_slope(1, 7) != data || find_slope(3, 7) != data ||
        find_slope(3, 11) != data + 2 || find_slope(3, 99) || find_slope(3, 263)) {
        return 4;
    }

    slopes = data + 1;

    if (changing_base(2, data) != data) {
        return 7;
    }

    // 3481 records at 20 bytes put the first probe 69620 bytes past the base
    slopes = (const slope_t * __far)0x7e8000UL;
    *(volatile unsigned char * __far)0x7f8ff4UL = 42;

    if (find_slope(3482, 42) != (const slope_t * __far)0x7f8ff4UL) {
        return 5;
    }

    // Exercise the carry in 4x + x, signed offsets, and a nonzero upper input word
    if ((unsigned long)at_word(15000) != 0x8313e0UL ||
        (unsigned long)at_word(65535u) != 0x927fecUL ||
        (unsigned long)at_long(-2L) != 0x7e7fd8UL ||
        (unsigned long)at_long(65537L) != 0x928014UL) {
        return 9;
    }

    return 0;
}
"""


def body(asm, name):
    return asm.split(f'\n{name}:\n', 1)[1].split(f'__size_{name} ', 1)[0]


def check_offsets(asm):
    for mask in (15, 31):
        for prefix, op in [('read', 'lda'), ('write', 'sta')]:
            code = body(asm, f'{prefix}{mask}')
            match = re.search(r'txa\s+xba\s+and #\$([0-9A-F]+)\s+tax', code)

            assert match and f'{op} a:.loword(bins),x' in code, code
            bits = int(match[1], 16)

            for y in range(65536):
                swapped = (y >> 8) | ((y & 255) << 8)

                assert swapped & bits == ((y >> 9) & mask) * 2


def check_copies(code, count):
    assert code.count('asl a') == 2 and 'phy' in code and 'ply' in code, code
    pairs = re.findall(r'lda f:tiles[^\n]*,x\s+sta a:\.loword\(dst[^\n]*,y', code)

    assert len(pairs) == count, code


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT
    # Keep the ROM array external so the inline control still has to issue a relocated load
    tiles = OUT / 'tiles.s'
    values = ','.join(map(str, range(1, 257)))

    tiles.write_text(f'.segment "RODATA"\n.export tiles\ntiles: .word {values}\n')
    support.run([support.CC65 / 'ca65.exe', '-o', tiles.with_suffix('.o'), tiles])
    path, rom, labels = support.compile_case(
        'indexed_words', SOURCE, extra_objects=[ROOT / 'build/arithmetic.o', tiles.with_suffix('.o')],
        flags=['-O3', '--ir-verify'])
    asm = path.with_suffix('.s').read_text()
    tables = re.findall(r'^(__shift_\w+):$', asm, re.M)

    assert len(tables) == 1, tables

    for name in ('bit_a', 'bit_b'):
        assert f'lda f:{tables[0]},x' in body(asm, name)

    check_offsets(asm)
    check_copies(body(asm, 'columns'), 4)
    check_copies(body(asm, 'eight'), 8)
    assert 'jsr .loword(frame)' in body(asm, 'fly'), body(asm, 'fly')
    assert 'lda f:tiles+$0006' in body(asm, 'folded'), body(asm, 'folded')
    assert 'lda f:tiles+$0006' in body(asm, 'fixed_frame'), body(asm, 'fixed_frame')
    loop = body(asm, 'find_slope')

    assert '__mul32' not in loop and 'sbc #$0014' in loop, loop
    assert loop.count('ldx #$0000') == 1 and 'adc a:.loword(slopes)' in loop, loop
    assert '__mul32' not in body(asm, 'at_long')

    support.emulate(rom, labels, 0)
    print('Indexed word checks passed')


if __name__ == '__main__':
    main()
