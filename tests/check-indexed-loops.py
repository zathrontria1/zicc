"""Check paired bit lookups, indexed copies and guarded far scans."""
import importlib.util
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'indexed-loops'
spec = importlib.util.spec_from_file_location('support', Path(__file__).with_name('check-compiler.py'))
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

KERNELS = """
extern const unsigned columns[16];
extern unsigned bins[32];

typedef struct {
    unsigned x, y;
} shot_t;

extern shot_t shots[33];
extern shot_t *end;

void mark_named(void)
{
    for (shot_t *f = shots; f != end; f++) {
        unsigned row = (f->y >> 9) & 31;
        unsigned col = (f->x >> 9) & 15;

        bins[row] |= columns[col];
    }
}

void mark_direct(void)
{
    for (shot_t *f = shots; f != end; f++) {
        bins[(f->y >> 9) & 31] |= columns[(f->x >> 9) & 15];
    }
}

extern const unsigned offsets[8];
extern unsigned char reachable[64];

void mark_alias(unsigned char *change)
{
    for (shot_t *f = shots; f != end; f++) {
        unsigned row = (f->y >> 9) & 31;
        unsigned col = (f->x >> 9) & 15;

        *change = 0;
        bins[row] |= columns[col];
    }
}

void mark_volatile(void)
{
    for (volatile shot_t *f = shots; f != end; f++) {
        unsigned row = (f->y >> 9) & 31;
        unsigned col = (f->x >> 9) & 15;

        bins[row] |= columns[col];
    }
}

unsigned guarded_spots(unsigned center, unsigned first)
{
    unsigned mask = 0;

    for (unsigned slot = first; slot < 8; slot++) {
        unsigned d = offsets[slot];

        if (reachable[center + d]) {
            mask |= 1u << slot;
        }

        if (reachable[center - d]) {
            mask |= 1u << (slot | 8);
        }
    }

    return mask;
}

void mark(unsigned x, unsigned y)
{
    bins[(y >> 9) & 31] |= columns[(x >> 9) & 15];
}

extern const unsigned char tiles[512];
extern unsigned dst[129];
extern unsigned grid[16];

void copy_columns(unsigned n, unsigned count)
{
    for (unsigned i = 0; i < count; i++) {
        unsigned j = grid[i] << 4;

        dst[n] = *(const unsigned * __far)(tiles + 8 + j);
        dst[n + 1] = *(const unsigned * __far)(tiles + 12 + j);
        dst[n + 32] = *(const unsigned * __far)(tiles + 10 + j);
        dst[n + 33] = *(const unsigned * __far)(tiles + 14 + j);

        n = (n + 2) & 31;
    }
}

void copy_eight(unsigned n, unsigned count)
{
    for (unsigned i = 0; i < count; i++) {
        unsigned j = grid[i] << 4;

        dst[n] = *(const unsigned * __far)(tiles + 8 + j);
        dst[n + 1] = *(const unsigned * __far)(tiles + 12 + j);
        dst[n + 32] = *(const unsigned * __far)(tiles + 10 + j);
        dst[n + 33] = *(const unsigned * __far)(tiles + 14 + j);
        dst[n + 64] = *(const unsigned * __far)(tiles + j);
        dst[n + 65] = *(const unsigned * __far)(tiles + 4 + j);
        dst[n + 96] = *(const unsigned * __far)(tiles + 2 + j);
        dst[n + 97] = *(const unsigned * __far)(tiles + 6 + j);

        n = (n + 2) & 31;
    }
}

unsigned spots(unsigned mask, unsigned slot)
{
    slot &= 7;
    mask |= 1u << slot;
    mask |= 1u << (slot | 8);
    return mask;
}

unsigned either(unsigned mask, unsigned slot, unsigned flags)
{
    slot &= 7;

    if (flags & 1) {
        mask |= 1u << slot;
    }

    if (flags & 2) {
        mask |= 1u << (slot | 8);
    }

    return mask;
}

extern const unsigned char * __far base;
extern unsigned ends[64];

unsigned scan(unsigned row)
{
    unsigned end = ends[row];

    while (end) {
        end -= 20;

        if (base[end] == 1) {
            return 1;
        }
    }

    return 0;
}

typedef struct slope {
    unsigned char x, y, pad[18];
} slope_t;

extern const slope_t * __far slopes;

const slope_t * __far find(unsigned x, unsigned row)
{
    unsigned end = ends[row];

    while (end) {
        const slope_t * __far p = &slopes[--end];

        if (p->y != row) {
            break;
        }

        if (p->x == x) {
            return p;
        }
    }

    return 0;
}

unsigned changing(unsigned row, const unsigned char * __far next)
{
    unsigned end = ends[row];

    while (end) {
        end -= 20;

        if (base[end] == 1) {
            return 1;
        }

        base = next;
    }

    return 0;
}
"""

DRIVER = """
const unsigned columns[16] = {1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768};
unsigned bins[32];
typedef struct {
    unsigned x, y;
} shot_t;

shot_t shots[33];
shot_t *end;
const unsigned offsets[8] = {0,1,2,3,4,5,6,7};
unsigned char reachable[64];

void mark_named(void);
void mark_direct(void);
void mark_alias(unsigned char *change);
void mark_volatile(void);
unsigned guarded_spots(unsigned center, unsigned first);

unsigned dst[129], expected[129], grid[16];
unsigned ends[64];
const unsigned char * __far base;
typedef struct slope {
    unsigned char x, y, pad[18];
} slope_t;

const slope_t * __far slopes;
unsigned char data[80];

void mark(unsigned x, unsigned y);
void copy_columns(unsigned n, unsigned count);
void copy_eight(unsigned n, unsigned count);
unsigned spots(unsigned mask, unsigned slot);
unsigned either(unsigned mask, unsigned slot, unsigned flags);
unsigned scan(unsigned row);
unsigned changing(unsigned row, const unsigned char * __far next);
const slope_t * __far find(unsigned x, unsigned row);

int main(void)
{
    unsigned i = 0;
    volatile unsigned * __far words = (volatile unsigned * __far)0x7efff8UL;

    for (i = 0; i < 32; ++i) {
        shots[i].x = (i >> 1) * 512 + (i & 1) - 1;
        shots[i].y = (i & 7) * 512 + ((i >> 3) & 1) - 1;
    }

    for (unsigned n = 0; n <= 32; ++n) {
        end = shots + n;

        for (i = 0; i < 32; ++i) {
            bins[i] = i | 0x4080;
        }

        mark_direct();

        for (i = 0; i < 32; ++i) {
            expected[i] = bins[i];
            bins[i] = i | 0x4080;
        }

        mark_named();

        for (i = 0; i < 32; ++i) {
            if (bins[i] != expected[i]) {
                return 11;
            }

            bins[i] = 0;
        }
    }

    end = shots + 1;
    shots[0].x = 512;
    shots[0].y = 0;
    mark_alias((unsigned char *)&shots[0].x + 1);
    mark_volatile();

    if (bins[0] != 3 || shots[0].x != 0) {
        return 14;
    }

    bins[0] = 0;

    // The low seven flags select right spots and the next seven select left spots
    reachable[32] = 1;

    for (unsigned flags = 0; flags < 16384; ++flags) {
        unsigned bits = flags;
        unsigned want = ((flags & 127) << 1) | ((flags & 0x3f80) << 2);

        for (i = 1; i < 8; ++i) {
            reachable[32 + i] = bits & 1;
            reachable[32 - i] = (bits >> 7) & 1;
            bits >>= 1;
        }

        if (guarded_spots(32, 1) != want || guarded_spots(32, 7) != (want & 0x8080) ||
            guarded_spots(32, 0) != (want | 0x0101)) {
            return 12;
        }
    }

    if (guarded_spots(32, 8) || guarded_spots(32, 65535u)) {
        return 13;
    }

    i = 0;

    do {
        unsigned x = (i << 8) | (i >> 8);
        unsigned row = (i >> 9) & 31;
        unsigned seed = i ^ 0x5a5a;

        bins[row] = seed;
        mark(x, i);

        if (bins[row] != (seed | columns[(i >> 1) & 15])) {
            return 1;
        }

        bins[row] = 0;
        ++i;
    } while (i);

    for (i = 0; i < 32; ++i) {
        if (bins[i]) {
            return 2;
        }
    }

    for (i = 0; i < 256; ++i) {
        words[i] = 0x5200 + i;
    }

    for (unsigned eight = 0; eight < 2; ++eight) {
        for (unsigned n = 0; n < 32; ++n) {
            for (unsigned count = 0; count <= 16; ++count) {
                unsigned index = n;

                for (i = 0; i < 129; ++i) {
                    dst[i] = expected[i] = 0xdead;
                }

                for (i = 0; i < count; ++i) {
                    unsigned tile = (n + i + i + i) & 31;
                    unsigned value = 0x5200 + tile * 8;

                    grid[i] = tile;
                    expected[index] = value + 4;
                    expected[index + 1] = value + 6;
                    expected[index + 32] = value + 5;
                    expected[index + 33] = value + 7;

                    if (eight) {
                        expected[index + 64] = value;
                        expected[index + 65] = value + 2;
                        expected[index + 96] = value + 1;
                        expected[index + 97] = value + 3;
                    }

                    index = (index + 2) & 31;
                }

                if (eight) {
                    copy_eight(n, count);
                } else {
                    copy_columns(n, count);
                }

                for (i = 0; i < 129; ++i) {
                    if (dst[i] != expected[i]) {
                        return 3;
                    }
                }
            }
        }
    }

    for (i = 0; i < 256; ++i) {
        unsigned slot = i | 0xff00;
        unsigned seed = (i & 32) ? 0x5aa5 : 0;
        unsigned bit = columns[i & 7];
        unsigned flags = (i >> 3) & 3;
        unsigned want = seed;

        if (flags & 1) {
            want |= bit;
        }

        if (flags & 2) {
            want |= bit << 8;
        }

        if (either(seed, slot, flags) != want || spots(seed, slot) != (seed | bit | (bit << 8))) {
            return 4;
        }
    }

    base = data;
    ends[1] = 20;
    ends[2] = 60;
    data[0] = 1;

    if (scan(0) || !scan(1) || !scan(2)) {
        return 5;
    }

    data[0] = 0;

    if (scan(2)) {
        return 6;
    }

    data[60] = 1;

    if (!changing(2, data + 40)) {
        return 7;
    }

    // Record 3277 is 65540 bytes beyond the base
    slopes = (const slope_t * __far)0x7e8000UL;
    ends[3] = 3278;
    *(volatile unsigned * __far)0x7f8004UL = 0x0307;
    *(volatile unsigned * __far)0x7f7ff0UL = 0x0307;

    if (find(7, 3) != (const slope_t * __far)0x7f8004UL || find(7, 0)) {
        return 8;
    }

    slopes = (const slope_t * __far)0x7efff8UL;
    ends[3] = 2;
    words[0] = 0x0307;
    words[10] = 0x0308;

    if (find(7, 3) != slopes) {
        return 9;
    }

    words[10] = 0x0208;

    if (find(7, 3)) {
        return 10;
    }

    return 0;
}
"""


def body(asm, name):
    return asm.split(f'\n{name}:\n', 1)[1].split(f'__size_{name} ', 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT
    source = OUT / 'kernels.c'
    asm = source.with_suffix('.s')
    obj = source.with_suffix('.o')
    flags = ['-O3', '--ir-verify']

    source.write_text(KERNELS)
    support.run([ROOT / 'build/zicc.exe', source, '-o', asm, *flags])
    # Put the external tile symbol in writable memory straddling a bank for execution
    tiles = OUT / 'tiles.s'

    tiles.write_text('.export tiles\ntiles = $7efff8\n')
    support.run([support.CC65 / 'ca65.exe', '-o', tiles.with_suffix('.o'), tiles])
    support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-g', '-o', obj, asm])
    _, rom, labels = support.compile_case(
        'indexed_loops', DRIVER, extra_objects=[obj, tiles.with_suffix('.o'), ROOT / 'build/arithmetic.o'], flags=flags)
    text = asm.read_text()
    mark = body(text, 'mark')
    named = body(text, 'mark_named')
    direct = body(text, 'mark_direct')

    assert named.count('tax') == direct.count('tax') == 1 and 'txa' not in named, named
    assert 'and #$00FF' not in named and 'and #$001E' in named, named

    assert 'and #$001E' in mark and 'and #$003E' in mark, mark
    assert re.search(r'lda f:columns,x\s+ldx .*?\s+ora a:.loword\(bins\),x\s+sta a:.loword\(bins\),x', mark), mark

    for name, count in [('copy_columns', 4), ('copy_eight', 8)]:
        code = body(text, name)
        pair = r'lda f:tiles[^\n]*,x\s+sta a:\.loword\(dst[^\n]*,y\s+'

        assert re.search(f'(?:{pair}){{{count}}}', code), code
        assert 'phy' in code and re.search(r'ply\s+rts', code), code

    tables = re.findall(r'^(__shift_\w+):$', text, re.M)

    assert len(tables) == 1, tables

    for name in ('spots', 'either', 'guarded_spots'):
        code = body(text, name)

        assert f'ora f:{tables[0]},x' in code and f'ora f:{tables[0]}+$0010,x' in code, code

    assert body(text, 'spots').count('asl a') == 1
    guarded = body(text, 'guarded_spots')

    assert guarded.count('asl a') == 1 and 'lda f:offsets,x' in guarded, guarded
    assert re.search(r'iny\s+iny\s+cpy #\$0010\s+bcc', guarded), guarded
    assert 'inc z:' not in guarded, guarded
    assert 'phy' in guarded and 'ply' in guarded, guarded
    assert '__mul32' not in body(text, 'find')
    scan = body(text, 'scan')

    assert re.search(r'ldy a:.loword\(ends\),x\s+beq .*\s+lda a:.loword\(base\)', scan), scan
    checks = f"""
local count,limit,remaining=0,nil,nil
local function mark_start()
    limit={labels['shots']}+4*(count//2)
    count=count+1
end
emu.addMemoryCallback(mark_start,emu.callbackType.exec,{labels['mark_direct']},{labels['mark_direct']})
emu.addMemoryCallback(mark_start,emu.callbackType.exec,{labels['mark_named']},{labels['mark_named']})
emu.addMemoryCallback(function()
    remaining=4
end,emu.callbackType.exec,{labels['mark_volatile']},{labels['mark_volatile']})
emu.addMemoryCallback(function(addr)
    if limit then require_value(addr<limit,'read past last shot') end
    if remaining and remaining>0 then
        local offset=(6-remaining)%4
        require_value(addr=={labels['shots']}+offset,'volatile field order')
        remaining=remaining-1
    end
end,emu.callbackType.read,{labels['shots']},{labels['shots']+131})
emu.addMemoryCallback(function()
    require_value(count==66 and remaining==0,'shot loop coverage')
end,emu.callbackType.exec,{labels['__main_exit']},{labels['__main_exit']})
local calls,reads=0,0
emu.addMemoryCallback(function()
    calls=calls+1
end,emu.callbackType.exec,{labels['scan']},{labels['scan']})
emu.addMemoryCallback(function()
    require_value(calls~=1,'read base for an empty row')
    if calls>1 then reads=reads+1 end
end,emu.callbackType.read,{labels['base']},{labels['base']+3})
emu.addMemoryCallback(function()
    require_value(calls==4 and reads>0,'scan coverage')
end,emu.callbackType.exec,{labels['changing']},{labels['changing']})
"""
    support.emulate(rom, labels, 0, extra_checks=checks)
    print('Indexed loop checks passed')


if __name__ == '__main__':
    main()
