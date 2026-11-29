"""Check private argument specialization, packing, and evaluation order."""

import importlib.util
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler_checks', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

SOURCE = """
volatile unsigned trace;
volatile unsigned position;
volatile unsigned step = 2;
volatile int delta_x, delta_y;
static unsigned table[2] = {7, 11};
struct point { int x, y; };
static struct point cursor = {3, 7};

static __noinline unsigned long tick(unsigned digit)
{
    trace = trace * 10u + digit;
    return digit;
}

static __noinline unsigned combine(unsigned long ignored, unsigned a, unsigned long b, unsigned c)
{
    return a + (unsigned)(b >> 16) + c + c;
}

static __noinline unsigned fixed_read(const unsigned *p, unsigned index, unsigned bias)
{
    return p[index] + bias;
}

static __noinline unsigned long advance(unsigned char * __far p, unsigned amount)
{
    return (unsigned long)(p + amount);
}

static __noinline unsigned long near_bank_start(unsigned char * __far p, unsigned amount)
{
    return (unsigned long)(p + amount);
}

static __noinline unsigned sum_with_bias(unsigned value, unsigned bias)
{
    return value + bias;
}

static __forceinline unsigned forced_bridge(unsigned value)
{
    return sum_with_bias(value, 20);
}

static __noinline int move_is_blocked(int delta)
{
    return delta > 127;
}

static __noinline void move_point(struct point *p, int dx, int dy)
{
    int x = p->x + dx;
    int y = p->y + dy;

    if (dx && move_is_blocked(dx)) {
        x = p->x;
    }

    if (dy && move_is_blocked(dy)) {
        y = p->y;
    }

    p->x = x;
    p->y = y;
}

int main(void)
{
    unsigned sum = combine(tick(1), (unsigned)tick(2), tick(3) << 16, (unsigned)tick(4));

    if (sum != 13 || trace != 4321u) {
        return 1;
    }

    position = 1;
    if (fixed_read(table, position, 10) != 21) {
        return 2;
    }

    position = 0;
    if (fixed_read(table, position, 10) != 17) {
        return 3;
    }

    if (advance((unsigned char * __far)(unsigned char *)65534u, step) != 0x7f0000UL ||
        advance((unsigned char * __far)0x7e0001UL, step) != 0x7e0003UL) {
        return 4;
    }

    if (near_bank_start((unsigned char * __far)0x7e0000UL, step) != 0x7e0002UL) {
        return 5;
    }

    move_point(&cursor, delta_x, delta_y);
    if (cursor.x != 3 || cursor.y != 7) {
        return 6;
    }

    delta_x = 2;
    delta_y = 150;
    move_point(&cursor, delta_x, delta_y);
    if (cursor.x != 5 || cursor.y != 7) {
        return 7;
    }

    if (sum_with_bias(5, 10) != 15 || forced_bridge(step) != 22) {
        return 8;
    }

    return 0;
}
"""


def main():
    support.OUT.mkdir(parents=True, exist_ok=True)

    for name, flags, argc, fixed_argc, advance_type in (
        ('packed', (), 3, 1, 'ptr16'),
        ('unpacked', ('--no-body-optimizations',), 4, 3, 'ptr24'),
    ):
        _, rom, labels = support.compile_case(
            name,
            SOURCE,
            flags=('--no-inline', '--ir-verify', *flags),
            extra_objects=(ROOT / 'build/arithmetic.o', ROOT / 'build/integers.o'),
        )
        result = support.run([
            ROOT / 'build/zicc.exe', support.OUT / f'{name}.c', '-o',
            support.OUT / f'{name}-dump.s', '--ir-dump=zir', '--no-inline',
            '--ir-verify', *flags,
        ])
        call = re.search(r'call @\w+__combine\(([^)]*)\)', result.stderr)
        assert call and len(call[1].split(', ')) == argc, result.stderr

        fixed_calls = re.findall(r'call @\w+__fixed_read\(([^)]*)\)', result.stderr)
        assert len(fixed_calls) == 2, result.stderr
        assert all(len(args.split(', ')) == fixed_argc for args in fixed_calls), result.stderr

        for function, pointer_type in (('advance', advance_type), ('near_bank_start', 'ptr24')):
            body = re.search(rf'func @\w+__{function}\b([^}}]+)\n}}', result.stderr)
            assert body and re.search(rf'v\d+: {pointer_type}<\w+> = param #\d+', body[1]), result.stderr

        movement = re.search(r'func @\w+__move_point\b([^}]+)\n}', result.stderr)
        assert movement and ('guard_p2' in movement[1]) == (name == 'packed'), result.stderr

        bridge_calls = re.findall(r'call @\w+__sum_with_bias\(([^)]*)\)', result.stderr)
        assert len(bridge_calls) == 2, result.stderr
        assert all(len(args.split(', ')) == 2 for args in bridge_calls), result.stderr
        assert not re.search(r'func @\w+__forced_bridge\b', result.stderr), result.stderr

        if name == 'packed':
            body = re.search(r'func @\w+__combine\b([^}]+)\n}', result.stderr)
            assert body, result.stderr
            params = re.findall(r'v\d+: (\w+) = param #(\d+)', body[1])
            assert sorted(params) == [('u16', '0'), ('u16', '1'), ('u32', '2')], body[1]

        support.emulate(rom, labels, 0)
        print(f'PASS {name} private arguments, pointer arithmetic and side effects', flush=True)


if __name__ == '__main__':
    main()
