"""Exercise interacting optimization paths with separate-TU ROM checks."""
import importlib.util
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'optimization-review-check'
spec = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

KERNEL = '''
extern void use(unsigned x);
unsigned mixed(unsigned key, unsigned n)
{
    unsigned r;

    switch (key) {
    case 0: r = 11; break;
    case 1: r = 22; break;
    case 2: r = 33; break;
    case 3: r = 44; break;
    case 4: r = 55; break;
    default: r = 66; break;
    }

    return r + (1u << (n & 7u));
}

int signed_constant(int x)
{
    int r;
    int key = (x & 0) - 1;

    switch (key) {
    case -3: r = 11; break;
    case -2: r = 22; break;
    case -1: r = 33; break;
    case 0: r = 44; break;
    case 1: r = 55; break;
    default: r = 66; break;
    }

    return r + 1;
}

void calls(unsigned mode, unsigned n)
{
    unsigned i = 0;

    do {
        use(i);

        if (mode == 1u) {
            use(i + 1);
        } else {
            use(i + 2);
        }
    } while (++i < n);
}

void escape(unsigned mode, unsigned n, unsigned *p)
{
    unsigned i = 0;

    do {
        if (mode == 1u) {
            p[i] = 3;
        } else {
            p[i] = 4;
        }
    } while (++i < n);

    use(i);
}

void two_values(unsigned *p, unsigned n, unsigned c)
{
    unsigned i;

    c = (c & 1u) | 6u;

    for (i = 0; i < n; ++i) {
        p[i] = p[i] << c;
    }
}

void broad_counts(unsigned *p, unsigned n, unsigned c)
{
    unsigned i;

    c &= 7u;

    for (i = 0; i < n; ++i) {
        p[i] = p[i] << c;
    }
}
'''

DRIVER = '''
unsigned mixed(unsigned key, unsigned n);
int signed_constant(int x);
void calls(unsigned mode, unsigned n);
void escape(unsigned mode, unsigned n, unsigned *p);
void two_values(unsigned *p, unsigned n, unsigned c);
void broad_counts(unsigned *p, unsigned n, unsigned c);
unsigned observed[32], used, values[16];
volatile unsigned length = 8, dispatch;

void use(unsigned x)
{
    observed[used++] = x;
}

int main(void)
{
    unsigned mode, i, c, key;

    for (key = 0; key < 7; ++key) {
        for (c = 0; c < 8; ++c) {
            if (mixed(key, c) != (key < 5 ? (key + 1) * 11 : 66) + (1u << c)) {
                return 1;
            }
        }
    }

    if (signed_constant(dispatch) != 34) {
        return 2;
    }

    for (mode = 0; mode < 2; ++mode) {
        dispatch = mode;
        used = 0;
        calls(dispatch, length);

        if (used != 16) {
            return 3;
        }

        for (i = 0; i < 8; ++i) {
            if (observed[2*i] != i || observed[2*i+1] != i + (mode == 1 ? 1 : 2)) {
                return 4;
            }
        }

        used = 0;
        escape(dispatch, length, values);

        if (used != 1 || observed[0] != length) {
            return 5;
        }

        for (i = 0; i < 8; ++i) {
            if (values[i] != (mode == 1 ? 3 : 4)) {
                return 6;
            }
        }
    }

    for (c = 0; c < 8; ++c) {
        for (i = 0; i < 8; ++i) {
            values[i] = 3;
        }

        broad_counts(values, length, c);

        for (i = 0; i < 8; ++i) {
            if (values[i] != (3u << c)) {
                return 7;
            }
        }

        two_values(values, length, c);

        for (i = 0; i < 8; ++i) {
            if (values[i] != (unsigned)((3u << c) << ((c & 1u) | 6u))) {
                return 8;
            }
        }
    }

    return 0;
}
'''


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT
    kernel = OUT / 'kernel.c'
    kernel.write_text(KERNEL)
    assembly = kernel.with_suffix('.s')
    obj = kernel.with_suffix('.o')
    flags = ['-O3', '--no-inline', '--ir-verify']
    support.run([ROOT / 'build/zicc.exe', kernel, '-o', assembly, *flags])
    text = assembly.read_text()
    mixed = text.split('\nmixed:\n', 1)[1].split('__size_mixed', 1)[0]
    two = text.split('\ntwo_values:\n', 1)[1].split('__size_two_values', 1)[0]
    broad = text.split('\nbroad_counts:\n', 1)[1].split('__size_broad_counts', 1)[0]
    table = re.search(r'lda f:(__shift_\w+),x', mixed)

    assert 'jmp (' in mixed and table, mixed
    assert f'\n{table[1]}:\n    .byte $01,$02,$04,$08,$10,$20,$40,$80\n' in text, text
    assert 'cpx #$0006' in two and 'jmp (' not in two, two
    assert 'jmp (' in broad, broad
    support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-g', '-o', obj, assembly])
    _, rom, labels = support.compile_case('driver', DRIVER, flags=flags,
        extra_objects=[obj, ROOT / 'build/arithmetic.o'])
    log = support.emulate(rom, labels, 0)
    (OUT / 'runtime.log').write_text(log)
    print('PASS: mixed tables, signed switch, unswitch calls and escaping counter, two-value and broad shifts')


if __name__ == '__main__':
    main()
