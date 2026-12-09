"""Run __packed struct layout, access, stride-3 arrays, copies and nesting in a ROM."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'packed-structs-check'
spec = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

typedef struct __packed { uint8_t lines; uint16_t data; } entry_t;
struct __packed wide { uint8_t tag; uint32_t value; uint16_t word; };
struct __packed odd5 { uint8_t a; uint16_t b; uint16_t c; };
struct __packed holder { uint8_t head; struct odd5 inner; uint8_t tail; };
struct plain { uint8_t a; uint16_t b; };
struct __packed outer { uint8_t lead; struct plain inside; uint8_t after; };
struct mixed { uint8_t lead; entry_t entry; uint16_t word; entry_t pair[2]; };
struct __packed pointers { uint8_t tag; const char * __far text; uint16_t *ram; };

// ROM table: what an HDMA indirect table looks like
const char rom_bytes[] = "rom";
uint16_t ram_words[4];
const entry_t rom_table[4] = {
    {0xa0, 0x1234},
    {0x81, 0x5678},
    {0x7f, 0x9abc},
    {0, 0},
};

entry_t ram_table[6];
__loram entry_t low_table[3] = {{1, 0x0102}, {2, 0x0304}, {3, 0x0506}};
__farram entry_t far_table[5];
struct holder holders[3];
struct mixed mixed_object = {1, {2, 0x0304}, 0x0506, {{7, 0x0809}, {10, 0x0b0c}}};
struct pointers pointer_object = {9, rom_bytes, &ram_words[2]};
volatile uint8_t input = 3;
volatile uint16_t word_input = 0x4321;

__noinline unsigned read_rom(unsigned i) { return rom_table[i].lines + rom_table[i].data; }
__noinline void fill_ram(unsigned count, uint16_t base) {
    unsigned i;

    for (i = 0; i < count; ++i) {
        ram_table[i].lines = (uint8_t)(i + 1);
        ram_table[i].data = (uint16_t)(base + i);
    }
}
__noinline unsigned sum_next(unsigned i) { return ram_table[i + 1].data + ram_table[i + 2].lines + ram_table[i].data; }
__noinline unsigned sum_pointer(const entry_t * __far p, unsigned count) {
    unsigned sum = 0;

    while (count--) {
        sum += p->lines + p->data;
        ++p;
    }

    return sum;
}
__noinline unsigned sum_near(const entry_t *p, unsigned count) {
    unsigned sum = 0;

    for (; count; --count, ++p) {
        sum += p->lines + p->data;
    }

    return sum;
}
__noinline unsigned sum_far(const entry_t * __far p, unsigned count) {
    unsigned sum = 0;
    unsigned i;

    for (i = 0; i < count; ++i) {
        sum += p[i].lines ^ p[i].data;
    }

    return sum;
}
__noinline int distance(const entry_t *a, const entry_t *b) { return (int)(b - a); }
__noinline int far_distance(entry_t * __far a, entry_t * __far b) { return (int)(b - a); }
__noinline entry_t *step(entry_t *p, int n) { return p + n; }
__noinline uint16_t *member_address(unsigned i) { return &ram_table[i].data; }
__noinline entry_t make_entry(uint8_t lines, uint16_t data) {
    entry_t e;

    e.lines = lines;
    e.data = data;
    return e;
}
__noinline unsigned take_entry(entry_t e) { return e.lines * 3u + e.data; }
__noinline struct odd5 make_odd(uint16_t seed) {
    struct odd5 o = {(uint8_t)seed, (uint16_t)(seed + 1), (uint16_t)(seed + 2)};

    return o;
}
__noinline unsigned take_odd(struct odd5 o) { return o.a + o.b + o.c; }
__noinline struct wide make_wide(uint32_t v) {
    struct wide w;

    w.tag = input;
    w.value = v;
    w.word = word_input;
    return w;
}

// Locals land in direct-page or stack homes; keep several alive across calls
__noinline unsigned locals(void) {
    entry_t a = {input, word_input};
    struct odd5 b = {input, 0x1111, 0x2222};
    entry_t pair[2] = {{1, 2}};
    uint16_t *inside = &b.b;
    unsigned before = take_entry(a);

    *inside += input;
    pair[1] = a;
    pair[0].data = 0xbeef;
    return before + take_odd(b) + pair[1].lines + pair[1].data + pair[0].data + pair[0].lines;
}

int main(void) {
    entry_t copy;
    struct odd5 five;
    struct wide w;
    struct holder h;
    struct outer o;
    unsigned i;
    unsigned char *bytes;

    if (sizeof(entry_t) != 3 || sizeof rom_table != 12 || offsetof(entry_t, data) != 1)
        return 1;
    if (sizeof(struct wide) != 7 || offsetof(struct wide, value) != 1 || offsetof(struct wide, word) != 5)
        return 2;
    if (sizeof(struct holder) != 7 || offsetof(struct holder, inner) != 1 || offsetof(struct holder, tail) != 6)
        return 3;
    if (sizeof(struct outer) != 6 || offsetof(struct outer, inside) != 1 || offsetof(struct outer, after) != 5)
        return 4;
    if (sizeof(struct mixed) != 12 || offsetof(struct mixed, entry) != 1 || offsetof(struct mixed, word) != 4 ||
        offsetof(struct mixed, pair) != 6)
        return 5;
    if (sizeof(struct pointers) != 7 || offsetof(struct pointers, ram) != 5)
        return 6;

    // ROM table bytes, read back through a byte pointer
    bytes = (unsigned char *)ram_table;
    if (read_rom(0) != 0xa0 + 0x1234 || read_rom(input - 1) != 0x7f + 0x9abc || read_rom(1) != 0x81 + 0x5678)
        return 10;

    fill_ram(6, 0x1000);
    if (bytes[0] != 1 || bytes[1] != 0x00 || bytes[2] != 0x10 || bytes[3] != 2 || bytes[4] != 0x01 || bytes[17] != 0x10)
        return 11;
    if (sum_next(input) != 0x1004 + 6 + 0x1003)
        return 12;
    if (sum_near(ram_table + 1, 4) != (2 + 3 + 4 + 5) + (0x1001 + 0x1002 + 0x1003 + 0x1004))
        return 13;
    if (sum_pointer(ram_table + 1, 4) != sum_near(ram_table + 1, 4))
        return 23;
    if (sum_pointer(rom_table, 3) != 0xa0 + 0x1234 + 0x81 + 0x5678 + 0x7f + 0x9abc)
        return 14;
    if (distance(&ram_table[1], &ram_table[5]) != 4 || distance(&ram_table[5], &ram_table[0]) != -5)
        return 15;
    if (step(ram_table, input) != &ram_table[3] || step(&ram_table[5], -2)->data != 0x1003)
        return 16;
    if ((char *)member_address(input) - (char *)ram_table != 10 || *member_address(4) != 0x1004)
        return 17;

    // Odd-offset 16-bit stores must not touch neighbours
    ram_table[2].data = 0xffff;
    if (ram_table[2].lines != 3 || ram_table[3].lines != 4 || ram_table[1].data != 0x1001)
        return 18;
    ram_table[input].lines = 0xee;
    if (ram_table[2].data != 0xffff || ram_table[3].data != 0x1003)
        return 19;

    // Far RAM and __loram arrays step by 3 too
    for (i = 0; i < 5; ++i) {
        far_table[i].lines = (uint8_t)(i * 2);
        far_table[i].data = (uint16_t)(0x2000 + i);
    }

    if (sum_far(far_table, 5) != (0 ^ 0x2000) + (2 ^ 0x2001) + (4 ^ 0x2002) + (6 ^ 0x2003) + (8 ^ 0x2004))
        return 20;
    if (far_distance(far_table, &far_table[4]) != 4 || ((unsigned char * __far)far_table)[7] != 0x02)
        return 21;
    if (low_table[input - 1].data != 0x0506 || low_table[1].lines != 2 || sum_near(low_table, 3) != 6 + 0x0102 + 0x0304 + 0x0506)
        return 22;

    // Copies, assignment, arguments and returns
    copy = rom_table[input - 2];
    if (copy.lines != 0x81 || copy.data != 0x5678)
        return 30;
    ram_table[4] = copy;
    if (ram_table[3].data != 0x1003 || ram_table[5].lines != 6 || ram_table[4].data != 0x5678)
        return 31;
    copy = make_entry(input, word_input);
    if (copy.lines != 3 || copy.data != 0x4321 || take_entry(copy) != 9 + 0x4321 || take_entry(rom_table[2]) != 0x7f * 3 + 0x9abc)
        return 32;
    five = make_odd(0x40);
    if (five.a != 0x40 || five.b != 0x41 || five.c != 0x42 || take_odd(five) != 0x40 + 0x41 + 0x42)
        return 33;
    w = make_wide(0x12345678ul);
    if (w.tag != 3 || w.value != 0x12345678ul || w.word != 0x4321)
        return 34;
    w.value += input;
    if (w.value != 0x1234567bul || w.word != 0x4321 || w.tag != 3)
        return 35;

    // Packed inside packed, plain inside packed, packed inside plain
    h.head = 1;
    h.inner = five;
    h.tail = 9;
    holders[input - 1] = h;
    if (holders[2].inner.c != 0x42 || holders[2].tail != 9 || holders[1].tail != 0 || holders[2].head != 1)
        return 40;
    holders[1].inner.b = word_input;
    if (holders[1].inner.a || holders[1].inner.c || holders[1].inner.b != 0x4321 || holders[2].head != 1)
        return 41;
    o.lead = 1;
    o.inside.a = 2;
    o.inside.b = 0x0304;
    o.after = 5;
    bytes = (unsigned char *)&o;
    if (bytes[0] != 1 || bytes[1] != 2 || bytes[3] != 4 || bytes[4] != 3 || bytes[5] != 5)
        return 42;
    if (mixed_object.entry.data != 0x0304 || mixed_object.word != 0x0506 || mixed_object.pair[1].data != 0x0b0c ||
        mixed_object.pair[input - 2].lines != 10)
        return 43;
    mixed_object.pair[0] = mixed_object.entry;
    if (mixed_object.pair[0].data != 0x0304 || mixed_object.pair[1].lines != 10 || mixed_object.word != 0x0506)
        return 44;

    // Pointer members at odd offsets
    if (pointer_object.text[1] != 'o' || pointer_object.ram != &ram_words[2] || pointer_object.tag != 9)
        return 50;
    *pointer_object.ram = 77;
    if (ram_words[2] != 77)
        return 51;

    if (locals() != (9u + 0x4321u) + (3u + 0x1111u + 3u + 0x2222u) + 3u + 0x4321u + 0xbeefu + 1u)
        return 60;

    return 0;
}
'''

# Bit-fields cannot live in a byte-packed layout, and __packed must name a struct definition
BAD = {
    'bit_field': ('struct __packed s { unsigned a : 3; unsigned char b; };', 'bit-fields are not supported in __packed'),
    'reference': ('struct s { int a; }; struct __packed s value;', '__packed requires a struct definition'),
    'union': ('union __packed u { int a; char b; };', '__packed requires a struct definition'),
}

MODES = [
    ('o3', ()),
    ('o0', ('-O0',)),
    ('o4', ('-O4',)),
    ('fallback', ('--no-inline', '--no-body-optimizations', '--no-known-values', '--no-strength-reduction')),
]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT
    report = {}
    objects = [ROOT / 'build' / (name + '.o') for name in ('arithmetic', 'integers', 'ieee_engine', 'tables')]

    for name, flags in MODES:
        _, rom, labels = support.compile_case(name, SOURCE, extra_objects=objects, flags=flags)
        report[name] = dict(execution=support.emulate(rom, labels, 0),
                            rom_sha256=hashlib.sha256(rom.read_bytes()).hexdigest())

        # The ROM table is exactly 3 bytes per entry with no padding
        image = rom.read_bytes()
        address = labels['rom_table']
        table = image[address & 0x7fff:(address & 0x7fff) + 12]
        assert table == bytes.fromhex('a03412 817856 7fbc9a 000000'), (name, table.hex())

        # Initialized RAM data is copied from ROM, so check its load image too
        load = labels['__DATA_LOAD__'] + labels['mixed_object'] - labels['__DATA_RUN__']
        mixed = image[load & 0x7fff:(load & 0x7fff) + 12]
        assert mixed == bytes.fromhex('01 020403 0605 070908 0a0c0b'), (name, mixed.hex())

    for name, (text, message) in BAD.items():
        path = OUT / ('bad_' + name + '.c')
        path.write_text(text)
        result = subprocess.run([str(ROOT / 'build/zicc.exe'), str(path), '-o', str(path.with_suffix('.s'))],
                                capture_output=True, text=True)
        assert result.returncode and message in result.stderr, (name, result.stderr)

    report['rejected'] = list(BAD)
    report['compiler_sha256'] = hashlib.sha256((ROOT / 'build/zicc.exe').read_bytes()).hexdigest()
    (OUT / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'PASS: __packed layout, odd-offset access, stride-3 arrays, copies and nesting in {len(MODES)} modes; '
          f'{len(BAD)} diagnostics')


if __name__ == '__main__':
    main()
