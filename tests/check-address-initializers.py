"""Check integer static initializers built from object addresses: assembly, values in a ROM, diagnostics."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'address-initializers-check'
spec = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

# name: (type, initializer, the same cast done at runtime through opaque pointers, expected ROM-copy line)
CASES = {
    'near16': ('uint16_t', '(uint16_t)(unsigned long)&ram_words[2]', '(uint16_t)(unsigned long)&v_ram[2]',
               '.word (.loword(ram_words+4) & $FFFF)'),
    'near32': ('uint32_t', '(unsigned long)&ram_words[3]', '(unsigned long)&v_ram[3]',
               '.dword (.loword(ram_words+6) & $FFFF)'),
    'near_far32': ('uint32_t', '(unsigned long)(void * __far)&ram_words[1]', '(unsigned long)(void * __far)&v_ram[1]',
                   '.dword (($7E0000 | .loword(ram_words+2)) & $FFFFFF)'),
    'near_bank': ('uint8_t', '(uint8_t)((unsigned long)(void * __far)ram_words >> 16)',
                  '(uint8_t)((unsigned long)(void * __far)v_ram >> 16)',
                  '.byte ((($7E0000 | .loword(ram_words+0)) >> 16) & $FF)'),
    'near_high': ('uint8_t', '(uint8_t)((uint16_t)ram_words >> 8)', '(uint8_t)((uint16_t)v_ram >> 8)',
                  '.byte ((.loword(ram_words+0) >> 8) & $FF)'),
    'near_low': ('uint16_t', '(unsigned long)&ram_words[5] & 0xff', '(unsigned long)&v_ram[5] & 0xff',
                 '.word (.loword(ram_words+10) & $FF)'),
    'near_signed': ('int16_t', '(int16_t)(uint16_t)&ram_words[4]', '(int16_t)(uint16_t)&v_ram[4]',
                    '.word (.loword(ram_words+8) & $FFFF)'),
    'low16': ('uint16_t', '(uint16_t)low_words', '(uint16_t)v_low', '.word (.loword(low_words+0) & $FFFF)'),
    'low_far32': ('uint32_t', '(unsigned long)(const void * __far)&low_words[1]',
                  '(unsigned long)(const void * __far)&v_low[1]',
                  '.dword (($7E0000 | .loword(low_words+2)) & $FFFFFF)'),
    'far16': ('uint16_t', '(uint16_t)(unsigned long)&far_bytes[1]', '(uint16_t)(unsigned long)&v_far[1]',
              '.word ((far_bytes+1) & $FFFF)'),
    'far32': ('uint32_t', '(unsigned long)&far_bytes[2]', '(unsigned long)&v_far[2]',
              '.dword ((far_bytes+2) & $FFFFFF)'),
    'far_bank': ('uint8_t', '(unsigned long)far_bytes >> 16', '(unsigned long)v_far >> 16',
                 '.byte (((far_bytes+0) >> 16) & $FF)'),
    'rom16': ('uint16_t', '(uint16_t)(unsigned long)&rom_data[1]', '(uint16_t)(unsigned long)&v_rom[1]',
              '.word ((rom_data+1) & $FFFF)'),
    'rom32': ('uint32_t', '(unsigned long)&rom_data[3]', '(unsigned long)&v_rom[3]',
              '.dword ((rom_data+3) & $FFFFFF)'),
    'rom_bank': ('uint8_t', '(uint8_t)((unsigned long)rom_data >> 16)', '(uint8_t)((unsigned long)v_rom >> 16)',
                 '.byte (((rom_data+0) >> 16) & $FF)'),
    'rom_middle': ('uint16_t', '((unsigned long)&rom_data[2] >> 8) & 0xffff', '((unsigned long)&v_rom[2] >> 8) & 0xffff',
                   '.word (((rom_data+2) >> 8) & $FFFF)'),
    'rom_mask24': ('uint32_t', '(unsigned long)rom_data & 0xffffff', '(unsigned long)v_rom & 0xffffff',
                   '.dword ((rom_data+0) & $FFFFFF)'),
    'rom_bank_mask': ('uint16_t', '((unsigned long)&rom_data[0] >> 16) & 0xff', '((unsigned long)&v_rom[0] >> 16) & 0xff',
                      '.word (((rom_data+0) >> 16) & $FF)'),
    'rom_char_step': ('uint16_t', '(uint16_t)(unsigned long)((const char * __far)rom_data + 2)',
                      '(uint16_t)(unsigned long)((const char * __far)v_rom + 2)', '.word ((rom_data+2) & $FFFF)'),
    'text16': ('uint16_t', '(uint16_t)(unsigned long)(text + 1)', '(uint16_t)(unsigned long)(v_text + 1)',
               '.word ((text+1) & $FFFF)'),
    'numeric': ('uint16_t', '(uint16_t)(char *)0x2118', '(uint16_t)(char *)v_number', '.byte $18,$21'),
}


def source():
    lines = [
        '#include <stdint.h>',
        'typedef struct __packed { uint8_t lines; uint16_t data; } hdma_entry_t;',
        'const uint8_t rom_data[4] = {1, 2, 3, 4};',
        'uint16_t ram_words[8];',
        '__loram uint16_t low_words[2];',
        '__farram uint8_t far_bytes[4];',
        'const char text[] = "text";',
        'const uint8_t rom_scroll[2] = {5, 6};',
        'uint16_t ram_scroll[2];',
        '',
        '// The HDMA use: a ROM table of repeat-32 entries pointing at ROM and RAM data',
        'const hdma_entry_t hdma_table[3] = {',
        '    {0xa0, (uint16_t)(unsigned long)&rom_scroll[0]},',
        '    {0xa0, (uint16_t)(unsigned long)&ram_scroll[0]},',
        '    {0, 0},',
        '};',
        'uint16_t ram_list[2] = {(uint16_t)ram_words, (uint16_t)(unsigned long)rom_data};',
        'const uint32_t string_address = (unsigned long)"lit";',
        '',
        '// Opaque copies of the bases, so the runtime casts cannot fold',
        'uint16_t * volatile v_ram;',
        'uint16_t * volatile v_low;',
        'uint8_t * __far volatile v_far;',
        'const uint8_t * __far volatile v_rom;',
        'const char * __far volatile v_text;',
        'const uint8_t * __far volatile v_scroll;',
        'uint16_t * volatile v_ram_scroll;',
        'volatile uint16_t v_number = 0x2118;',
    ]

    for name, (kind, initializer, _, _) in CASES.items():
        lines.append(f'const {kind} rom_{name} = {initializer};')
        lines.append(f'{kind} ram_{name} = {initializer};')

    lines += [
        '',
        'int main(void) {',
        '    v_ram = ram_words;',
        '    v_low = low_words;',
        '    v_far = far_bytes;',
        '    v_rom = rom_data;',
        '    v_text = text;',
        '    v_scroll = rom_scroll;',
        '    v_ram_scroll = ram_scroll;',
        '',
        '    if (sizeof hdma_table != 9 || hdma_table[1].lines != 0xa0)',
        '        return 1;',
        '    if (hdma_table[0].data != (uint16_t)(unsigned long)v_scroll || hdma_table[1].data != (uint16_t)v_ram_scroll)',
        '        return 2;',
        '    if (ram_list[0] != (uint16_t)v_ram || ram_list[1] != (uint16_t)(unsigned long)v_rom)',
        '        return 3;',
    ]

    for index, (name, (kind, _, runtime, _)) in enumerate(CASES.items()):
        lines.append(f'    if (rom_{name} != ({kind})({runtime}) || ram_{name} != ({kind})({runtime}))')
        lines.append(f'        return {10 + index};')

    lines += ['', '    return 0;', '}', '']
    return '\n'.join(lines)


# Address arithmetic beyond a shift, a narrowing cast or a low-bytes mask stays an error
SUPPORTED = 'supports only a static object or string address'
BAD = {
    'multiply': ('unsigned a; unsigned long x = (unsigned long)&a * 2;', SUPPORTED),
    'add_integer': ('unsigned a; unsigned long x = (unsigned long)&a + 1;', SUPPORTED),
    'two_addresses': ('unsigned a, b; unsigned long x = (unsigned long)&a - (unsigned long)&b;', SUPPORTED),
    'shift_4': ('unsigned a; unsigned long x = (unsigned long)&a >> 4;', SUPPORTED),
    'shift_24': ('const char t[2] = "x"; unsigned x = ((unsigned long)t >> 16) >> 8;', SUPPORTED),
    'mask_f0': ('unsigned a; unsigned long x = (unsigned long)&a & 0xf0;', SUPPORTED),
    'left_shift': ('unsigned a; unsigned long x = (unsigned long)&a << 8;', SUPPORTED),
    'function': ('int f(void) { return 0; } unsigned long x = (unsigned long)(void * __far)f;', 'function addresses'),
    'wide_target': ('unsigned a; unsigned long long x = (unsigned long)&a;', SUPPORTED),
    'float_target': ('unsigned a; float x = (unsigned long)&a;', SUPPORTED),
    'sign_extend': ('unsigned a; long x = (int)&a;', 'sign-extend'),
    'signed_shift': ('unsigned a; int x = (int)&a >> 8;', SUPPORTED),
    'bit_field': ('unsigned a; struct s { unsigned b : 8; } x = {(unsigned)&a};', SUPPORTED),
    'local_address': ('void f(void) { unsigned n; static unsigned x = (unsigned)&n; }', SUPPORTED),
    'rom_near': ('const char t[2] = "x"; unsigned x = (unsigned)(char *)t;', 'not representable as a near pointer'),
}

MODES = [
    ('o3', ()),
    ('fallback', ('--no-inline', '--no-body-optimizations', '--no-known-values', '--no-strength-reduction')),
]


def object_lines(assembly, name):
    return assembly.split(f'\n{name}:\n', 1)[1].split('\n.segment', 1)[0].splitlines()


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    support.OUT = OUT
    report = {}
    text = source()

    for mode, flags in MODES:
        _, rom, labels = support.compile_case(mode, text, flags=flags)
        report[mode] = dict(execution=support.emulate(rom, labels, 0),
                            rom_sha256=hashlib.sha256(rom.read_bytes()).hexdigest())
        assembly = (OUT / (mode + '.s')).read_text()

        for name, (_, _, _, expected) in CASES.items():
            assert object_lines(assembly, 'rom_' + name)[0] == '    ' + expected, (name, object_lines(assembly, 'rom_' + name))

        # Exactly 3 bytes per entry: the count byte and the data word
        table = object_lines(assembly, 'hdma_table')
        assert table[:5] == ['    .byte $A0', '    .word ((rom_scroll+0) & $FFFF)', '    .byte $A0',
                             '    .word (.loword(ram_scroll+0) & $FFFF)',
                             '.assert ram_scroll+0 >= $7E0001 .and ram_scroll+0 <= $7EFFFF, lderror, '
                             '"near address initializer exceeds bank $7E"'], table
        image = rom.read_bytes()
        start = labels['hdma_table'] & 0x7fff
        expected = bytes([0xa0, labels['rom_scroll'] & 0xff, (labels['rom_scroll'] >> 8) & 0xff,
                          0xa0, labels['ram_scroll'] & 0xff, (labels['ram_scroll'] >> 8) & 0xff, 0, 0, 0])
        assert image[start:start + 9] == expected, image[start:start + 9].hex()
        assert object_lines(assembly, 'string_address')[0].startswith('    .dword ((__str_'), assembly

    for name, (code, message) in BAD.items():
        path = OUT / ('bad_' + name + '.c')
        path.write_text(code + '\nint main(void) { return 0; }\n')
        result = subprocess.run([str(ROOT / 'build/zicc.exe'), str(path), '-o', str(path.with_suffix('.s'))],
                                capture_output=True, text=True)
        assert result.returncode and message in result.stderr, (name, result.stderr)

    report['rejected'] = list(BAD)
    report['compiler_sha256'] = hashlib.sha256((ROOT / 'build/zicc.exe').read_bytes()).hexdigest()
    (OUT / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'PASS: {len(CASES)} address initializer forms in ROM and RAM, HDMA table layout, '
          f'{len(MODES)} modes; {len(BAD)} diagnostics')


if __name__ == '__main__':
    main()
