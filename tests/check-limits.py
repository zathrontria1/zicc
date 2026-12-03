"""Check zicc handles programs past its old fixed table limits without crashing

Each case is generated, compiled, and must either succeed or fail with a clean error message
"""
import importlib.util
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'limits-check'
ZICC = ROOT / 'build/zicc.exe'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

LTO_UNITS = 40
LTO_FUNCTIONS = 30  # per unit, so the merged program has over 1024 functions and externals


def compile_case(name, source, flags=(), lto_sources=(), error=None):
    path = OUT / f'{name}.c'
    path.write_text(source)
    command = [str(ZICC), str(path), '-o', str(OUT / f'{name}.s'), '-I', str(ROOT / 'include'), *flags]

    for index, text in enumerate(lto_sources):
        other = OUT / f'{name}_{index}.c'
        other.write_text(text)
        command += ['--lto-source', str(other)]

    result = subprocess.run(command, capture_output=True, text=True, timeout=300,
                            creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0))
    output = result.stdout + result.stderr

    # Exit code 1 is a normal compile error, anything else is a crash
    assert result.returncode in (0, 1), f'{name}: crashed with exit {result.returncode}\n{output}'

    if error is None:
        assert result.returncode == 0, f'{name}: expected success\n{output}'
        assert (OUT / f'{name}.s').stat().st_size > 0, f'{name}: empty assembly'
    else:
        assert result.returncode == 1, f'{name}: expected an error\n{output}'
        assert error in output, f'{name}: expected "{error}"\n{output}'


def globals_program(count, prefix='g', storage=''):
    lines = [f'{storage}int {prefix}{i};' for i in range(count)]
    total = ' + '.join(f'{prefix}{i}' for i in range(0, count, 97))
    lines.append(f'int {prefix}_sum(void) {{ return {total}; }}')
    return '\n'.join(lines) + '\n'


def main():
    OUT.mkdir(parents=True, exist_ok=True)

    # Many more symbols in one file than the old 1024-entry table
    compile_case('symbols_5000', globals_program(5000) + 'int main(void) { return g_sum(); }\n')

    # Many typedefs and struct tags
    typedefs = '\n'.join(f'typedef struct s{i} {{ int a{i}; char b; }} t{i};' for i in range(300))
    compile_case('typedefs_tags_300',
                 typedefs + '\nint main(void) { t299 v; v.a299 = 3; v.b = 1; return v.a299 + v.b; }\n')

    # Many small functions, so locals push the symbol count far past 1024
    functions = '\n'.join(f'static int f{i}(int x) {{ int y = x + {i}; return y * 2; }}' for i in range(600))
    calls = ' + '.join(f'f{i}(1)' for i in range(0, 600, 50))
    compile_case('functions_600', functions + f'\nint main(void) {{ return {calls}; }}\n')

    # More locals than the AST passes number, so they skip the function and ZIR still runs
    body = '\n'.join(f'    static int v{i}; v{i} = n + {i};' for i in range(1100))
    compile_case('locals_1100',
                 f'int big(int n) {{\n{body}\n    return v0 + v1099;\n}}\nint main(void) {{ return big(2); }}\n')

    # A switch with 2000 cases
    cases = '\n'.join(f'    case {i}: return {i * 3 % 251};' for i in range(2000))
    compile_case('switch_2000',
                 f'int pick(int n) {{\n  switch (n) {{\n{cases}\n    default: return -1;\n  }}\n}}\n'
                 'int main(void) { return pick(1234); }\n')

    # 100 nested loops, past the old lowering limit of 64
    loops = ''.join(f'for (int i{i} = 0; i{i} < 1; ++i{i}) ' for i in range(100))
    compile_case('nested_loops_100', f'int main(void) {{ int t = 0; {loops} t++; return t; }}\n')

    # 200 nested struct definitions fit inside the parser's nesting limit
    nest = ''.join(f'struct n{i} {{\n' for i in range(200)) + 'int x;\n' + '} x;\n' * 199 + '};'
    compile_case('struct_nest_200', nest + '\nstatic struct n0 v;\nint main(void) { return (int)sizeof v; }\n')

    # 400 nested struct definitions go past it and must give a clean error, not a stack overflow
    nest = ''.join(f'struct m{i} {{\n' for i in range(400)) + 'int x;\n' + '} x;\n' * 399 + '};'
    compile_case('struct_nest_400', nest + '\nint main(void) { return 0; }\n', error='nest')

    # Source LTO with one unit holding over 1024 symbols and over 64 tags
    tags = '\n'.join(f'struct big{i} {{ int a; }};' for i in range(100))
    big_unit = (tags + '\n' + globals_program(1500, 'h', 'static ') +
                'int big_entry(void) { struct big99 b; b.a = h_sum(); return b.a; }\n')
    compile_case('lto_big_unit', 'int big_entry(void);\nint main(void) { return big_entry(); }\n',
                 flags=['-O4'], lto_sources=[big_unit])

    check_many_lto_units()
    check_source_sizes()
    check_macros()
    print('limits: 27 cases ok')


def check_macros():
    # 50000 macros, past the old 4096-slot table, with #undef and redefinition in the middle
    defines = ''.join(f'#define K{i} {i}\n' for i in range(50000))
    compile_case('macros_50000', defines + '#undef K25000\n#define K25000 7\n'
                 'int main(void) { return K49999 - 49999 + K25000; }\n')

    # A chain of 3000 macros, each naming the next, expands through every one of them
    chain = ''.join(f'#define L{i} L{i + 1}\n' for i in range(3000)) + '#define L3000 42\n'
    compile_case('macro_chain_3000', chain + 'int main(void) { return L0; }\n')

    # Self-reference and mutual recursion must stop instead of expanding forever,
    # even when the macro numbers are far past the old bitmap size
    recursive = (defines + 'int self = 2;\nint ping = 5;\n'
                 '#define self (self + 1)\n#define ping (pong)\n#define pong (ping * 2)\n')
    compile_case('macro_recursion', recursive + 'int main(void) { return self + ping; }\n')

    # Many distinct hidden-macro lists: each wrapper expands through a different path
    wrappers = ''.join(f'#define W{i}(x) (x + K{i})\n' for i in range(2000))
    nested = '0'

    for i in range(0, 2000, 40):
        nested = f'W{i}({nested})'

    compile_case('macro_wrappers', defines + wrappers + f'int main(void) {{ return {nested} != 0; }}\n')

    # Multi-line macro calls where the opening paren comes from a macro or follows an empty macro
    compile_case('macro_multiline_lparen',
                 '#define LP (\n#define ADD(a, b) ((a) + (b))\n'
                 'int main(void) { return ADD LP\n1,\n2) != 3; }\n')
    compile_case('macro_multiline_empty',
                 '#define EMPTY\n#define ADD(a, b) ((a) + (b))\n'
                 'int main(void) { return ADD\nEMPTY\n(1, 2) != 3; }\n')


def check_source_sizes():
    # A 3 MiB source file, past the old 1 MiB limit
    filler = ''.join(f'static const int pad{i} = {i};\n' for i in range(100000))
    compile_case('source_3mib', filler + 'int main(void) { return pad99999 & 1; }\n')

    # A 20000-byte line, past the old 4095-byte limit
    compile_case('long_line', 'int main(void) { return 0' + ' + 0' * 5000 + '; }\n')

    # 100 nested #if and 100 nested includes, past the old limits of 32 and 16
    nested_if = '#if 1\n' * 100 + 'int main(void) { return 3; }\n' + '#endif\n' * 100
    compile_case('nested_if_100', nested_if)
    folder = OUT / 'nested_includes'
    folder.mkdir(exist_ok=True)

    for level in range(100):
        inner = f'#include "level{level + 1}.h"\n' if level < 99 else 'int deepest(void) { return 7; }\n'
        (folder / f'level{level}.h').write_text(inner)

    compile_case('nested_includes_100', '#include "nested_includes/level0.h"\n'
                 'int main(void) { return deepest(); }\n')

    # A header that includes itself forever must stop with a clean error, not a stack overflow
    (folder / 'forever.h').write_text('#include "forever.h"\n')
    compile_case('include_forever', '#include "nested_includes/forever.h"\n'
                 'int main(void) { return 0; }\n', error='include nesting exceeds')

    # Empty string literal as the first string in the file (token_text starts NULL)
    compile_case('string_empty_first', 'static const char * __far s = "";\nstatic const char a[] = "";\n'
                 'int main(void) { return s[0] + a[0]; }\n')

    # String literals past the old 1023-byte token and 4096-byte joined limits
    long_text = 'x' * 20000
    compile_case('string_20000', f'static const char * __far s = "{long_text}";\n'
                 'int main(void) { return s[19999] == 120; }\n')
    compile_case('string_joined', 'static const char * __far s = ' + ' '.join(f'"{"y" * 1000}"' for _ in range(30)) +
                 ';\nint main(void) { return s[29999]; }\n')
    compile_case('char_array_8000', f'static const char a[] = "{"z" * 8000}";\n'
                 'int main(void) { return (int)sizeof a; }\n')

    # Past one ROM bank a literal must give a clean error
    compile_case('string_too_long', f'static const char * __far s = "{"w" * 70000}";\nint main(void) {{ return 0; }}\n',
                 error='string literal exceeds 65535 bytes')
    compile_case('string_joined_too_long', 'static const char * __far s = ' +
                 ' '.join(f'"{"v" * 30000}"' for _ in range(3)) + ';\nint main(void) { return 0; }\n',
                 error='string literal exceeds 65535 bytes')


def check_many_lto_units():
    # 40 units at -O4: past the old 32-unit, 1024-external and 1024-function limits.
    # Every unit declares the same shared counter, and the merged object holds more
    # functions than ca65 allows segments, so the ROM build must group them
    folder = OUT / 'lto_many_units'
    folder.mkdir(exist_ok=True)
    sources = [folder / 'main.c']
    calls = []

    for unit in range(LTO_UNITS):
        lines = ['extern int shared_counter;']

        for index in range(LTO_FUNCTIONS):
            lines.append(f'__noinline int u{unit}_f{index}(int x) {{ return x + {index}; }}')

        total = ' + '.join(f'u{unit}_f{index}(x)' for index in range(LTO_FUNCTIONS))
        lines.append(f'int u{unit}_sum(int x) {{ shared_counter++; return {total}; }}')
        path = folder / f'unit{unit}.c'
        path.write_text('\n'.join(lines) + '\n')
        sources.append(path)
        calls.append(f'u{unit}_sum(1)')

    declarations = ''.join(f'int u{unit}_sum(int x);\n' for unit in range(LTO_UNITS))
    sources[0].write_text('int shared_counter;\n' + declarations +
                          'int main(void) {\n    int total = ' + ' + '.join(calls) + ';\n'
                          '    return shared_counter == ' + str(LTO_UNITS) + ' ? total : -1;\n}\n')

    raw = folder / 'lto_many_units.raw'
    support.run([sys.executable, ROOT / 'tools/build-rom.py', *sources, '-O4', '-o', raw], timeout=300)
    rom = raw.with_suffix('.sfc')
    support.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])
    labels = {name.removeprefix('__id_'): int(address, 16)
              for address, name in re.findall(r'^al ([0-9A-Fa-f]+) \.(\S+)$',
                                              raw.with_suffix('.labels').read_text(), re.M)}

    # Each unit returns 30 * 1 plus 0 + 1 + ... + 29
    per_unit = LTO_FUNCTIONS + LTO_FUNCTIONS * (LTO_FUNCTIONS - 1) // 2
    support.emulate(rom, labels, LTO_UNITS * per_unit)


if __name__ == '__main__':
    main()
