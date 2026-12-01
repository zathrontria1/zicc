"""User C names stay plain, compiler-owned names start with __, and ca65 words are escaped."""
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_COMPILER_CHECK_OUT', ROOT / 'logs/symbol-names-check'))
CA65 = Path(os.environ.get('CC65_BIN', 'C:/bin/cc65/bin')) / 'ca65.exe'
ZICC = ROOT / 'build/zicc.exe'


def header_words():
    text = (ROOT / 'src/headers/symbol_names.h').read_text()
    block = text.split('zicc_ca65_words[]', 1)[1].split('};', 1)[0]

    return set(re.findall(r'"([a-z]+)"', block))


def ca65_rejected_words():
    # Every one to three letter name is tried as a label, ca65 reports the ones it reads as syntax
    letters = 'abcdefghijklmnopqrstuvwxyz'
    words = [a for a in letters]
    words += [a + b for a in letters for b in letters]
    words += [a + b + c for a in letters for b in letters for c in letters]
    source = OUT / 'words.s'
    source.write_text('.setcpu "65816"\n' + ''.join(f'{word}:\n' for word in words))
    result = subprocess.run([str(CA65), '--cpu', '65816', '-o', str(OUT / 'words.o'), str(source)],
                            capture_output=True, text=True)
    bad_lines = {int(n) for n in re.findall(r'words\.s:(\d+): Error', result.stdout + result.stderr)}

    return {words[n - 2] for n in bad_lines if 2 <= n < len(words) + 2}


def compile_source(name, text, flags=()):
    source = OUT / f'{name}.c'
    asm = OUT / f'{name}.s'
    source.write_text(text)
    result = subprocess.run([str(ZICC), str(source), '-o', str(asm), '-I', str(ROOT / 'include'), *flags],
                            capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr
    obj = asm.with_suffix('.o')
    run = subprocess.run([str(CA65), '--cpu', '65816', '-o', str(obj), str(asm)], capture_output=True, text=True)
    assert run.returncode == 0, run.stdout + run.stderr

    return asm.read_text()


def main():
    OUT.mkdir(parents=True, exist_ok=True)

    # The escape list must be exactly what ca65 refuses
    rejected = ca65_rejected_words()
    listed = header_words()
    assert rejected == listed, (sorted(rejected - listed), sorted(listed - rejected))

    text = compile_source('names', '''
volatile int value;
volatile int a;
volatile int inc;
volatile int Lda;
volatile int _single;
static volatile int hidden;
static int helper(int x) { hidden = x; return hidden; }
int f(int x) { return helper(x) + a + inc + Lda + _single; }
int main(void) { value = f(3); return value; }
''')
    exports = set(re.findall(r'^\.export (\w+)', text, re.M))
    labels = set(re.findall(r'^(\w+):', text, re.M))

    for plain in ('main', 'value', '_single'):
        assert plain in labels, (plain, sorted(labels))

    for escaped in ('__id_a', '__id_inc', '__id_Lda', '__id_f'):
        assert escaped in labels, (escaped, sorted(labels))

    assert not {'a', 'inc', 'Lda', 'f'} & labels, sorted(labels)
    assert '__names__hidden' in labels, sorted(labels)

    # Whatever else the unit defines belongs to the compiler
    user = {'main', 'value', '_single', '__id_a', '__id_inc', '__id_Lda', '__id_f'}

    for name in sorted(labels | exports):
        if name in user:
            continue

        assert name.startswith('__'), name

    # A user-defined exit() in the same file must not be treated as an external noreturn call
    user_exit = compile_source('user_exit', '''
volatile int ran;
__noinline void exit(int code) { ran = code; }
int main(void) { exit(5); ran = 99; return ran; }
''')
    main_body = user_exit[user_exit.index('main:'):user_exit.index('__size_main')]
    assert '#$0063' in main_body, main_body
    assert 'jmp .loword(exit)' not in main_body, main_body

    # Interrupt promotion must include file-local statics and escaped ca65-word globals
    irq_asm = compile_source('irq_objects', '''
static volatile int ticks;
volatile int a;
volatile int pub;
__interrupt(nmi) void on_nmi(void) { ticks++; a++; pub++; }
int main(void) { return ticks + a + pub; }
''')
    sys.path.insert(0, str(ROOT / 'tools'))
    spec = importlib.util.spec_from_file_location('build_rom', ROOT / 'tools/build-rom.py')
    build_rom = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build_rom)
    candidates, _ = build_rom.interrupt_objects([(OUT / 'irq_objects.c', None, 'u0', 'app', irq_asm, None)])
    promoted = set(candidates.get('u0', {}))
    assert {'__irq_objects__ticks', '__id_a', 'pub'} <= promoted, promoted

    print('PASS symbol names: ca65 word list, plain user names, escaped words, __ ownership, exit override, irq promotion')


if __name__ == '__main__':
    sys.exit(main())
