"""Quoted #include and #embed search the includer's folder, then -iquote folders, then the system folder."""
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'include-search-check'
COMPILER = ROOT / 'build/zicc.exe'


def write(relative, text):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def compile_source(source, *flags):
    deps = source.with_suffix('.deps')
    result = subprocess.run([COMPILER, source, '-o', source.with_suffix('.s'), *flags,
                             '--dependencies', deps], capture_output=True, text=True, timeout=60)
    return result, deps


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    write('include/thing.h', '#include "other.h"\n#define THING 7\n')
    write('include/other.h', '#define OTHER 8\n')
    write('include/dup.h', '#define DUP 2\n')
    write('src/dup.h', '#define DUP 1\n')
    (OUT / 'include/blob.bin').write_bytes(bytes([0x5a, 0xa5, 0x3c]))
    source = write('src/main.c', '#include "thing.h"\n#include "dup.h"\n'
                   'const int values[] = {THING, OTHER, DUP};\n'
                   'const unsigned char blob[] = {\n#embed "blob.bin"\n};\n'
                   'int main(void) { return values[0] + blob[0]; }\n')

    # Siblings of a header found through -iquote resolve beside it; the includer's folder wins
    result, deps = compile_source(source, '-iquote', OUT / 'include')
    assert result.returncode == 0, result.stderr
    asm = source.with_suffix('.s').read_text()
    assert '$07,$00,$08,$00,$01,$00' in asm, 'quoted headers resolved in the wrong order'
    assert '$5A,$A5,$3C' in asm, 'quoted embed not found through -iquote'
    records = {(line[0], Path(line[2:]).resolve().relative_to(OUT).as_posix())
               for line in deps.read_text().splitlines()}
    expected = {('-', 'src/thing.h'), ('+', 'include/thing.h'), ('+', 'include/other.h'),
                ('+', 'src/dup.h'), ('-', 'src/blob.bin'), ('+', 'include/blob.bin')}
    assert expected <= records, records
    assert ('+', 'include/dup.h') not in records, records

    # Without -iquote the header is not found
    result, _ = compile_source(source)
    assert result.returncode != 0 and 'cannot open' in result.stderr, result.stderr

    # A quoted name falls back to the system folder, as an angled one would
    system = write('src/system.c', '#include "stdint.h"\nint main(void) { uint8_t x = 3; return x; }\n')
    result, _ = compile_source(system)
    assert result.returncode == 0, result.stderr
    print('PASS: quoted include/embed search order, -iquote, dependency records, system fallback')


if __name__ == '__main__':
    main()
