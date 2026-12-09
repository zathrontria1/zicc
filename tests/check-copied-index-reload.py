"""A table entry stored to a scratch slot and copied into X is not reloaded from the slot.

One fixture runs in Mesen and as an MSVC host program, and every row must match a plain reference, including a
builder that steps the entry between reads. The strict IR backend must drop the sta z:s; tax; ...; ldx z:s reload
and the store that only fed it."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'copied-index-reload-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/copied_index_reload_cases.c').read_text()


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('copied_index_reload', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2', '/D__far=',
                 '/D__noinline=__declspec(noinline)', '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'copied_index_reload.s').read_text()
        row = body(assembly, 'build_row')

        # Each cell's entry goes straight from A into X, and only the loop's cell counter is read back,
        # once for each cell's grid read
        assert not re.search(r'^    sta z:\S+\n    tax$', row, re.M), row
        assert len(set(re.findall(r'^    ldx (z:\S+)$', row, re.M))) == 1, row

        # The row pointer stays in Y for every store; stepping the next row from rows + 1 would keep a
        # second pointer alive through the cell and store through it
        assert not re.search(r'^    sta \(', row, re.M), row

    print('PASS: entries copied into X are not reloaded from their slot, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
