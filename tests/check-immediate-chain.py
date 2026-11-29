"""Back to back immediate adds and subtracts become one operation.

One fixture runs in Mesen and as an MSVC host program, and every result must match plain C.
The strict IR backend must fold the constant after a signed shift into the shift's own
subtract, so no sec and sbc pair follows another immediate subtract or add."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'immediate-chain-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/immediate_chain_cases.c').read_text()


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('immediate_chain', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'immediate_chain.s').read_text()

        for name in ('shift_minus', 'shift_plus', 'shift_both', 'two_adds'):
            test = body(assembly, name)
            chained = re.search(r'^    (sec|clc)\n    (sbc|adc) #\S+\n    (sec|clc)\n    (sbc|adc) #', test, re.M)
            assert not chained, test

        # The shift's own subtract absorbs the constant
        assert re.search(r'^    eor #\$0800\n    sec\n    sbc #\$0880$', body(assembly, 'shift_minus'), re.M), assembly

    print('PASS: chained immediate adds and subtracts fold into one operation, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
