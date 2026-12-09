"""Grid neighbour reads fold their constant offsets into the operand.

One fixture runs in Mesen and as an MSVC host program, and every result must match a plain reference. The strict IR
backend must read every neighbour of a queued pointer at a constant offset from Y, including the reads made before the
unconditional dereference that proves the pointer is in its object, and read a[cell - k] from the symbol minus k, while
a[cell + k] keeps its well-defined 16-bit wrap. A plain a[cell] read that always runs alongside keeps cell inside the
object, so near and ROM reads of a[cell + k] then take k in the operand, before or after that read. Eight word stores
that start with p[0] all take their offset in the operand, and the next block steps from p."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'neighbor-offsets-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/neighbor_offsets_cases.c').read_text()


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('neighbor_offsets', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2', '/D__far=',
                 '/D__noinline=__declspec(noinline)', '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'neighbor_offsets.s').read_text()
        flood = body(assembly, 'flood')
        back = body(assembly, 'step_back')
        forward = body(assembly, 'step_forward')

        # Every neighbour, before and after the proving p[0] read, is a constant offset from the pointer in X or Y
        for offset in ('$001F', '$0021', '$0040'):
            assert re.search(r'^    lda a:\%s,[xy]$' % offset, flood, re.M), flood

        assert not re.search(r'^    adc #\$00(1F|21)$', flood, re.M), flood

        # Steps back come straight off the symbol; a step forward still adds before indexing
        assert re.search(r'^    lda a:\.loword\(\S*grid-\$0001\),[xy]$', back, re.M), back
        assert re.search(r'^    lda a:\.loword\(\S*grid-\$0020\),[xy]$', back, re.M), back
        assert not re.search(r'\.loword\(\S*grid\+\$0020\),[xy]$', forward, re.M), forward

        # With a plain a[cell] read alongside, a step forward takes the displacement in the operand
        proved = body(assembly, 'step_forward_proved')
        window = body(assembly, 'rom_window')
        rom_forward = body(assembly, 'rom_forward')

        assert re.search(r'\.loword\(\S*grid\+\$0020\),[xy]$', proved, re.M), proved

        for offset in ('$0004', '$0006'):
            assert re.search(r'f:\S*weights\+\%s,x$' % offset, window, re.M), window

        assert len(re.findall(r'^    (asl|tax)', window, re.M)) <= 2, window
        assert not re.search(r'weights\+\$0002', rom_forward), rom_forward

        # The first store goes through p, so the others need no inx steps, and the next block is p + 16
        clear = body(assembly, 'clear_words')

        for offset in ('$0002', '$0008', '$000E'):
            assert re.search(r'^    st[az] a:\%s,x$' % offset, clear, re.M), clear

        assert not re.search(r'^    adc #\$000E$', clear, re.M), clear

    print('PASS: neighbour offsets fold into the operand where no 64K wrap can matter, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
