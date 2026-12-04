"""Call sites and flags from Dragon's lizardman combat analysis.

One fixture runs in Mesen and as an MSVC host program, and every result must match a plain C
computation. The IR backend must inline a hit test whose other arguments are literals, inline a
wrapper no bigger than its call even in a crowded caller, read near objects passed through a far
parameter with near addressing, index low RAM tables straight off the symbol, test flags again
where they are used instead of storing 0/1, leave out an unused forced-inline helper, and put
table lookups inside a loop over several arrays on Y."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'call-sites-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/call_site_cases.c').read_text()


def body(assembly, name):
    return assembly.split('\n' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('call_sites', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0)
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'call_sites.s').read_text()

        # The forced helper has no caller, so it has no body either
        assert not re.search(r'^__call_sites__unused_forced:', assembly, re.M), assembly

        # Both literal-argument hit tests expand in place
        hits = body(assembly, 'hits_for')
        assert 'hit_box)' not in hits.replace('; inlined call', ''), hits
        assert 'cmp #$0120' in hits and 'cmp #$0200' in hits, hits

        # The wrappers expand, and the near object is read without a bank-$7E long pointer
        crowded = body(assembly, 'crowded')
        assert not re.search(r'jsr \.loword\(__call_sites__depth_(first|of)\)', crowded), crowded
        assert '[__arith' not in crowded and '#$007E' not in crowded, crowded

        # Low RAM tables index straight off the symbol
        low = body(assembly, 'store_low')
        assert 'sta a:.loword(low_words),x' in low and 'sta a:.loword(low_bytes),x' in low, low

        # The kind tests run again where they are used, so no flag is made as 0/1
        flags = body(assembly, 'flags_later')
        assert not re.search(r'^    lda #\$000[01]$', flags, re.M), flags
        assert flags.count('cmp #$04') >= 2, flags

        # Table lookups inside a loop over several arrays use Y, leaving X to the loop
        shots = body(assembly, 'move_shots')
        assert 'adc a:.loword(row_starts),y' in shots, shots
        assert 'lda a:.loword(cell_walls),y' in shots, shots


if __name__ == '__main__':
    main()
