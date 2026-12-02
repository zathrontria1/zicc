"""Exercise bank-bounded memory transfers and their public calling conventions."""
import importlib.util
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler', ROOT / 'tests/check-compiler.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'memory-functions-check'
c.OUT.mkdir(parents=True, exist_ok=True)

SOURCE = r"""
#include <string.h>

unsigned char near_source[300], near_destination[300];
volatile unsigned count = 257;

__noinline void *near_copy(void *destination, const void *source, unsigned n)
{
    return memcpy(destination, source, n);
}

__noinline void pattern(unsigned char * __far p, unsigned long n)
{
    unsigned long i;

    for (i = 0; i < n; ++i) {
        p[i] = (unsigned char)(i * 13UL + 19UL);
    }
}

__noinline int verify(const unsigned char * __far p, unsigned long n, unsigned long offset)
{
    unsigned long i;

    for (i = 0; i < n; ++i) {
        if (p[i] != (unsigned char)((i + offset) * 13UL + 19UL)) {
            return 1;
        }
    }

    return 0;
}

int main(void)
{
    unsigned i;
    unsigned long n;
    unsigned char * __far low = (unsigned char * __far)0x7e4000UL;
    unsigned char * __far edge = (unsigned char * __far)0x7efff0UL;
    unsigned char * __far high = (unsigned char * __far)0x7f1000UL;
    unsigned char * __far bank = (unsigned char * __far)0x7f0000UL;

    if (memcpy(0, 0, 0) || memmove(0, 0, 0) || memset(0, 7, 0)) {
        return 17;
    }

    if (far_memcpy(0, 0, 0) || far_memmove(0, 0, 0) || far_memset(0, 7, 0)) {
        return 1;
    }

    for (i = 0; i < 300; ++i) {
        near_source[i] = (unsigned char)i;
    }

    if (near_copy(near_destination, near_source, count) != near_destination) {
        return 2;
    }

    for (i = 0; i < count; ++i) {
        if (near_destination[i] != near_source[i]) {
            return 3;
        }
    }

    if (near_copy(near_destination, near_source, 0) != near_destination) {
        return 4;
    }

    pattern(edge, 257UL);

    if (near_copy(near_destination, (const void *)0xfff0U, count) != near_destination ||
        verify(near_destination, count, 0)) {
        return 23;
    }

    // Independently crossing source and destination, and exact source endings
    for (i = 0; i < 7; ++i) {
        n = i == 0 ? 0 : i == 1 ? 1 : i == 2 ? 3 : i == 3 ? 16 :
            i == 4 ? 17 : i == 5 ? 257 : 4097;
        pattern(edge, n);
        high[-1] = 0x6b;
        high[n] = 0x6b;

        if (far_memcpy(high, edge, n) != high || verify(high, n, 0)) {
            return 5;
        }

        if (high[-1] != 0x6b || high[n] != 0x6b) {
            return 18;
        }

        pattern(high, n);
        edge[-1] = 0x6b;
        edge[n] = 0x6b;

        if (far_memcpy(edge, high, n) != edge || verify(edge, n, 0)) {
            return 6;
        }

        if (edge[-1] != 0x6b || edge[n] != 0x6b) {
            return 19;
        }

        if (far_memset(edge, 0x1a5, n) != edge) {
            return 7;
        }

        if (edge[-1] != 0x6b || edge[n] != 0x6b) {
            return 20;
        }

        for (unsigned long j = 0; j < n; ++j) {
            if (edge[j] != 0xa5) {
                return 8;
            }
        }
    }

    // One full-bank chunk followed by another chunk, including low-byte fill
    for (i = 0; i < 3; ++i) {
        n = i == 0 ? 65535UL : i == 1 ? 65536UL : 65537UL;
        unsigned char * __far destination = i == 2 ? low : bank;

        if (far_memset(destination, 0x17b, n) != destination) {
            return 9;
        }

        for (unsigned long j = 0; j < n; ++j) {
            if (destination[j] != 0x7b) {
                return 10;
            }
        }
    }

    // Both cursors cross at different positions, with overlap in each direction
    pattern(low, 80032UL);

    if (far_memmove(low + 17, low, 80000UL) != low + 17 ||
        verify(low + 17, 80000UL, 0)) {
        return 11;
    }

    if (far_memmove(low, low + 17, 80000UL) != low || verify(low, 80000UL, 0)) {
        return 12;
    }

    if (far_memmove(low, low, 80000UL) != low || verify(low, 80000UL, 0)) {
        return 13;
    }

    // ROM supplies a disjoint full-bank source without overwriting the stack
    if (far_memcpy(bank, (const void * __far)0xc00000UL, 65536UL) != bank) {
        return 14;
    }

    for (unsigned long j = 0; j < 65536UL; ++j) {
        if (bank[j] != ((const volatile unsigned char * __far)0xc00000UL)[j]) {
            return 15;
        }
    }

    // Large disjoint ROM copy crosses both cursors at different positions
    if (far_memcpy(low, (const void * __far)0xc0fff0UL, 80000UL) != low) {
        return 21;
    }

    for (unsigned long j = 0; j < 80000UL; ++j) {
        if (low[j] != ((const volatile unsigned char * __far)0xc0fff0UL)[j]) {
            return 22;
        }
    }

    // Disjoint move ending exactly at a destination bank boundary
    pattern(low, 16384UL);

    if (far_memmove((void * __far)0x7ec000UL, low, 16384UL) !=
        (void * __far)0x7ec000UL || verify((void * __far)0x7ec000UL, 16384UL, 0)) {
        return 16;
    }

    return 0;
}
"""

_, rom, labels = c.compile_case('memory-functions', SOURCE,
                                flags=['--ir-verify'], extra_objects=[ROOT / 'build/libc.a'])
print(c.emulate(rom, labels, 0))
assembly = rom.with_suffix('.s').read_text()
body = assembly.split('near_copy:\n', 1)[1].split('__size_near_copy', 1)[0]
assert '__zicc_memcpy_near' in body, body

# The staged linker changes runtime calls to JSL/RTL and moves stack arguments
raw = c.OUT / 'memory-functions-long.raw'
c.run([sys.executable, ROOT / 'tools/build-rom.py', rom.with_suffix('.c'),
       '--stage', '4', '-o', raw], timeout=120)
long_rom = raw.with_suffix('.sfc')
c.run([ROOT / 'build/romtool.exe', raw, long_rom, ROOT / 'tests/title.txt'])
long_labels = {name: int(address, 16) for address, name in
               re.findall(r'^al ([0-9A-Fa-f]+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
print(c.emulate(long_rom, long_labels, 0))

# Runtime imports must discover providers without an application far-memory call
for function in ('memcpy', 'memmove', 'near_copy'):
    source = c.OUT / f'provider-{function}.c'
    source.write_text(r"""
#include <string.h>
unsigned char destination[64];
volatile unsigned count = 33;
__noinline void *near_copy(void *d, const void *s, unsigned n)
{
    return memcpy(d, s, n);
}
int main(void)
{
    unsigned char * __far edge = (unsigned char * __far)0x7efff0UL;
    unsigned i;

    for (i = 0; i < 33; ++i) {
        edge[i] = (unsigned char)(i + 19);
    }

    if (FUNCTION(destination, SOURCE, count) != destination) {
        return 1;
    }

    for (i = 0; i < 33; ++i) {
        if (destination[i] != (unsigned char)(i + 19)) {
            return 2;
        }
    }

    return 0;
}
""".replace('FUNCTION', function).replace('SOURCE',
            '(const void *)0xfff0U' if function == 'near_copy' else 'edge'))

    for stage in (1, 4):
        raw = c.OUT / f'provider-{function}-stage{stage}.raw'
        c.run([sys.executable, ROOT / 'tools/build-rom.py', source,
               '--stage', str(stage), '-o', raw], timeout=120)
        rom = raw.with_suffix('.sfc')
        c.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])
        labels = {name: int(address, 16) for address, name in
                  re.findall(r'^al ([0-9A-Fa-f]+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
        assert 'far_memcpy' in labels, labels
        assert 'far_malloc' not in labels, labels
        print(c.emulate(rom, labels, 0))

(c.OUT / 'results.json').write_text(json.dumps({'near': 'PASS', 'long': 'PASS',
    'crossings': 'PASS', 'large_counts': 'PASS', 'overlap': 'PASS',
    'transitive_providers': 'PASS'}) + '\n')
