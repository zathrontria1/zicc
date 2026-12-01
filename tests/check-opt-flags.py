"""Verify -O0..4 presets, discrete overrides, --loop-unroll, --lut-synthesis, and CRC LUT matching."""

import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('support', Path(__file__).with_name('check-compiler.py'))
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

COMPILER = ROOT / 'build' / 'zicc.exe'
BUILD_ROM = ROOT / 'tools' / 'build-rom.py'
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'opt-flags-check'

TEST_SOURCE = r"""
#include <stdint.h>

static uint8_t sample_msg[9] = { '1', '2', '3', '4', '5', '6', '7', '8', '9' };

// MSB-first CRC-16/CCITT-FALSE (poly 0x1021, init 0xFFFF -> 0x29B1)
uint16_t crc16_msb_if(const uint8_t *data, uint16_t len)
{
    uint16_t crc = 0xFFFFu;
    uint16_t i;

    for (i = 0; i < len; ++i) {
        uint8_t bit;

        crc ^= (uint16_t)data[i] << 8;

        for (bit = 0; bit < 8; ++bit) {
            if (crc & 0x8000u) {
                crc = (uint16_t)((crc << 1) ^ 0x1021u);
            } else {
                crc = (uint16_t)(crc << 1);
            }
        }
    }

    return crc;
}

// Reflected LSB-first CRC-16/MODBUS (poly 0xA001, init 0xFFFF -> 0x4B37)
uint16_t crc16_reflected_if(const uint8_t *data, uint16_t len)
{
    uint16_t crc = 0xFFFFu;
    uint16_t i;

    for (i = 0; i < len; ++i) {
        uint8_t bit;

        crc ^= (uint16_t)data[i];

        for (bit = 0; bit < 8; ++bit) {
            if (crc & 1u) {
                crc = (uint16_t)((crc >> 1) ^ 0xA001u);
            } else {
                crc = (uint16_t)(crc >> 1);
            }
        }
    }

    return crc;
}

// Reflected LSB-first CRC-16/MODBUS using branchless mask spelling
uint16_t crc16_reflected_mask(const uint8_t *data, uint16_t len)
{
    uint16_t crc = 0xFFFFu;
    uint16_t i;

    for (i = 0; i < len; ++i) {
        uint8_t bit;

        crc ^= (uint16_t)data[i];

        for (bit = 0; bit < 8; ++bit) {
            uint16_t mask = (uint16_t)(0u - (crc & 1u));

            crc = (uint16_t)((crc >> 1) ^ (mask & 0xA001u));
        }
    }

    return crc;
}

// Reflected LSB-first CRC-32 (poly 0xEDB88320, init 0xFFFFFFFF, final XOR -> 0xCBF43926)
uint32_t crc32_reflected_ternary(const uint8_t *data, uint16_t len)
{
    uint32_t crc = 0xFFFFFFFFUL;
    uint16_t i;

    for (i = 0; i < len; ++i) {
        uint8_t bit;

        crc ^= (uint32_t)data[i];

        for (bit = 0; bit < 8; ++bit) {
            crc = (crc & 1UL) ? ((crc >> 1) ^ 0xEDB88320UL) : (crc >> 1);
        }
    }

    return crc ^ 0xFFFFFFFFUL;
}

// Small constant-base shift (candidate for small shift LUT)
uint16_t bit_mask_small(uint16_t n)
{
    return (uint16_t)(1u << (n & 7u));
}

int main(void)
{
    volatile uint16_t len = 9u;
    volatile uint16_t n = 5u;

    if (crc16_msb_if(sample_msg, len) != 0x29B1u) {
        return 1;
    }

    if (crc16_reflected_if(sample_msg, len) != 0x4B37u) {
        return 2;
    }

    if (crc16_reflected_mask(sample_msg, len) != 0x4B37u) {
        return 3;
    }

    if (crc32_reflected_ternary(sample_msg, len) != 0xCBF43926UL) {
        return 4;
    }

    if (bit_mask_small(n) != 32u) {
        return 5;
    }

    return 0;
}
"""


def compile_asm(source_path, asm_path, flags):
    cmd = [str(COMPILER), str(source_path), '-o', str(asm_path), '-I', str(ROOT / 'include'),
           '--ir-verify', *flags]
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)

    if res.returncode != 0:
        raise RuntimeError(f'zicc failed for {flags}:\n{res.stdout}\n{res.stderr}')

    return asm_path.read_text(encoding='ascii')


def extract_function(asm, name):
    marker = f'_{name}:'
    start = asm.find(marker)

    if start < 0:
        raise AssertionError(f'missing function {name} in assembly')

    end = asm.find('\n.proc ', start + 1)

    if end < 0:
        end = asm.find('\n.segment ', start + 1)

    return asm[start:end if end > 0 else len(asm)]


def check_assembly(source_path):
    # -O0 and -O1 must not synthesize any ROM LUTs
    for level in ('-O0', '-O1'):
        asm = compile_asm(source_path, OUT / f'opt_{level[1:]}.s', [level])
        assert 'crc_feedback' not in asm, f'{level} unexpectedly emitted crc_feedback'
        assert 'crc_reflected' not in asm, f'{level} unexpectedly emitted crc_reflected'
        assert 'shift_' not in asm, f'{level} unexpectedly emitted shift table'

    # -O2 enables small LUTs (shift) but omits large 256-entry CRC LUTs
    asm_o2 = compile_asm(source_path, OUT / 'opt_O2.s', ['-O2'])
    assert 'crc_feedback' not in asm_o2, '-O2 unexpectedly emitted crc_feedback'
    assert 'crc_reflected' not in asm_o2, '-O2 unexpectedly emitted crc_reflected'
    assert 'shift_' in asm_o2, '-O2 did not emit small shift LUT'

    # -O3 enables all LUTs including MSB-first and reflected CRC variants
    asm_o3 = compile_asm(source_path, OUT / 'opt_O3.s', ['-O3'])
    assert 'crc_feedback' in asm_o3, '-O3 did not emit MSB-first crc_feedback LUT'
    assert asm_o3.count('crc_reflected') >= 3, (
        '-O3 did not emit reflected CRC LUTs for all reflected spellings'
    )
    assert 'shift_' in asm_o3, '-O3 did not emit small shift LUT'

    # Explicit --no-lut-synthesis overrides -O3 regardless of order
    for tag, flags in (
        ('o3_nolut', ['-O3', '--no-lut-synthesis']),
        ('nolut_o3', ['--no-lut-synthesis', '-O3']),
        ('o3_lut_off', ['-O3', '--lut-synthesis=off']),
    ):
        asm = compile_asm(source_path, OUT / f'{tag}.s', flags)
        assert 'crc_feedback' not in asm, f'{flags} unexpectedly emitted crc_feedback'
        assert 'crc_reflected' not in asm, f'{flags} unexpectedly emitted crc_reflected'
        assert 'shift_' not in asm, f'{flags} unexpectedly emitted shift LUT'

    # Explicit --no-loop-unroll overrides -O3 regardless of order (prevents 8-step CRC chain)
    for tag, flags in (
        ('o3_nounroll', ['-O3', '--no-loop-unroll']),
        ('nounroll_o3', ['--no-loop-unroll', '-O3']),
        ('o3_unroll_off', ['-O3', '--loop-unroll=off']),
    ):
        asm = compile_asm(source_path, OUT / f'{tag}.s', flags)
        assert 'crc_feedback' not in asm, f'{flags} unexpectedly unrolled and emitted crc_feedback'
        assert 'crc_reflected' not in asm, f'{flags} unexpectedly unrolled and emitted crc_reflected'

    # -O4 single-file compiles cleanly
    compile_asm(source_path, OUT / 'opt_O4.s', ['-O4'])


def check_runtime(source_path):
    configs = [
        ('O0', ['-O0']),
        ('O1', ['-O1']),
        ('O2', ['-O2']),
        ('O3', ['-O3']),
        ('O3_no_unroll', ['-O3', '--no-loop-unroll']),
        ('O3_no_lut', ['-O3', '--no-lut-synthesis']),
        ('O3_no_both', ['-O3', '--no-loop-unroll', '--no-lut-synthesis']),
    ]

    for tag, flags in configs:
        rom_path = OUT / f'runtime_{tag}.sfc'
        cmd = [sys.executable, str(BUILD_ROM), str(source_path), '-o', str(rom_path), *flags]
        res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)

        if res.returncode != 0:
            raise RuntimeError(f'build-rom failed for {tag}:\n{res.stdout}\n{res.stderr}')

        labels = {}

        for line in rom_path.with_suffix('.labels').read_text(encoding='ascii').splitlines():
            parts = line.split()

            if len(parts) == 3 and parts[0] == 'al':
                name = parts[2].lstrip('.')
                addr = int(parts[1], 16)
                labels[name] = addr

                if name.startswith('_'):
                    labels[name[1:]] = addr

        support.emulate(rom_path, labels, expected_return=0, embedded=True)


def main():
    if OUT.exists():
        shutil.rmtree(OUT)

    OUT.mkdir(parents=True, exist_ok=True)
    source_path = OUT / 'opt_flags_test.c'
    source_path.write_text(TEST_SOURCE, encoding='ascii')

    check_assembly(source_path)
    check_runtime(source_path)
    print('opt-flags check passed')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
