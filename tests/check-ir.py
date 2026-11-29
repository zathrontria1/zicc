"""Compile and run standalone host C unit tests for src/ir/ passes."""

import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
IR_DIR = ROOT / 'src' / 'ir'
TEST_DIR = ROOT / 'tests' / 'ir'
BUILD_DIR = ROOT / 'build' / 'ir-unit-tests'


def main():
    ir_sources = sorted(IR_DIR.glob('*.c'))
    test_sources = sorted(TEST_DIR.glob('test_*.c'))

    if not test_sources:
        print('No IR unit tests found in tests/ir/', file=sys.stderr)
        return 1

    if BUILD_DIR.exists():
        shutil.rmtree(BUILD_DIR)

    BUILD_DIR.mkdir(parents=True, exist_ok=True)

    # Compile shared src/ir/*.c objects once for fast execution
    ir_objs = []

    for src in ir_sources:
        obj = BUILD_DIR / (src.stem + '.obj')
        cmd = [
            'cl', '/nologo', '/std:c17', '/W4', '/WX', '/O2',
            '/D_CRT_SECURE_NO_WARNINGS', '/c',
            f'/Fo:{obj}', str(src)
        ]

        if os.environ.get('VSCMD_ARG_TGT_ARCH', '').lower() != 'x64':
            cmd = ['cmd', '/d', '/c', 'call tools\\msvc-env.cmd >nul && ' + subprocess.list2cmdline(cmd)]

        result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)

        if result.returncode != 0:
            print(f'Failed compiling {src.name}:\n{result.stdout}{result.stderr}', file=sys.stderr)
            return result.returncode

        ir_objs.append(obj)

    passed = 0

    for test_src in test_sources:
        exe = BUILD_DIR / (test_src.stem + '.exe')
        obj = BUILD_DIR / (test_src.stem + '.obj')
        cmd = [
            'cl', '/nologo', '/std:c17', '/W4', '/WX', '/O2',
            '/D_CRT_SECURE_NO_WARNINGS',
            f'/Fo:{obj}', f'/Fe:{exe}',
            str(test_src)
        ] + [str(o) for o in ir_objs]

        if os.environ.get('VSCMD_ARG_TGT_ARCH', '').lower() != 'x64':
            cmd = ['cmd', '/d', '/c', 'call tools\\msvc-env.cmd >nul && ' + subprocess.list2cmdline(cmd)]

        result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)

        if result.returncode != 0:
            print(f'Failed building {test_src.name}:\n{result.stdout}{result.stderr}', file=sys.stderr)
            return result.returncode

        run = subprocess.run([str(exe)], cwd=ROOT, capture_output=True, text=True)

        if run.returncode != 0:
            print(f'FAIL {test_src.name}:\n{run.stdout}{run.stderr}', file=sys.stderr)
            return run.returncode

        print(run.stdout.strip())
        passed += 1

    shutil.rmtree(BUILD_DIR, ignore_errors=True)
    print(f'IR unit tests passed: {passed}/{len(test_sources)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
