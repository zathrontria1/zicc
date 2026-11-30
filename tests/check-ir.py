"""Compile and run standalone host C unit tests for src/ir/ passes."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
IR_DIR = ROOT / 'src' / 'ir'
TEST_DIR = ROOT / 'tests' / 'ir'
BUILD_DIR = ROOT / 'build' / 'ir-unit-tests'


def _msvc_cmd(args):
    if os.environ.get('VSCMD_ARG_TGT_ARCH', '').lower() != 'x64':
        return ['cmd', '/d', '/c', 'call tools\\msvc-env.cmd >nul && ' + subprocess.list2cmdline(args)]
    return args


def main():
    ir_sources = sorted(IR_DIR.glob('*.c'))
    test_sources = sorted(TEST_DIR.glob('test_*.c'))

    if not test_sources:
        print('No IR unit tests found in tests/ir/', file=sys.stderr)
        return 1

    if BUILD_DIR.exists():
        shutil.rmtree(BUILD_DIR)

    BUILD_DIR.mkdir(parents=True, exist_ok=True)

    # Reuse fresh src/ir/*.obj from build/ when headers and sources match
    headers = list(IR_DIR.glob('*.h')) + list((ROOT / 'src' / 'headers').glob('*.h'))
    newest_header = max((h.stat().st_mtime_ns for h in headers), default=0)
    ir_objs = []
    compile_sources = []

    for src in ir_sources:
        prebuilt = ROOT / 'build' / (src.stem + '.obj')

        if (prebuilt.is_file() and
                prebuilt.stat().st_mtime_ns >= max(src.stat().st_mtime_ns, newest_header)):
            ir_objs.append(str(prebuilt))
        else:
            compile_sources.append(src)
            ir_objs.append(str(BUILD_DIR / (src.stem + '.obj')))

    compile_sources.extend(test_sources)

    # Compile needed objects and all tests/ir/test_*.c in one parallel cl /MP invocation
    compile_cmd = [
        'cl', '/nologo', '/MP', '/std:c17', '/W4', '/WX', '/O2',
        '/D_CRT_SECURE_NO_WARNINGS', '/c', f'/Fo:{BUILD_DIR}\\',
        *[str(src) for src in compile_sources],
    ]
    result = subprocess.run(_msvc_cmd(compile_cmd), cwd=ROOT, capture_output=True, text=True)

    if result.returncode != 0:
        print(f'Failed compiling IR unit test objects:\n{result.stdout}{result.stderr}', file=sys.stderr)
        return result.returncode

    def link_and_run(test_src):
        exe = BUILD_DIR / (test_src.stem + '.exe')
        obj = BUILD_DIR / (test_src.stem + '.obj')
        link_cmd = ['link', '/nologo', f'/OUT:{exe}', str(obj), *ir_objs]
        linked = subprocess.run(_msvc_cmd(link_cmd), cwd=ROOT, capture_output=True, text=True)

        if linked.returncode != 0:
            return test_src.name, linked.returncode, f'Failed linking {test_src.name}:\n{linked.stdout}{linked.stderr}'

        ran = subprocess.run([str(exe)], cwd=ROOT, capture_output=True, text=True)

        if ran.returncode != 0:
            return test_src.name, ran.returncode, f'FAIL {test_src.name}:\n{ran.stdout}{ran.stderr}'

        return test_src.name, 0, ran.stdout.strip()

    workers = min(len(test_sources), max(4, (os.cpu_count() or 1) - 2))
    passed = 0

    with ThreadPoolExecutor(max_workers=workers) as pool:
        for name, code, output in pool.map(link_and_run, test_sources):
            if code != 0:
                print(output, file=sys.stderr)
                return code

            print(output)
            passed += 1

    shutil.rmtree(BUILD_DIR, ignore_errors=True)
    print(f'IR unit tests passed: {passed}/{len(test_sources)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
