"""Build a fresh Windows SDK without changing the checkout's compiler or library."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / 'dist'
CACHE = ROOT / 'build/release-cache'
VERSION = re.search(r'#define ZICC_VERSION "([^"]+)"', (ROOT / 'src/headers/version.h').read_text())[1]
NAME = f'zicc-{VERSION}-windows-x64'
PYTHON = '3.14.11'
CC65 = '80ff9d3'
TOOLS = (
    'build-rom', 'run_cache', 'runtime_ram', 'application_wram', 'cartridge_sram',
    'interrupt_addressing', 'accumulator_width', 'zicc_worker', 'debug_symbols', 'launch_profiler',
)
CC65_FILES = {
    'bin/ca65.exe': 'd00563b113e34e1cd1b8def0de555fd606b73f72cd3f192d9e5f763306b7cec6',
    'bin/ld65.exe': '28555e164b7263ac9cff43ce142f5578c152e2e049df2b67e1340c4f1e8e8ed3',
    'bin/od65.exe': '7a5bfcf8c6d2d588af9e7c60f25a7a69513fd9e756fed8344f9b31363ec21f99',
    'asminc/longbranch.mac': '249f6e860e5eceac93646427b668ab2b5ead971f315f4f60c7283e22406eb66c',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(path, expected):
    if digest(path) != expected:
        raise SystemExit(f'{path} does not match the pinned SHA-256 {expected}')


def download(name, url, expected):
    path = CACHE / name

    if not path.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        print(f'Downloading {url}', flush=True)
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()

        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f'Unexpected SHA-256 for {url}')

        path.write_bytes(data)

    verify(path, expected)
    return path


def dependencies(sdk, cc65_bin):
    cc65 = sdk / 'internal/cc65'
    verify(cc65_bin / 'ar65.exe', '058bc739d26c8b832ba3fffc4dfb6f3023b91281b5a18270d886e41fd1b81b6b')

    for relative, expected in CC65_FILES.items():
        source = cc65_bin / Path(relative).name if relative.startswith('bin/') else cc65_bin.parent / relative
        verify(source, expected)
        target = cc65 / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)

    notice = download('cc65.txt', f'https://raw.githubusercontent.com/cc65/cc65/{CC65}/LICENSE',
                      '8e87ae93bbc45dbe3def75c8b20ba2905b052ddf766fe61d55b8e16a807d57f3')
    shutil.copyfile(notice, cc65 / 'LICENSE')
    (cc65 / 'VERSION').write_text(CC65 + '\n')

    name = f'python-{PYTHON}-embed-amd64.zip'
    archive = download(name, f'https://www.python.org/ftp/python/{PYTHON}/{name}',
                       '52b9775fe08eb7344068fb2ea161482cd78fdccbbe921603271cd60aaaec5964')
    python = sdk / 'internal/python'

    with zipfile.ZipFile(archive) as package:
        package.extractall(python)

    # Keep imports isolated from the current directory and system Python
    (python / 'python314._pth').write_text('python314.zip\n.\n../../tools\n')


def build_host(work, cc65_bin):
    # Reuse the standard Make rules in a clean tree with the default float ABI
    paths = subprocess.check_output(['git', 'ls-files', '-z', '--', 'src', 'include', 'runtime',
                                     'assets/console', 'linker'], cwd=ROOT)
    inputs = set(paths.decode('utf-8').split('\0')[:-1])
    inputs.update(('src/headers/version.h', 'runtime/ieee32/decimal-members.txt', 'Makefile',
                   'samples/input.txt', 'tools/build-compiler.cmd', 'tools/msvc.cmd',
                   'tools/build-romtool.cmd', 'tools/romtool.c', 'tools/build-console-font.py'))

    for name in sorted(inputs):
        (work / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, work / name)

    subprocess.run(['rc', '/nologo', '/fo', work / 'version.res', ROOT / 'tools/sdk-version.rc'],
                   cwd=ROOT, check=True)
    env = dict(os.environ, LINK='version.res', CC65_BIN=cc65_bin.as_posix())

    for key in ('MAKEFLAGS', 'MFLAGS', 'MAKEOVERRIDES'):
        env.pop(key, None)

    subprocess.run([env.get('ZICC_MAKE', 'make'), '-s', 'all', 'BINARY64=0'],
                   cwd=work, env=env, check=True)
    subprocess.run(['cl', '/nologo', '/std:c17', '/W4', '/WX', '/O2', '/MT',
                    '/Fe:bin/zicc-build.exe', ROOT / 'tools/sdk-launcher.c'],
                   cwd=work, env=env, check=True)


def assemble(work, sdk):
    cc65_bin = Path(os.environ.get('CC65_BIN', 'C:/bin/cc65/bin')).resolve()
    dependencies(sdk, cc65_bin)
    build_host(work, cc65_bin)

    for directory in ('bin', 'include', 'runtime', 'assets/console', 'linker'):
        shutil.copytree(work / directory, sdk / directory)

    (sdk / 'examples').mkdir()

    for name in ('hello.c', 'main.c', 'square.c', 'build.cmd'):
        shutil.copyfile(ROOT / 'samples/portable' / name, sdk / 'examples' / name)

    shutil.copyfile(ROOT / 'samples/minimal.c', sdk / 'examples/minimal.c')
    shutil.copyfile(ROOT / 'LICENSE', sdk / 'LICENSE')
    shutil.copyfile(ROOT / 'docs/windows-sdk.md', sdk / 'README.md')
    (sdk / 'docs/technical').mkdir(parents=True)

    for name in ('rom-allocation', 'libc', 'memory-functions', 'operations', 'source-lto',
                 'optimization-selection', 'dpage-pointer-access', 'inlining'):
        shutil.copyfile(ROOT / f'docs/technical/{name}.md', sdk / f'docs/technical/{name}.md')

    for name in ('operations', 'libc', 'rom-allocation', 'third-party'):
        shutil.copyfile(ROOT / f'docs/{name}.md', sdk / f'docs/{name}.md')

    (sdk / 'tools').mkdir()

    for name in TOOLS:
        shutil.copyfile(ROOT / f'tools/{name}.py', sdk / f'tools/{name}.py')

    (sdk / 'VERSION').write_text(VERSION + '\n')
    revision = subprocess.check_output(['git', 'describe', '--always', '--dirty'], cwd=ROOT, text=True).strip()
    (sdk / 'BUILD.txt').write_text(f'zicc {VERSION} ({revision})\ncc65 {CC65}\nCPython {PYTHON}\n')
    hashes = [f'{digest(path)}  {path.relative_to(sdk).as_posix()}\n'
              for path in sorted(sdk.rglob('*')) if path.is_file()]
    (sdk / 'SHA256SUMS').write_text(''.join(hashes), encoding='utf-8')


def main():
    DIST.mkdir(exist_ok=True)

    with tempfile.TemporaryDirectory(dir=ROOT / 'build', prefix='release-') as temp:
        work = Path(temp)
        sdk = work / NAME
        assemble(work, sdk)
        archive = Path(shutil.make_archive(str(work / NAME), 'zip', work, NAME))
        checksum = archive.with_suffix('.zip.sha256')
        checksum.write_text(f'{digest(archive)}  {archive.name}\n')
        archive.replace(DIST / archive.name)
        checksum.replace(DIST / checksum.name)
        print(DIST / archive.name)


if __name__ == '__main__':
    main()
