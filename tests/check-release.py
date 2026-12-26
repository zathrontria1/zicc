"""Exercise the extracted Windows SDK from a separate project with only Windows on PATH."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
release = runpy.run_path(str(ROOT / 'tools/package-windows.py'))
support = runpy.run_path(str(ROOT / 'tests/check-compiler.py'))
digest = release['digest']


def run(command, project, env, *, fails=False):
    result = subprocess.run(command, cwd=project, env=env, capture_output=True, text=True, timeout=120)

    if bool(result.returncode) != fails:
        raise AssertionError(f'{command} exited {result.returncode}\n{result.stdout}{result.stderr}')

    return result.stdout + result.stderr


def emulate(rom, symbol):
    labels = rom.with_suffix('.labels').read_text()
    address = int(re.search(rf'^al (\w+) \.{symbol}$', labels, re.M)[1], 16)
    script = rom.with_suffix('.lua')
    script.write_text(f"""
emu.addMemoryCallback(function()
    print("SDK reached {symbol}")
    emu.stop(0)
end, emu.callbackType.exec, {address}, {address})
""")
    mesen = support['mesen_executable'](rom.parent)
    result = support['run']([mesen, '--testRunner', '--doNotSaveSettings', '--timeout=30', rom, script],
                            cwd=rom.parent, timeout=45)
    assert f'SDK reached {symbol}' in result.stdout, result.stdout


def check_examples(sdk, project, env):
    builder = sdk / 'bin/zicc-build.exe'
    reference = project / 'reference'
    reference.mkdir()
    shutil.copytree(sdk / 'examples', project / 'sources')
    (project / 'sources/data.bin').write_bytes(bytes([9, 17, 42]))
    (project / 'sources/embed.c').write_text("""
#include <string.h>
#include <math.h>

static const unsigned char data[] = {
#embed "data.bin"
};
volatile double value;
volatile int count;

int main(void)
{
    count = strlen("Hello") + data[1];
    value = sqrt(value + count);

    while (1) {
    }
}
""")
    cases = [
        ('minimal', ['minimal.c'], [], None),
        ('hello world', ['hello.c'], ['--console'], 'HELLO WORLD'),
        ('multi', ['main.c', 'square.c'], ['--console', '-O4'], 'MULTI'),
        ('embed', ['embed.c'], ['--binary64'], 'EMBED'),
    ]

    for name, names, flags, title in cases:
        sources = [Path('sources') / filename for filename in names]
        rom = project / (name + '.sfc')
        options = ['--title', title] if title else []
        run([builder, *sources, *flags, *options, '-o', rom.name], project, env)
        manifest = json.loads(rom.with_suffix('.allocation.json').read_text())
        log = (Path(manifest['evidence']) / 'build.log').read_text(encoding='utf-8')
        assert manifest['sha256'] == digest(rom)
        assert manifest['source_lto'] == ('-O4' in flags)

        # The builder only invokes od65 when its own object reader needs help
        for tool in ('ca65', 'ld65'):
            assert str(sdk / f'internal/cc65/bin/{tool}.exe') in log, tool

        raw = reference / (name + '.raw.sfc')
        expected = reference / rom.name
        title_file = reference / 'title.txt'
        title_file.write_text(title or 'ZICC', encoding='ascii')
        run([sys.executable, '-B', ROOT / 'tools/build-rom.py', *sources, *flags, '-o', raw], project, None)
        run([ROOT / 'build/romtool.exe', raw, expected, title_file], project, None)
        assert rom.read_bytes() == expected.read_bytes(), name

        if name == 'minimal':
            run([builder, *sources, '--raw', '-o', 'test.raw'], project, env)
            assert (project / 'test.raw').read_bytes() == raw.read_bytes()
            emulate(rom, 'main')

        if name == 'hello world':
            emulate(rom, '__console_flush_done')

        print(f'{name} matched development ROM ({rom.stat().st_size} bytes)')


def check_sdk(sdk, project):
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(('ZICC_', 'PYTHON', 'CC65', 'CA65', 'LD65'))}
    env['PATH'] = str(Path(os.environ['SystemRoot']) / 'System32')
    env['PYTHONHOME'] = str(project / 'missing')
    builder = sdk / 'bin/zicc-build.exe'

    assert release['CC65'] in run([sdk / 'internal/cc65/bin/od65.exe', '--version'], project, env)

    for name in ('zicc', 'romtool', 'zicc-build'):
        version = run([sdk / f'bin/{name}.exe', '--version'], project, env)
        assert version.strip() == name + ' ' + release['VERSION'], version

    check_examples(sdk, project, env)
    previous = digest(project / 'minimal.sfc')
    (project / 'broken.c').write_text('int main(void) { return ; ??? }\n')
    message = run([builder, 'broken.c', '-o', 'minimal.sfc'], project, env, fails=True)
    assert 'broken.c' in message and 'Traceback' not in message, message
    message = run([builder, 'sources/minimal.c', '--title', 'X' * 22, '-o', 'minimal.sfc'],
                  project, env, fails=True)
    assert '21 printable' in message
    assert digest(project / 'minimal.sfc') == previous


def main():
    archive = ROOT / 'dist' / (release['NAME'] + '.zip')
    assert archive.with_suffix('.zip.sha256').read_text().split()[0] == digest(archive)

    with tempfile.TemporaryDirectory(dir=ROOT / 'build', prefix='sdk test ') as folder:
        project = Path(folder) / 'My Game'
        project.mkdir()
        sdk = Path(folder) / release['NAME']

        with zipfile.ZipFile(archive) as package:
            package.extractall(folder)

        files = {path for path in sdk.rglob('*') if path.is_file()}

        for line in (sdk / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
            expected, name = line.split('  ', 1)
            assert digest(sdk / name) == expected, name

        for path in files:
            path.chmod(stat.S_IREAD)

        try:
            check_sdk(sdk, project)
            assert files == {path for path in sdk.rglob('*') if path.is_file()}
        finally:
            for path in files:
                path.chmod(stat.S_IWRITE)

    print('Portable Windows SDK passed')


if __name__ == '__main__':
    main()
