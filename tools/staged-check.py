"""Build a test once, run its workers separately, then collect their output."""
import argparse
from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import mesen_core
import run_cache


SCRIPTS = (
    'time', 'interrupts', 'assembly-render', 'scalar-values', 'far-loop-interrupts',
    'assembly-match', 'assembly-rounded', 'literal-copies', 'dp-counters', 'loop-unroll',
)


def location(script):
    # Read OUT without importing a test that might start building fixtures
    match = re.search(r"OUT\s*=.*?\.resolve\(\)\s*/\s*'([^']+)'", script.read_text())

    if not match:
        raise ValueError(f'Cannot find the output directory in {script}')

    return Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / match[1]


def fixture_hashes(out):
    return {
        str(path.relative_to(out)): run_cache.file_sha256(path)
        for path in out.rglob('*') if path.suffix in ('.sfc', '.labels', '.dll')
    }


def placeholder(index):
    return f'__ZICC_QUEUED_{index:04d}__'


def record_workers(script, out, manifest):
    workers = []
    original_run = subprocess.run
    original_argv = sys.argv

    def capture(command, *args, **kwargs):
        command = list(map(str, command))

        # Run build tools now. Only calls back into this script go on the queue
        if len(command) < 2 or Path(command[1]).resolve() != script:
            return original_run(command, *args, **kwargs)

        index = len(workers)
        workers.append(dict(index=index, command=command, timeout=kwargs.get('timeout', 60),
                            cwd=str(kwargs.get('cwd', ROOT))))
        return subprocess.CompletedProcess(command, 0, placeholder(index), '')

    subprocess.run = capture
    sys.argv = [str(script)]

    try:
        runpy.run_path(str(script), run_name='__main__')
    finally:
        subprocess.run = original_run
        sys.argv = original_argv

    assert workers, 'no independent workers recorded'
    results = out / 'results.json'
    template = json.loads(results.read_text())
    results.unlink()
    setup = dict(run_id=uuid.uuid4().hex, workers=workers, template=template, fixtures=fixture_hashes(out))
    manifest.write_text(json.dumps(setup, indent=2))


def run_worker(script, out, setup, index):
    item = setup['workers'][index]
    home = out / 'queue-workers' / str(index)
    home.mkdir(parents=True, exist_ok=True)
    cmd = item['command']
    can_inprocess = (
        not mesen_core.dll_started
        and len(cmd) > 1
        and Path(cmd[1]).resolve() == script
        and Path(item['cwd']).resolve() == Path.cwd().resolve()
    )

    if can_inprocess:
        stdout_buf = io.StringIO()
        stderr_buf = io.StringIO()
        saved_argv = sys.argv
        exit_code = 0

        try:
            sys.argv = list(map(str, cmd[1:]))
            with redirect_stdout(stdout_buf), redirect_stderr(stderr_buf):
                runpy.run_path(str(script), run_name='__main__')
        except SystemExit as exc:
            if exc.code in (None, 0):
                exit_code = 0
            elif isinstance(exc.code, int):
                exit_code = exc.code
            else:
                stderr_buf.write(f'{exc.code}\n')
                exit_code = 1
        finally:
            sys.argv = saved_argv

        stdout_text = stdout_buf.getvalue()
        stderr_text = stderr_buf.getvalue()
        assert exit_code == 0, stdout_text + stderr_text
    else:
        result = subprocess.run(
            cmd, cwd=item['cwd'], timeout=max(60, item['timeout']),
            capture_output=True, text=True, creationflags=subprocess.CREATE_NO_WINDOW,
        )

        assert result.returncode == 0, result.stdout + result.stderr
        stdout_text = result.stdout
        stderr_text = result.stderr

    report = dict(run_id=setup['run_id'], worker=item, stdout=stdout_text)
    (home / 'report.json').write_text(json.dumps(report))

    if stderr_text:
        print(stderr_text, file=sys.stderr, end='', flush=True)

    print(stdout_text, flush=True)


def collect(setup, out):
    reports = []

    for item in setup['workers']:
        path = out / 'queue-workers' / str(item['index']) / 'report.json'
        report = json.loads(path.read_text())

        if report['run_id'] != setup['run_id'] or report['worker'] != item:
            raise ValueError(f'Stale or mismatched worker report in {path}')

        reports.append(report)

    def restore(value):
        if isinstance(value, dict):
            return {key: restore(child) for key, child in value.items()}

        if isinstance(value, list):
            return [restore(child) for child in value]

        if isinstance(value, str):
            for index, report in enumerate(reports):
                value = value.replace(placeholder(index), report['stdout'])

        return value

    results = restore(setup['template'])
    results['queue_workers'] = reports
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('script', choices=SCRIPTS)
    parser.add_argument('--setup', action='store_true')
    parser.add_argument('--list-workers', action='store_true')
    parser.add_argument('--collect', action='store_true')
    parser.add_argument('--worker', type=int)
    parser.add_argument('--worker-range', type=int, nargs=2, metavar=('FIRST', 'LAST'))
    args = parser.parse_args()
    script = (ROOT / f'tests/check-{args.script}.py').resolve()
    out = location(script)
    manifest = out / 'queue-setup.json'
    os.environ['ZICC_LOGS_DIR'] = str(out.parent)

    if args.list_workers:
        print(json.dumps(json.loads(manifest.read_text())['workers']))
        return

    if args.setup:
        record_workers(script, out, manifest)
        return

    setup = json.loads(manifest.read_text())
    assert fixture_hashes(out) == setup['fixtures'], 'fixtures changed after setup'

    if args.worker_range is not None:
        first, last = args.worker_range

        for index in range(first, last + 1):
            run_worker(script, out, setup, index)

    elif args.worker is not None:
        run_worker(script, out, setup, args.worker)
    elif args.collect:
        collect(setup, out)
        print('PASS collected', len(setup['workers']), args.script, 'workers')
    else:
        parser.error('select a stage')


if __name__ == '__main__':
    main()
