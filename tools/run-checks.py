"""Run the compiler tests. Use --suite to pick one group of tests.

The runner reuses saved emulator results when the inputs match. Use --no-cache
for a fresh emulator run. To skip groups whose inputs match their last passing
run, use --changed. The runner saves that record in logs/check/last-pass.json."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
import re
import os
from pathlib import Path
import shutil
import subprocess
import sqlite3
import sys
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
LOGS = Path('logs').resolve()
LOW_PRIORITY = getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0x00004000)
_transcript_lock = threading.Lock()
# Keep the original make-check order and every original command-line assertion
SUITES = [
    ('rom', ['powershell', '-NoProfile', '-ExecutionPolicy', 'Bypass', '-File', 'tests/check-rom.ps1']),
    ('sram', []),
    ('compiler', []),
    ('structs', []),
    ('members', []),
    ('initializers', []),
    ('scalar-homes', []),
    ('shared-elements', []),
    ('struct-cursors', []),
    ('frames', ['--compiler', 'build/zicc.exe', '--output', str(LOGS / 'frame-check'),
                '--expect-guards', '--expect-forwarding', '--expect-reloads', '--expect-small-frames']),
    ('prompt', []),
    ('scalar-runtime', []),
    ('integer-hardware', []),
    ('small-integers', ['--expect-widths']),
    ('divmod', []),
    ('wide-codegen', []),
    ('widened-products', []),
    ('word-expressions', ['--expect-planner']),
    ('array-codegen', []),
    ('indexed-words', []),
    ('indexed-loops', []),
    ('string-codegen', []),
    ('register-loops', []),
    ('indexed-byte-loops', []),
    ('byte-predicates', []),
    ('comparisons', []),
    ('strength', []),
    ('indexed-dpage', []),
    ('relax', []),
    ('decimal', []),
    ('codegen-optimizations', []),
    ('correlated-branches', []),
    ('opt-flags', []),
    ('overlay-codegen', []),
    ('ir', []),
]


_SHA256_CACHE = {}


def sha256(path):
    resolved = path.resolve()
    st = resolved.stat()
    key = (str(resolved), st.st_mtime_ns, st.st_size)
    digest = _SHA256_CACHE.get(key)
    if digest is None:
        digest = hashlib.sha256(resolved.read_bytes()).hexdigest()
        _SHA256_CACHE[key] = digest
    return digest


STATE = LOGS / 'check/last-pass.json'
# Every suite uses the built tools, runtime, linker scripts, headers, samples,
# test tools, and the external assembler, linker and emulators
GLOBAL_TREES = ['runtime', 'linker', 'include', 'samples', 'tools']
GLOBAL_FILES = ['Makefile', 'build/zicc.exe', 'build/romtool.exe', 'tests/title.txt']
EXTERNAL_FILES = ['C:/bin/cc65/bin/ca65.exe', 'C:/bin/cc65/bin/ld65.exe',
                  'C:/bin/Mesen/Mesen.exe', 'D:/dev/dragon/tools/mesen/MesenCore.dll']


def global_fingerprint():
    digest = hashlib.sha256()
    paths = [ROOT / name for name in GLOBAL_FILES] + [Path(name) for name in EXTERNAL_FILES]
    for tree in GLOBAL_TREES:
        paths += sorted(p for p in (ROOT / tree).rglob('*') if p.is_file() and '__pycache__' not in p.parts)
    for path in paths:
        digest.update(str(path.relative_to(ROOT) if path.is_relative_to(ROOT) else path).encode())
        digest.update(sha256(path).encode() if path.exists() else b'missing')
    return digest.hexdigest()


def suite_inputs(script):
    # Test scripts a suite runs or imports, and the fixtures they reference
    seen, pending = set(), [script]
    while pending:
        path = pending.pop()
        if path in seen or not path.exists():
            continue
        seen.add(path)
        if path.suffix not in {'.py', '.ps1'}:
            continue
        text = path.read_text(errors='replace')
        names = set(re.findall(r"tests/([\w./-]+\.[\w-]+)", text))
        names |= set(re.findall(r"with_name\(['\"]([\w.-]+\.[\w-]+)['\"]\)", text))
        names |= {name + '.py' for name in re.findall(r'^\s*(?:import|from)\s+(\w+)', text, re.M)}
        names |= {f'check-{name}.py' for name in re.findall(r"^\s*\('([\w-]+)', \d+\),$", text, re.M)}  # PARTS
        pending += [ROOT / 'tests' / name for name in names if (ROOT / 'tests' / name).exists()]
        samples = set(re.findall(r"samples/([\w./-]+\.[\w-]+)", text))
        pending += [ROOT / 'samples' / name for name in samples if (ROOT / 'samples' / name).exists()]
    return sorted(seen)


def suite_fingerprint(name, command, shared):
    script = ROOT / ('tests/check-rom.ps1' if name == 'rom' else f'tests/check-{name}.py')
    digest = hashlib.sha256((shared + json.dumps(command)).encode())
    extra = []
    if name == 'ir':
        for folder in (ROOT / 'src' / 'ir', ROOT / 'tests' / 'ir'):
            if folder.exists():
                extra += sorted(p for p in folder.rglob('*') if p.is_file())
    for path in suite_inputs(script) + extra:
        digest.update(str(path.relative_to(ROOT)).encode() + sha256(path).encode())
    return digest.hexdigest()


ALL_SUITE_NAMES = {name for name, _ in SUITES}


def git_head(root=None):
    base = ROOT if root is None else Path(root)

    if not (base / '.git').exists():
        return None

    try:
        result = subprocess.run(
            ['git', 'rev-parse', 'HEAD'],
            cwd=base, capture_output=True, text=True, timeout=15,
            creationflags=subprocess.CREATE_NO_WINDOW,
        )
    except (OSError, subprocess.SubprocessError):
        return None

    if getattr(result, 'returncode', 1) != 0:
        return None

    head = result.stdout.strip()
    return head or None


def git_changed_paths(root=None):
    base = ROOT if root is None else Path(root)

    if not (base / '.git').exists():
        return None

    try:
        result = subprocess.run(
            ['git', 'status', '--porcelain', '--untracked-files=normal'],
            cwd=base, capture_output=True, text=True, timeout=15,
            creationflags=subprocess.CREATE_NO_WINDOW,
        )
    except (OSError, subprocess.SubprocessError):
        return None

    if getattr(result, 'returncode', 1) != 0:
        return None

    paths = []

    for line in result.stdout.splitlines():
        if len(line) < 4:
            continue

        entry = line[3:].strip()

        if ' -> ' in entry:
            entry = entry.split(' -> ', 1)[1]

        entry = entry.strip('"').replace('\\', '/')

        if entry:
            paths.append(entry)

    return paths


def affected_suites(changed_paths):
    if not changed_paths:
        return None

    selected = set()
    suite_inputs_cache = None

    def _inputs_map():
        nonlocal suite_inputs_cache
        if suite_inputs_cache is None:
            suite_inputs_cache = {}
            for name, _ in SUITES:
                script = ROOT / ('tests/check-rom.ps1' if name == 'rom' else f'tests/check-{name}.py')
                suite_inputs_cache[name] = {
                    p.relative_to(ROOT).as_posix()
                    for p in suite_inputs(script) if p.is_relative_to(ROOT)
                }
        return suite_inputs_cache

    for raw in changed_paths:
        rel = raw.replace('\\', '/').lstrip('./')

        if not rel or rel.endswith('.md') or rel in {'.gitignore', 'handoff.md'}:
            continue

        if rel.startswith(('docs/', 'plan/', 'logs/', 'build/', 'unsloth-tmp/')):
            continue

        if rel == 'tests/check-rom.ps1':
            selected.add('rom')
            continue

        if rel == 'tests/test-check-runner.py':
            continue

        if rel.startswith('tests/ir/'):
            selected.add('ir')
            continue

        if rel.startswith('tests/wram/'):
            selected.add('compiler')
            continue

        if rel.startswith('tests/'):
            matched_suites = {name for name, paths in _inputs_map().items() if rel in paths}

            if matched_suites:
                selected.update(matched_suites)
                continue

            return set(ALL_SUITE_NAMES)

        if rel.startswith('samples/'):
            matched_suites = {name for name, paths in _inputs_map().items() if rel in paths}
            selected.update(matched_suites | {'rom', 'compiler'})
            continue

        if rel.startswith('runtime/ieee64/'):
            selected.add('compiler')
            continue

        if rel.startswith('runtime/ieee32/'):
            selected.update({'decimal', 'compiler', 'scalar-runtime', 'rom', 'prompt'})
            continue

        if rel.startswith('runtime/int64/'):
            selected.update({'compiler', 'wide-codegen', 'scalar-runtime', 'integer-hardware', 'divmod'})
            continue

        if rel.startswith('assets/'):
            selected.update({'rom', 'prompt', 'compiler'})
            continue

        # Compiler sources (src/), core runtime/, linker/, include/, tools/, Makefile affect all suites
        return set(ALL_SUITE_NAMES)

    return selected


def load_state():
    try:
        return json.loads(STATE.read_text())
    except (OSError, ValueError):
        return {}


def msvc_environment():
    if os.environ.get('VSCMD_ARG_TGT_ARCH', '').lower() == 'x64':
        return os.environ.copy(), 0
    result = subprocess.run(
        [os.environ.get('COMSPEC', 'cmd.exe'), '/d', '/c',
         'call tools\\msvc-env.cmd >nul && set'], cwd=ROOT,
        capture_output=True, text=True, timeout=120,
        creationflags=subprocess.CREATE_NO_WINDOW)
    if result.returncode:
        raise RuntimeError('MSVC environment initialization failed:\n' + result.stdout + result.stderr)
    env = dict(line.split('=', 1) for line in result.stdout.splitlines()
               if '=' in line and not line.startswith('='))
    if env.get('VSCMD_ARG_TGT_ARCH', '').lower() != 'x64':
        raise RuntimeError('MSVC initialization did not select the x64 host environment')
    return env, 1


def run_suite(name, command, env, output, started, *, suite=None):
    begin = time.perf_counter()
    error = None
    try:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,
                                creationflags=subprocess.CREATE_NO_WINDOW | LOW_PRIORITY)
        code, child_output = result.returncode, result.stdout
    except OSError as exc:
        error = str(exc)
        code, child_output = 1, error.encode('utf-8')
    elapsed = time.perf_counter() - begin
    log = output / ((suite or name) + '.log')
    header = f'[{name}] exit={code}\n{subprocess.list2cmdline(command)}\n'.encode()
    with _transcript_lock, log.open('ab') as stream:
        offset = stream.tell()
        stream.write(header)
        stream.write(child_output)
        stream.write(b'\n\n')
    failure_log = None
    if code and suite and name != suite:
        failure_log = output / (name + '.failure.log')
        with failure_log.open('wb') as stream:
            stream.write(header)
            stream.write(child_output)
    return dict(name=name, command=command, exit_code=code, error=error,
                start_seconds=begin - started, seconds=elapsed,
                log_offset=offset, log_length=len(header) + len(child_output),
                failure_log=str(failure_log) if failure_log else None,
                log=str(log.relative_to(ROOT)) if log.is_relative_to(ROOT) else str(log))


STAGED_PARTS = {
    'compiler': {'time', 'interrupts', 'assembly-render', 'scalar-values', 'far-loop-interrupts',
                 'assembly-match', 'assembly-rounded', 'literal-copies'},
    'strength': {'dp-counters', 'loop-unroll'},
}


def plan_tasks(commands, env, wanted_parts=None):
    tasks = []
    found_parts = set()

    def manifest(command, flag):
        result=subprocess.run(command+[flag],cwd=ROOT,env=env,capture_output=True,text=True,
                              check=True,timeout=60,creationflags=subprocess.CREATE_NO_WINDOW)
        return json.loads(result.stdout)

    # Fetch all suite manifests concurrently instead of serial subprocess startup
    manifest_queries = []
    for name, command in commands:
        if wanted_parts and name not in STAGED_PARTS:
            continue
        if name in STAGED_PARTS:
            manifest_queries.append((name, command, '--list-parts'))
            if name == 'compiler' and (not wanted_parts or 'banked-rom' in wanted_parts):
                manifest_queries.append(('banked-rom', [sys.executable, 'tests/check-banked-rom.py'], '--list-parts'))
        elif name == 'frames':
            manifest_queries.append((name, command, '--list-parts'))
        elif name == 'small-integers':
            manifest_queries.append((name, command, '--list-batches'))

    manifests = {}
    if len(manifest_queries) >= 2:
        with ThreadPoolExecutor(max_workers=min(len(manifest_queries), 8)) as pool:
            futures = {pool.submit(manifest, cmd, flag): key for key, cmd, flag in manifest_queries}
            for future, key in futures.items():
                manifests[key] = future.result()
    else:
        for key, cmd, flag in manifest_queries:
            manifests[key] = manifest(cmd, flag)

    for name,command in commands:
        # With --part, suites without parts have nothing to pick, so skip them
        if wanted_parts and name not in STAGED_PARTS:
            continue

        if name in STAGED_PARTS:
            parts = manifests[name]

            if not parts or len(set(parts)) != len(parts):
                raise RuntimeError('invalid part manifest')

            if wanted_parts:
                parts = [part for part in parts if part in wanted_parts]
                found_parts.update(parts)

            for part in parts:
                prefix = f'{name}-{part}'
                details = dict(suite=name, part=part)

                if name == 'compiler' and part == 'banked-rom':
                    base = [sys.executable, 'tests/check-banked-rom.py']

                    for child in manifests['banked-rom']:
                        tasks.append(dict(name=f'{prefix}-{child}', **details,
                                          command=base + ['--part', child]))

                    continue

                if name == 'compiler' and part == 'decimal-assembly':
                    base = [sys.executable, 'tests/check-decimal-assembly.py']
                elif part in STAGED_PARTS[name]:
                    base = [sys.executable, 'tools/staged-check.py', part]
                else:
                    part_env = {}

                    if name == 'compiler':
                        part_env['ZICC_COMPILER_CHECK_OUT'] = str(LOGS / 'compiler-check' / part)

                    tasks.append(dict(name=prefix, **details, command=command + ['--part', part],
                                      env=part_env))
                    continue

                tasks.append(dict(name=prefix + '-setup', **details, command=base + ['--setup'],
                                  expand=base, prefix=prefix))

        elif name=='frames':
            parts=manifests[name]
            children=[dict(name=name+'-'+part,suite=name,part=part,command=command+['--worker',part]) for part in parts]
            tasks+=children
            tasks.append(dict(name=name+'-collect',suite=name,command=command+['--collect'],
                              requires=[t['name'] for t in children],stage='collect'))
        elif name=='small-integers':
            batches=manifests[name]
            if not batches:raise RuntimeError('empty arithmetic manifest')
            uncached = env.get('ZICC_RUN_CACHE') == '0'
            chunk_size = 1 if uncached else 8
            grouped = {}
            order = []

            for item in batches:
                kind = item['kind']

                if kind not in grouped:
                    grouped[kind] = []
                    order.append(kind)

                grouped[kind].append(item['batch'])

            children = []

            for kind in order:
                nums = grouped[kind]

                for start in range(0, len(nums), chunk_size):
                    chunk = nums[start:start + chunk_size]
                    first_b, last_b = chunk[0], chunk[-1]
                    arguments = ['--worker', kind, '--batch', str(first_b)]
                    label = f'{name}-{kind}-{first_b:02d}'

                    if last_b != first_b:
                        arguments += ['--batch-end', str(last_b)]
                        label += f'..{last_b:02d}'

                    task_entry = dict(name=label, suite=name, command=command + arguments,
                                      batch=dict(kind=kind, batch=first_b, batch_end=last_b))
                    children.append(task_entry)

            if len({t['name'] for t in children})!=len(children):raise RuntimeError('duplicate batches')
            tasks+=children
            tasks.append(dict(name=name+'-collect',suite=name,command=command+['--collect'],
                              requires=[t['name'] for t in children],stage='collect'))
        else:tasks.append(dict(name=name,suite=name,command=command))

    if wanted_parts:
        missing = sorted(set(wanted_parts) - found_parts)

        if missing:
            raise SystemExit(f'unknown part(s) for the selected suites: {", ".join(missing)}')

    return tasks, {}


def expand_tasks(task, env):
    base=task['expand']
    result=subprocess.run(base+['--list-workers'],cwd=ROOT,env=env,capture_output=True,text=True,
                          check=True,timeout=60,creationflags=subprocess.CREATE_NO_WINDOW)
    workers=json.loads(result.stdout)
    if not workers:raise RuntimeError('empty worker manifest')
    children=[]
    uncached = env.get('ZICC_RUN_CACHE') == '0'
    if workers and 'mode' in workers[0] and 'name' in workers[0]:
        # Each batch needs its own process when emulated live, and a cached range that
        # misses runs its batches one after another, so keep ieee-parse ranges small
        grouped = {}
        order = []
        for item in workers:
            key = (item['mode'], item['region'], item['name'])
            if key not in grouped:
                grouped[key] = []
                order.append(key)
            grouped[key].append(item['batch'])
        for mode, region, name in order:
            batches = grouped[(mode, region, name)]
            chunk_size = 1 if uncached else (4 if name == 'ieee-parse' else 16)
            for start in range(0, len(batches), chunk_size):
                chunk = batches[start:start + chunk_size]
                first_b, last_b = chunk[0], chunk[-1]
                arguments = ['--mode', mode, '--region', region, '--function', name, '--batch', str(first_b)]
                suffix = f'{mode}-{region}-{name}-{first_b}'
                if last_b != first_b:
                    arguments += ['--batch-end', str(last_b)]
                    suffix += f'..{last_b}'
                children.append(dict(name=task['prefix']+'-'+suffix,suite=task['suite'],part=task['part'],
                                     command=base+arguments,requires=[task['name']],stage='worker'))
    else:
        chunk_size = 1 if uncached else 8
        for start in range(0, len(workers), chunk_size):
            chunk = workers[start:start + chunk_size]
            first_i, last_i = chunk[0]['index'], chunk[-1]['index']
            if first_i == last_i:
                arguments = ['--worker', str(first_i)]
                suffix = str(start)
            else:
                arguments = ['--worker-range', str(first_i), str(last_i)]
                suffix = f'{first_i}..{last_i}'
            children.append(dict(name=task['prefix']+'-'+suffix,suite=task['suite'],part=task['part'],
                                 command=base+arguments,requires=[task['name']],stage='worker'))
    children.append(dict(name=task['prefix']+'-collect',suite=task['suite'],part=task['part'],
                         command=base+['--collect'],requires=[t['name'] for t in children],stage='collect'))
    return children


def previous_durations():
    # Most recent completed runs containing each job; cap scan so old log archives do not slow startup
    durations={}
    history = sorted((LOGS / 'check').glob('*/summary.json'),
                     key=lambda p: p.stat().st_mtime, reverse=True)[:25]
    for path in history:
        try:rows=json.loads(path.read_text())['tasks']
        except (OSError,ValueError,KeyError):continue
        for row in rows:
            if row.get('exit_code')==0:durations.setdefault(row['name'],row['seconds'])
    return durations


def schedule(tasks, jobs, execute, env, completed):
    """One bounded pool; newly released dependencies precede existing ready work."""
    durations=previous_durations()
    priority=lambda t:(not ('expand' in t), t['name'] in durations, -durations.get(t['name'], 0))
    pending=list(tasks);ready=[];results={};active={}
    def release():
        nonlocal pending,ready
        released=[];remaining=[]
        for task in pending:
            deps=task.get('requires',[])
            if not all(dep in results for dep in deps):remaining.append(task);continue
            failed=[dep for dep in deps if results[dep]['exit_code']]
            if failed:
                row=dict(name=task['name'],command=task['command'],exit_code=1,
                         error='prerequisite failed: '+', '.join(failed),start_seconds=0,seconds=0,log=None)
                results[task['name']]=row;completed(task,row)
            else:released.append(task)
        pending=remaining
        ready=sorted(released,key=priority)+ready
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or ready or active:
            release()
            while ready and len(active)<jobs:
                task=ready.pop(0);active[pool.submit(execute,task)]=task
            if not active:
                if pending:
                    if any(all(d in results for d in t.get('requires',[])) for t in pending):continue
                    raise RuntimeError('cyclic or missing prerequisites')
                break
            finished,_=wait(active,return_when=FIRST_COMPLETED)
            for future in finished:
                task=active.pop(future);row=future.result()
                if row['exit_code']==0 and 'expand' in task:
                    try:
                        children=expand_tasks(task,env)
                        if len({t['name'] for t in tasks+children})!=len(tasks)+len(children):
                            raise RuntimeError('duplicate task name')
                        tasks.extend(children);pending.extend(children)
                    except Exception as exc:
                        row.update(exit_code=1,error='planning workers: '+str(exc))
                results[task['name']]=row;completed(task,row)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=max(4, (os.cpu_count() or 1) - 2),
                        help='maximum number of jobs that can run at once')
    parser.add_argument('--suite', action='append', choices=[name for name, _ in SUITES] + ['release'],
                        help='run this group of tests (repeat to select more groups). Build its inputs with Make first')
    parser.add_argument('--output', type=Path, help='new directory for logs and summary')
    parser.add_argument('--no-cache', action='store_true',
                        help='emulate every ROM instead of reusing cached results of identical runs')
    parser.add_argument('--cache-trace', action='store_true',
                        help='retain individual cache events in cache-events.sqlite3')
    parser.add_argument('--changed', action='store_true',
                        help='run only suites whose inputs changed since they last passed')
    parser.add_argument('--part', action='append',
                        help='run only this part of the compiler or strength suite (repeat to select more). '
                             'List them with tests/check-compiler.py --list-parts')
    parser.add_argument('--profile-launches', action='store_true',
                        help='record per-tool subprocess counts and durations into launch-profile.json')
    parser.add_argument('--ir', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.changed and 'release' in (args.suite or []):
        parser.error('test the extracted release without --changed so every new ZIP is checked')

    if args.jobs < 1:
        parser.error('--jobs must be at least 1')

    if args.part and args.changed:
        parser.error('--part and --changed cannot be combined')

    # A partial run says nothing about the whole suite, so it must not record a pass
    record_state = not args.ir and not args.part
    output = (args.output or LOGS / 'check' /
              datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')).resolve()
    # Refuse reuse so a failed run cannot be confused with earlier evidence
    output.mkdir(parents=True, exist_ok=False)
    started = time.perf_counter()
    env, setups = msvc_environment()
    env['ZICC_LOGS_DIR'] = str(LOGS)
    setup_seconds = time.perf_counter() - started
    env['ZICC_VERIFICATION_RUN_ID']=output.name+'-'+str(time.time_ns())
    env['ZICC_RUN_CACHE'] = '0' if args.no_cache else '1'
    launch_profile_dir = output / 'launch-profiles' if args.profile_launches else None

    if launch_profile_dir is not None:
        launch_profile_dir.mkdir(parents=True, exist_ok=True)
        env['ZICC_LAUNCH_PROFILE_DIR'] = str(launch_profile_dir)
    # Precompute SHA256 for large shared tools/DLLs once so 850+ child processes skip re-hashing
    precomputed = {}
    tool_paths = [
        ROOT / 'build/zicc.exe', ROOT / 'build/romtool.exe', ROOT / 'tools/msvc.cmd',
        Path('C:/bin/cc65/bin/ca65.exe'), Path('C:/bin/cc65/bin/ld65.exe'),
        Path('C:/bin/cc65/bin/od65.exe'), Path('C:/bin/Mesen/Mesen.exe'),
        Path(os.environ.get('MESEN_CORE_DLL', 'D:/dev/dragon/tools/mesen/MesenCore.dll')),
    ]
    cl_found = shutil.which('cl.exe', path=env.get('PATH', ''))

    if cl_found:
        tool_paths.append(Path(cl_found))
    for tool_path in tool_paths:
        if tool_path.is_file():
            resolved = tool_path.resolve()
            st = resolved.stat()
            precomputed[str(resolved)] = [st.st_mtime_ns, st.st_size, sha256(resolved)]
    env['ZICC_FILE_HASH_CACHE'] = json.dumps(precomputed)
    # Keep using the IR assembly expectations in tests with historical baselines
    env.update(ZICC_IR='1', ZICC_IR_VERIFY='1')
    commands = [(name, extra if name == 'rom' else
                 [sys.executable, 'tests/check-' + name + '.py', *extra])
                for name, extra in SUITES if not args.suite or name in args.suite]

    # A normal check has no release archive and should never download dependencies
    if 'release' in (args.suite or []):
        commands.append(('release', [sys.executable, 'tests/check-release.py']))

    state = load_state()
    fingerprints = {}
    fp_error = []
    fp_thread = None
    if args.changed:
        shared = global_fingerprint()
        fingerprints = {name: suite_fingerprint(name, command, shared) for name, command in commands}
        skipped = [name for name, _ in commands if state.get(name) == fingerprints[name]]
        commands = [(name, command) for name, command in commands if name not in skipped]
        print(f'Unchanged since their last pass, not run: {", ".join(skipped) or "none"}', flush=True)
        current_head = git_head(ROOT)
        head_matches = current_head is None or state.get('_git_head') == current_head
        changed_paths = git_changed_paths(ROOT) if head_matches else None
        mapped = affected_suites(changed_paths)

        if mapped and commands:
            path_skipped = [name for name, _ in commands if name in state and name not in mapped]
            commands = [(name, command) for name, command in commands if name not in path_skipped]

            if path_skipped:
                print(f'Unaffected by changed paths, not run: {", ".join(path_skipped)}', flush=True)
    elif record_state:
        def _compute_fingerprints():
            try:
                shared = global_fingerprint()
                for name, command in commands:
                    fingerprints[name] = suite_fingerprint(name, command, shared)
            except BaseException as exc:
                fp_error.append(exc)
        fp_thread = threading.Thread(target=_compute_fingerprints, daemon=True)
        fp_thread.start()
    tasks, collectors = plan_tasks(commands, env, args.part) if commands else ([], {})

    if args.part:
        planned_suites = {task['suite'] for task in tasks}
        commands = [(name, command) for name, command in commands if name in planned_suites]

    print(f'Running {len(commands)} suites / {len(tasks)} jobs with '
          f'{min(args.jobs, max(len(tasks), 1))} workers; emulator cache '
          f'{"off" if args.no_cache else "on"}; logs: {output}', flush=True)
    cache_db = output / 'cache-events.sqlite3'

    def task_env(task):
        merged = dict(env, **task.get('env', {}))
        merged['ZICC_CACHE_EVENT_DB'] = str(cache_db)
        merged['ZICC_CACHE_EVENT_JOB'] = task['name']
        merged['ZICC_CACHE_TRACE'] = '1' if args.cache_trace else '0'
        return merged

    planning_seconds=time.perf_counter()-started-setup_seconds
    def completed(task,result):
        result['suite']=task['suite']
        for key in ('batch','part','stage','requires'):
            if key in task:result[key]=task[key]
        print(f"{'PASS' if result['exit_code']==0 else 'FAIL'} {task['name']}: {result['seconds']:.2f}s",flush=True)
    def execute(task):
        return run_suite(task['name'], task['command'], task_env(task), output, started,
                         suite=task['suite'])

    results = {}
    if tasks:
        with closing(sqlite3.connect(cache_db)) as connection:
            connection.execute('PRAGMA journal_mode=WAL')
            connection.execute('CREATE TABLE counts(job TEXT, kind TEXT, count INTEGER, PRIMARY KEY(job, kind))')
            if args.cache_trace:
                connection.execute('CREATE TABLE events(job TEXT, kind TEXT, digest TEXT, label TEXT)')
            results = schedule(tasks, args.jobs, execute, env, completed)
            for result in results.values():
                result['cache'] = {}
            for job, kind, count in connection.execute('SELECT job, kind, count FROM counts'):
                results[job]['cache'][kind] = count
    ordered=[]
    for name,command in commands:
        children=[results[t['name']] for t in tasks if t['suite']==name]
        if len(children)==1 and children[0]['name']==name:
            ordered.append(children[0]);continue
        failures=[c['name'] for c in children if c['exit_code']]
        log=next((c['log'] for c in children if c['log']), None)
        begin=min(c['start_seconds'] for c in children)
        end=max(c['start_seconds']+c['seconds'] for c in children)
        ordered.append(dict(name=name,command=command,exit_code=int(bool(failures)),
            error='child failures' if failures else None,log=log,start_seconds=begin,seconds=end-begin,
            task_seconds=sum(c['seconds'] for c in children),
            part_count=len({c['part'] for c in children if 'part' in c}),
            batch_count=sum('batch' in c for c in children)))
    if fp_thread is not None:
        fp_thread.join()
        if fp_error:
            raise fp_error[0]
    for row in ordered:
        script = 'tests/check-' + row['name'] + ('.ps1' if row['name'] == 'rom' else '.py')
        row['script_sha256'] = sha256(ROOT / script)
    if record_state:
        for row in ordered:
            row['fingerprint'] = fingerprints[row['name']]
            if row['exit_code'] == 0:
                state[row['name']] = fingerprints[row['name']]
            else:
                state.pop(row['name'], None)
        current_head = git_head(ROOT)

        if current_head is not None:
            state['_git_head'] = current_head

        STATE.parent.mkdir(parents=True, exist_ok=True)
        STATE.write_text(json.dumps(state, indent=2, sort_keys=True) + '\n')
    totals = {kind: sum(task.get('cache', {}).get(kind, 0) for task in results.values())
              for kind in ('hit', 'miss', 'bypass', 'host-hit', 'host-miss')}
    print(f"Emulator runs: {totals['hit']} cached, {totals['miss']} emulated, "
          f"{totals['bypass']} uncacheable", flush=True)
    wall=time.perf_counter()-started
    busy=sum(r['seconds'] for r in results.values())
    last=max(results.values(),key=lambda r:r['start_seconds']+r['seconds'],default=None)
    chain=[]
    cursor=last
    while cursor:
        chain.append(cursor['name'])
        parents=[results[n] for n in cursor.get('requires',[]) if n in results]
        cursor=max(parents,key=lambda r:r['start_seconds']+r['seconds'],default=None)
    summary = dict(critical_path=dict(last_job=last['name'] if last else None,chain=list(reversed(chain)),
                       achieved_thread_seconds=busy,available_thread_seconds=wall*args.jobs,
                       idle_worker_seconds=max(0,wall*args.jobs-busy),utilization=busy/(wall*args.jobs)),
                   planning_seconds=planning_seconds,
                   prerequisite_seconds=float(env.get('ZICC_PREREQUISITE_SECONDS',0)),jobs=args.jobs, seconds=time.perf_counter() - started, cache=not args.no_cache,
                   emulator_runs=totals, changed_only=args.changed, parts=args.part,
                   msvc_initializations=setups, msvc_setup_seconds=setup_seconds,
                   compiler_sha256=sha256(ROOT / 'build/zicc.exe'), suites=ordered,
                   tasks=[results[task['name']] for task in tasks])
    (output / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')

    if launch_profile_dir is not None:
        by_tool = {}
        by_job = {}

        for record_path in sorted(launch_profile_dir.glob('*.json')):
            try:
                record = json.loads(record_path.read_text(encoding='utf-8'))
            except (OSError, ValueError):
                continue

            job_name = record.get('job', 'unknown')
            job_totals = by_job.setdefault(job_name, {})

            for tool, stats in record.get('tools', {}).items():
                count = int(stats.get('count', 0))
                secs = float(stats.get('seconds', 0.0))
                agg = by_tool.setdefault(tool, {'count': 0, 'seconds': 0.0})
                agg['count'] += count
                agg['seconds'] += secs
                jagg = job_totals.setdefault(tool, {'count': 0, 'seconds': 0.0})
                jagg['count'] += count
                jagg['seconds'] += secs

        profile_report = {
            'by_tool': {
                name: {'count': v['count'], 'seconds': round(v['seconds'], 3)}
                for name, v in sorted(by_tool.items(), key=lambda kv: -kv[1]['seconds'])
            },
            'by_job': by_job,
        }
        (output / 'launch-profile.json').write_text(
            json.dumps(profile_report, indent=2) + '\n', encoding='utf-8')
        top_tools = list(profile_report['by_tool'].items())[:8]

        if top_tools:
            parts_str = ', '.join(f"{n}={v['count']}x/{v['seconds']:.1f}s" for n, v in top_tools)
            print(f'Launch profile (top tools): {parts_str}', flush=True)

    if tasks and not args.cache_trace:
        cache_db.unlink()
    failed = sum(row['exit_code'] != 0 for row in ordered)
    print(f"{len(ordered) - failed}/{len(ordered)} suites passed in {summary['seconds']:.2f}s", flush=True)
    return int(failed != 0)


if __name__ == '__main__':
    sys.exit(main())
