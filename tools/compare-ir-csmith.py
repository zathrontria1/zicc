"""Compare the pinned Csmith corpus on the current compiler and an archived legacy compiler

The cases come from the pinned corpus run in logs/pinned-legacy-ir. Each ROM is measured once
per hash, so a rerun after a compiler change only emulates the ROMs whose bytes changed
"""

import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PINNED = Path(os.environ.get('ZICC_CSMITH_PINNED', 'C:/bin/zicc/logs/pinned-legacy-ir'))
WORK = ROOT / 'build/csmith-work'
CACHE = WORK / 'cache'
COMPILER = ROOT / 'bin/zicc.exe'
TRIAL = PINNED / 'samples/gcc-torture/trial.py'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def case_sources():
    rows = list(csv.DictReader(open(PINNED / 'csmith-comparison.csv')))
    found = {}

    for row in rows:
        if row['legacy_outcome'] not in ('ROM pass', 'ROM failure'):
            continue

        case = row['case']
        candidates = [PINNED / 'csmith-legacy-seeded' / case]
        candidates += list((PINNED / 'csmith-shards/legacy').glob('*/' + case))
        candidates += list((PINNED / 'csmith-shards/legacy').glob('dfs/' + case))
        usable = [p for p in candidates if (p / 'case.c').is_file()]

        if usable:
            found[case] = (usable[0], row)

    return found


def stage(case, lane, mode):
    directory = WORK / mode / case

    if directory.exists():
        shutil.rmtree(directory)

    directory.mkdir(parents=True)

    for item in lane.iterdir():
        if item.is_dir() and item.name == 'windows':
            shutil.copytree(item, directory / item.name)

        elif item.suffix in ('.h', '.c'):
            shutil.copyfile(item, directory / item.name)

    return directory


def build(directory, mode, compiler):
    raw = directory / 'trial.raw'
    rom = directory / 'trial.sfc'
    enabled = str(int(mode == 'ir'))
    env = dict(os.environ, ZICC_COMPILER=str(compiler), ZICC_RUNTIME_OBJECT_CACHE='1',
               ZICC_IR=enabled, ZICC_IR_VERIFY=enabled,
               CC65_BIN='C:/bin/cc65/bin')
    env.pop('ZICC_IR_FALLBACK', None)
    command = [sys.executable, str(ROOT / 'tools/build-rom.py'), str(directory / 'case.c'),
               '-o', str(raw), '--console']

    with open(directory / 'build.log', 'wb') as log:
        result = subprocess.run(command, cwd=directory, env=env, stdout=log, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, timeout=300)

    if result.returncode:
        return None

    with open(directory / 'finalize.log', 'wb') as log:
        result = subprocess.run([str(ROOT / 'bin/romtool.exe'), str(raw), str(rom),
                                 str(ROOT / 'tests/title.txt')], cwd=directory, stdout=log,
                                stderr=subprocess.STDOUT, timeout=60)

    if result.returncode:
        return None

    labels = {n: int(a, 16) for a, n in re.findall(
        r'^al (\w+) \.(\S+)$', (directory / 'trial.labels').read_text(), re.M)}
    (directory / 'labels.json').write_text(json.dumps(labels))
    return rom


def sizes(directory):
    allocation = json.loads((directory / 'trial.allocation.json').read_text())
    application = sum(u['size'] for u in allocation['units']
                      if u['kind'] == 'code' and u['owner'] == 'application')
    linked = sum(u['size'] for u in allocation['units'] if u['kind'] == 'code')
    return application, linked


def measure(rom, directory):
    digest = sha(rom)
    cached = CACHE / (digest + '.json')

    if cached.is_file():
        return json.loads(cached.read_text()), True

    home = directory / 'run-1'

    if home.exists():
        shutil.rmtree(home)

    if home.with_suffix('.json').exists():
        home.with_suffix('.json').unlink()

    # The worker runs the pinned Mesen Lua harness and writes run-1.json
    command = [sys.executable, str(TRIAL), 'measure', 'zicc', str(rom), '0', str(home), '1', '5']
    result = subprocess.run(command, cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=200)

    if result.returncode:
        return dict(verdict='WORKER failed', output=result.stdout.decode(errors='replace')[-2000:]), False
    else:
        row = json.loads(home.with_suffix('.json').read_text())

    CACHE.mkdir(exist_ok=True)
    cached.write_text(json.dumps(row))
    return row, False


def one(case, lane, mode, compiler, compiler_sha):
    directory = stage(case, lane, mode)

    try:
        rom = build(directory, mode, compiler)
    except subprocess.TimeoutExpired:
        rom = None

    if rom is None:
        return dict(case=case, mode=mode, verdict='BUILD failed', compiler_sha256=compiler_sha)

    application, linked = sizes(directory)
    row, cached = measure(rom, directory)
    return dict(case=case, mode=mode, verdict=row.get('verdict'), cycles=row.get('main_cpu_cycles'),
                checksum=row.get('checksum'), application=application, linked=linked,
                rom=sha(rom), cached=cached, compiler_sha256=compiler_sha)


def summarize(path, verbose):
    data = json.load(open(path))
    pairs = []
    problems = []

    for case, modes in sorted(data.items()):
        legacy = modes.get('legacy', {})
        ir = modes.get('ir', {})
        lv = legacy.get('verdict') or ''
        iv = ir.get('verdict') or ''

        if lv.startswith('PASS') and not iv.startswith('PASS'):
            problems.append((case, 'IR fails: ' + iv))

        elif lv.startswith('PASS') and legacy.get('checksum') != ir.get('checksum'):
            problems.append((case, f"checksum {legacy.get('checksum')} vs IR {ir.get('checksum')}"))

        elif lv.startswith('PASS') and iv.startswith('PASS'):
            pairs.append((case, legacy['cycles'], ir['cycles'], legacy['application'], ir['application']))

        elif not lv.startswith('PASS') and iv.startswith('PASS'):
            problems.append((case, 'legacy fails: ' + lv))

    print('problems:')

    for case, text in problems:
        print('  ', case, text)

    lc = sum(p[1] for p in pairs)
    ic = sum(p[2] for p in pairs)
    la = sum(p[3] for p in pairs)
    ia = sum(p[4] for p in pairs)
    worse = [p for p in pairs if p[2] > p[1]]
    print(f'pairs {len(pairs)} legacy cycles {lc:,} IR {ic:,} ({(ic - lc) / lc:+.2%})')
    print(f'application bytes legacy {la:,} IR {ia:,} ({(ia - la) / la:+.2%})')
    print(f'IR slower {len(worse)}, faster {sum(p[2] < p[1] for p in pairs)}, tied {sum(p[2] == p[1] for p in pairs)}')

    if verbose:
        for p in sorted(worse, key=lambda p: p[2] - p[1], reverse=True):
            print(f'  {p[0]:50} {p[1]:>9,} {p[2]:>9,} {p[2] / p[1]:6.3f}x {p[2] - p[1]:+,}')



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode', action='append', choices=('ir', 'legacy'))
    parser.add_argument('--legacy-compiler', type=Path,
                        help='compiler executable from before legacy code generation was removed')
    parser.add_argument('--case', action='append', help='substring filter')
    parser.add_argument('--jobs', type=int, default=16)
    parser.add_argument('--out', type=Path, default=WORK / 'results.json')
    parser.add_argument('--summary-only', action='store_true', help='print the saved comparison without building')
    parser.add_argument('-v', '--verbose', action='store_true', help='list every case where IR is slower')
    args = parser.parse_args()
    modes = args.mode or ['legacy', 'ir']

    if args.summary_only:
        summarize(args.out, args.verbose)
        return

    if 'legacy' in modes and args.legacy_compiler is None:
        parser.error('legacy measurements require --legacy-compiler')

    compilers = {'legacy': args.legacy_compiler, 'ir': COMPILER}
    compiler_hashes = {}
    for mode in modes:
        compilers[mode] = compilers[mode].resolve()
        if not compilers[mode].is_file():
            parser.error(f'{mode} compiler does not exist: {compilers[mode]}')
        compiler_hashes[mode] = sha(compilers[mode])

    if len(compiler_hashes) == 2 and compiler_hashes['legacy'] == compiler_hashes['ir']:
        parser.error('provide separate compiler builds for IR and legacy')

    cases = case_sources()
    if args.case:
        cases = {c: v for c, v in cases.items() if any(f in c for f in args.case)}

    previous = json.loads(args.out.read_text()) if args.out.is_file() else {}
    tasks = [(c, lane, m, compilers[m], compiler_hashes[m])
             for c, (lane, _) in cases.items() for m in modes]
    done = 0

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(one, *t) for t in tasks]

        for job in concurrent.futures.as_completed(jobs):
            row = job.result()
            previous.setdefault(row['case'], {})[row['mode']] = row
            done += 1

            if done % 50 == 0 or done == len(tasks):
                print(f'{done}/{len(tasks)}', flush=True)

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(previous, indent=1, sort_keys=True))
    summarize(args.out, args.verbose)


if __name__ == '__main__':
    main()
