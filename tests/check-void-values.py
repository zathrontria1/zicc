"""Verify the compiler rejects every use of a void call's value."""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'void-values-check'

PRELUDE = 'void helper(void);\nunsigned char seen;\n'

# Each body uses the value of helper(), which has none
REJECTED = {
    'assignment': 'void test(void) { seen = helper(); }\n',
    'initializer': 'unsigned char test(void) { unsigned char local = helper(); return local; }\n',
    'return_value': 'unsigned int test(void) { return helper(); }\n',
    'condition': 'void test(void) { if (helper()) seen = 1; }\n',
}

# Calling for effect only stays legal
ACCEPTED = {
    'statement': 'void test(void) { helper(); }\n',
    'discarded': 'void test(void) { (void)helper(); }\n',
    'void_return': 'void test(void) { return helper(); }\n',
}


def run_zicc(name, body):
    c_path = OUT / (name + '.c')
    s_path = OUT / (name + '.s')

    s_path.unlink(missing_ok=True)
    c_path.write_text(PRELUDE + body)

    result = subprocess.run(
        [str(ROOT / 'build/zicc.exe'), str(c_path), '-o', str(s_path), '--ir-verify'],
        cwd=ROOT, capture_output=True, text=True, timeout=60,
        creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0),
    )

    return result, s_path


def main():
    failures = []
    results = {}

    OUT.mkdir(parents=True, exist_ok=True)

    for name, body in REJECTED.items():
        result, s_path = run_zicc(name, body)
        errors = [line for line in result.stderr.splitlines() if ': error:' in line]

        results[name] = {'returncode': result.returncode, 'errors': errors}

        # A source error names the line, unlike an internal IR verifier failure
        if result.returncode == 0 or not errors or s_path.exists():
            failures.append((name, result.returncode, result.stderr.strip()))

    for name, body in ACCEPTED.items():
        result, s_path = run_zicc(name, body)

        results[name] = {'returncode': result.returncode, 'errors': []}

        if result.returncode != 0 or not s_path.exists():
            failures.append((name, result.returncode, result.stderr.strip()))

    (OUT / 'results.json').write_text(json.dumps(results, indent=2) + '\n')

    for name, returncode, stderr in failures:
        print(f'FAIL {name}: exit code {returncode}, stderr: {stderr or "(empty)"}')

    assert not failures, [name for name, _, _ in failures]
    print('PASS: void call values are rejected and effect-only calls compile')


if __name__ == '__main__':
    main()
