"""Check that a repeated memory test is skipped only when nothing could have changed the value."""
import importlib.util
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'correlated-branches-check'
spec = importlib.util.spec_from_file_location('checks', ROOT / 'tests/check-strength.py')
checks = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checks)

# Every case returns zero when the observable counts match C semantics
CASES = {
    # shaped like a per frame update: three tests of the same pointer pair around calls
    'frame_update': '''
        unsigned char *end_pointer;
        unsigned char *oam_end;
        unsigned char objects[4];
        unsigned char oam_slots[4];
        unsigned ticks, plays, updates, clears;

        __noinline void play(void) { plays++; }
        __noinline void update(void) { updates++; }

        __noinline void frame(void)
        {
            if (end_pointer != objects) {
                if (ticks == 0) {
                    play();
                    ticks = 3;
                }
                ticks--;
            }
            if (end_pointer != objects || oam_end != oam_slots + 2) {
                update();
            }
            if (end_pointer == objects) {
                clears++;
            }
        }

        int main(void)
        {
            end_pointer = objects;
            oam_end = oam_slots + 2;
            frame();
            if (plays != 0 || updates != 0 || clears != 1) return 1;
            oam_end = oam_slots;
            frame();
            if (updates != 1 || clears != 2) return 2;
            end_pointer = objects + 1;
            frame();
            if (plays != 1 || ticks != 2 || updates != 2 || clears != 2) return 3;
            frame();
            if (plays != 1 || ticks != 1 || updates != 3 || clears != 2) return 4;
            return 0;
        }''',
    # the call on the path changes the tested value, so the later tests must reload it
    'call_changes_value': '''
        unsigned a, b, seen_equal, seen_different;

        __noinline void make_equal(void) { a = b; }
        __noinline void make_different(void) { a = b + 1; }

        __noinline void run(int fix, int break_it)
        {
            if (a != b) {
                if (fix) make_equal();
            } else {
                if (break_it) make_different();
            }
            if (a != b) seen_different++; else seen_equal++;
            if (a == b) seen_equal += 10;
        }

        int main(void)
        {
            a = 1; b = 2;
            run(1, 0);
            if (seen_equal != 11 || seen_different != 0) return 1;
            a = 5; b = 5;
            run(0, 1);
            if (seen_equal != 11 || seen_different != 1) return 2;
            a = 7; b = 8;
            run(0, 0);
            if (seen_equal != 11 || seen_different != 2) return 3;
            a = 9; b = 9;
            run(0, 0);
            if (seen_equal != 22 || seen_different != 2) return 4;
            return 0;
        }''',
    # a store through a pointer on the path changes the tested value
    'store_changes_value': '''
        unsigned a, b, equal_runs, different_runs;

        __noinline void run(unsigned *where)
        {
            if (a == b) {
                *where = 99;
            }
            if (a == b) equal_runs++; else different_runs++;
        }

        int main(void)
        {
            a = 4; b = 4;
            run(&a);
            if (equal_runs != 0 || different_runs != 1) return 1;
            a = 4; b = 4;
            run(&b);
            if (equal_runs != 0 || different_runs != 2) return 2;
            a = 4; b = 4;
            run(&equal_runs);
            if (equal_runs != 100 || different_runs != 2) return 3;
            return 0;
        }''',
    # a store to an unrelated word is still a barrier, the test stays correct either way
    'constant_test': '''
        unsigned flag, count, other;

        __noinline void run(void)
        {
            if (flag != 0) {
                other = 1;
            }
            if (flag != 0) {
                count += 2;
            }
            if (flag == 0) {
                count += 1;
            }
        }

        int main(void)
        {
            flag = 0;
            run();
            if (count != 1) return 1;
            flag = 3;
            run();
            if (count != 3 || other != 1) return 2;
            return 0;
        }''',
}

VOLATILE = '''
    volatile unsigned device;
    unsigned expected, hits;

    __noinline void run(void)
    {
        if (device != expected) hits++;
        if (device != expected) hits += 2;
        if (device == expected) hits += 4;
    }

    int main(void)
    {
        expected = 3;
        run();
        return hits != 3;
    }'''


def function_body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    checks.OUT = OUT
    strict_ir = os.environ.get('ZICC_IR') == '1'

    for name, source in CASES.items():
        host = OUT / (name + '-host.c')
        host.write_text(source.replace('__noinline', ''), encoding='ascii')
        exe = host.with_suffix('.exe')
        checks.support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                            '/Fo' + str(host.with_suffix('.obj')), '/Fe' + str(exe), host])
        assert subprocess.run([str(exe)], timeout=60).returncode == 0, name
        result = checks.build(name, source, True)

        if strict_ir and name == 'frame_update':
            # the equal edge of the first test goes straight to the oam_end test
            body = function_body(result['assembly'], 'frame')
            first_branch = re.search(r'^\s+beq (\S+)$', body, re.M)
            assert first_branch, body
            target = body.split(first_branch.group(1) + ' = *' + chr(10), 1)[1]
            assert target.lstrip().startswith('lda a:.loword(_oam_end)'), body

        print('PASS ' + name, flush=True)

    result = checks.build('volatile_device', VOLATILE, True)
    body = function_body(result['assembly'], 'run')
    assert len(re.findall(r'lda a:\.loword\(_device\)', body)) >= 3, body
    print('PASS volatile_device', flush=True)


if __name__ == '__main__':
    main()
