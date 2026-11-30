"""Check when division and remainder can share work, including when branches or assignments change the inputs."""
import os
import importlib.util
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'divmod-check'
spec = importlib.util.spec_from_file_location('checks', ROOT / 'tests/check-strength.py')
checks = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checks)

CASES = {
    'unsigned_pair': '''int main(void){unsigned long a=0xfedcba98UL,b=0x1234UL;
        if(a/b!=0xe0042UL||a%b!=0x930UL)return 1;return 0;}''',
    'signed_pair': '''int main(void){long a=-1234567L,b=97L;
        if(a/b!=-12727L)return 1;if(a%b!=-48L)return 2;return 0;}''',
    'remainder_first': '''int main(void){long a=-1234567L,b=-97L;
        if(a%b!=-48L)return 1;if(a/b!=12727L)return 2;return 0;}''',
    'word_pair': '''int main(void){int a=-32767,b=97,q,r;q=a/b;r=a%b;
        if(q!=-337||r!=-78)return 1;return 0;}''',
    'signed_word_div128': '''
        static int check(int value, int quotient, int remainder)
        {
            int actual_quotient = value / 128;
            int actual_remainder = value % 128;
            return actual_quotient != quotient || actual_remainder != remainder ||
                   value / -128 != -quotient;
        }

        int main(void)
        {
            int low = -32768, below = -129, exact = -128, above = -127;
            int small = -1, zero = 0, below_positive = 127, exact_positive = 128, high = 32767;
            return check(low, -256, 0) || check(below, -1, -1) || check(exact, -1, 0) ||
                   check(above, 0, -127) || check(small, 0, -1) || check(zero, 0, 0) ||
                   check(below_positive, 0, 127) || check(exact_positive, 1, 0) || check(high, 255, 127);
        }''',
    'bounded_signed_scale': '''
#ifdef __ZICC__
        __noinline
#endif
        static int divide16(int value)
        {
            return value / 16;
        }

        struct Pair {
            int first;
            int second;
        };

#ifdef __ZICC__
        __noinline
#endif
        void scale_pair(struct Pair *out, int x, int y, int negative_tie, int speed)
        {
            int x_magnitude;
            int y_magnitude;

            x /= 16;
            y /= 16;
            x_magnitude = x < 0 ? -x : x;
            y_magnitude = y < 0 ? -y : y;

            if (x_magnitude >= y_magnitude) {
                out->first = x < 0 || (x_magnitude == 0 && negative_tie) ? -speed : speed;
                out->second = x_magnitude ? (y * speed) / x_magnitude : 0;
            } else {
                out->first = (x * speed) / y_magnitude;
                out->second = y < 0 ? -speed : speed;
            }
        }

        int main(void)
        {
            struct Pair out;
            int low = -32768, high = 32767, below = -17, exact = -16, above = -15;

            if (divide16(low) != -2048 || divide16(high) != 2047 ||
                divide16(below) != -1 || divide16(exact) != -1 ||
                divide16(above) != 0 || divide16(15) != 0 || divide16(16) != 1) {
                return 1;
            }

            scale_pair(&out, low, high, 0, 7);
            if (out.first != -7 || out.second != 6) {
                return 2;
            }

            scale_pair(&out, high, low, 0, 7);
            if (out.first != 6 || out.second != -7) {
                return 3;
            }

            scale_pair(&out, above, 15, 1, 7);
            if (out.first != -7 || out.second != 0) {
                return 4;
            }

            scale_pair(&out, 16, exact, 0, 7);
            if (out.first != 7 || out.second != -7) {
                return 5;
            }

            scale_pair(&out, below, 33, 0, 9);
            if (out.first != -4 || out.second != 9) {
                return 6;
            }

            return 0;
        }''',
    'byte_divisor_pair': '''int run(unsigned a, unsigned char b){
        unsigned q=a/b;
        return q!=704U || a%b!=63U;
    }
    int main(void){unsigned a=65535U;unsigned char b=93U;return run(a,b);}''',
    'loop_divisor_scale': '''
        static unsigned input[10] = {0, 255, 256, 257, 510, 511, 512, 513, 769, 65535U};
        static unsigned results[20];

#ifdef __ZICC__
        __noinline
#endif
        void scaled_pairs(const unsigned *source, unsigned *output, unsigned divisor, unsigned count)
        {
            unsigned scaled = divisor >> 2;

            do {
                unsigned dividend = *source++;
                unsigned quotient = dividend / scaled;
                unsigned remainder = dividend % scaled;

                *output++ = quotient;
                *output++ = remainder;
            } while (--count);
        }

        static int check(unsigned divisor)
        {
            unsigned scaled = divisor >> 2;

            scaled_pairs(input, results, divisor, 10u);

            for (unsigned i = 0; i < 10u; ++i) {
                unsigned quotient = results[2u * i];
                unsigned remainder = results[2u * i + 1u];

                if ((unsigned long)quotient * scaled + remainder != input[i] || remainder >= scaled) {
                    return 1;
                }
            }

            return 0;
        }

        int main(void)
        {
            unsigned int byte_divisor = 1020U, boundary = 1024U, word_divisor = 1028U, large = 65535U;

            return check(byte_divisor) || check(boundary) || check(word_divisor) || check(large);
        }''',
    'zero_quotient_prefix': '''
        #include <stdint.h>

        static uint8_t cells[512], control[512];

#ifdef __ZICC__
        __noinline
#endif
        uint16_t fixed_length(void)
        {
            uint16_t index = 512u;
            uint16_t quotient = 0;

            for (; index > 0u; --index) {
                uint16_t dividend = (uint16_t)cells[index - 1u] * 3u + quotient * index;
                uint16_t divisor = 2u * index - 1u;

                quotient = (uint8_t)(dividend / divisor);
                cells[index - 1u] = (uint8_t)(dividend % divisor);
            }

            return quotient;
        }

#ifdef __ZICC__
        __noinline
#endif
        uint16_t variable_length(uint16_t index)
        {
            uint16_t quotient = 0;

            for (; index > 0u; --index) {
                uint16_t dividend = (uint16_t)control[index - 1u] * 3u + quotient * index;
                uint16_t divisor = 2u * index - 1u;

                quotient = (uint8_t)(dividend / divisor);
                control[index - 1u] = (uint8_t)(dividend % divisor);
            }

            return quotient;
        }

        int main(void)
        {
            unsigned int length = 512u, seed = 129u;

            for (uint16_t i = 0; i < length; ++i) {
                cells[i] = control[i] = (uint8_t)(seed + i);
            }

            if (fixed_length() != variable_length((uint16_t)length)) {
                return 1;
            }

            for (uint16_t i = 0; i < length; ++i) {
                if (cells[i] != control[i]) {
                    return 2;
                }
            }

            return 0;
        }''',
    'scratch_clobber': '''int main(void){unsigned long a=1234567UL,b=97UL,q,r,x=123UL;
        q=a/b;x=x*543UL;if(x!=66789UL)return 1;r=a%b;
        return q!=12727UL||r!=48UL;}''',
    'assignment': '''int main(void){unsigned long a=100UL,b=7UL,q,r;
        q=a/b;a=101UL;r=a%b;if(q!=14UL||r!=3UL)return 1;
        q=a/b;b=9UL;r=a%b;return q!=14UL||r!=2UL;}''',
    'compound': '''int main(void){int a=100,b=7,q,r;q=a/b;a+=1;r=a%b;
        if(q!=14||r!=3)return 1;q=a/b;++b;r=a%b;return q!=14||r!=5;}''',
    'compound_after_indirect_store': '''unsigned int output[3];
        int run(unsigned long value,unsigned int divisor,unsigned int index){
            output[index]=(unsigned int)(value%divisor);
            value/=divisor;
            return value!=928327UL||output[index]!=313U;}
        int main(void){unsigned long input=0x12345678UL;return run(input,329U,1U);}''',
    'compound_expression': '''int main(void){long a=-1234567L,b=97L,q,r;
        q=a/b;r=(a%=b);return q!=-12727L||r!=-48L||a!=r;}''',
    'compound_after_alias_write': '''int main(void){long a=100L,b=7L,r;long *p=&a;
        r=a%b;*p=105L;a/=b;return r!=2L||a!=15L;}''',
    'alias': '''int main(void){long a=100L,b=7L,q,r;long *p=&a;
        q=a/b;*p=101L;r=a%b;return q!=14L||r!=3L;}''',
    'array_store': '''int main(void){long a=100L,b=7L,q,r;long *p=&a;
        q=a/b;p[0]=101L;r=a%b;return q!=14L||r!=3L;}''',
    'call': '''long a;void change(void){a=101L;}int main(void){long b=7L,q,r;
        a=100L;q=a/b;change();r=a%b;return q!=14L||r!=3L;}''',
    'recursion': '''int run(int n){long a=100L+n,b=7L,q,r;int child=0;
        q=a/b;if(n)child=run(n-1);r=a%b;
        if(q*b+r!=a)return 1;return child;}
        int main(void){return run(5);}''',
    'branches': '''int run(int flag){long a=101L,b=7L,q=0L,r;
        if(flag)q=a/b;else a=102L;r=a%b;
        if(flag)return q!=14L||r!=3L;return r!=4L;}
        int main(void){return run(0)||run(1);}''',
    'both_arms': '''int run(int flag){long a=101L,b=7L,q,r;
        if(flag)q=a/b;else q=a/b;r=a%b;return q!=14L||r!=3L;}
        int main(void){return run(0)||run(1);}''',
    'short_circuit': '''int run(int flag){long a=101L,b=7L,q=0L,r;
        if(flag&&(q=a/b))a=102L;r=a%b;
        if(flag)return q!=14L||r!=4L;return r!=3L;}
        int main(void){return run(0)||run(1);}''',
    'short_side_effect': '''int run(int flag){long a=101L,b=7L,q,r;
        q=a/b;if(flag||(a=102L)){}r=a%b;
        return q!=14L||(flag?r!=3L:r!=4L);}
        int main(void){return run(0)||run(1);}''',
    'conditional': '''int run(int flag){long a=101L,b=7L,q,r;
        q=flag?a/b:0L;r=a%b;return (flag?q!=14L:q!=0L)||r!=3L;}
        int main(void){return run(0)||run(1);}''',
    'loops': '''int main(void){int i;long a=100L,b=7L,q,r;
        q=a/b;for(i=0;i<5;i++){if(i==2){a++;continue;}q=a/b;r=a%b;
        if(q*b+r!=a)return 1;a++;}r=a%b;if(r!=0L)return 2;
        do{q=a/b;a--;if(a==102L)continue;r=a%b;if(r!=a-q*b&&a!=104L)return 3;}while(a>100L);
        return 0;}''',
    'while_condition': '''int main(void){long a=100L,b=7L,r;int i=0;
        while(a/b==14L){r=a%b;if(r!=2L+i)return 1;a++;i++;}
        return i!=5;}''',
    'typed_operands': '''int main(void){unsigned short a=65535U,b=97U;long q;unsigned long r;
        q=(long)a/(long)b;r=(unsigned long)a%(unsigned long)b;
        return q!=675L||r!=60UL;}''',
}


# Constant locals now propagate and fold, which would remove the divisions
# under test. An out-of-line identity keeps each declared initial value
# unknown at compile time without changing the division expressions
OPAQUE = '#ifdef __ZICC__\n__noinline\n#endif\nunsigned long zicc_opaque(unsigned long v){return v;}\n'
DECLARATION = re.compile(r'\b(?:unsigned |signed )?(?:long|short|int|char)\s[^;(){}]*;')
INITIALIZER = re.compile(r'=\s*(-?(?:0x[0-9a-fA-F]+|\d+)[uUlL]*)(?=\s*[,;])')


def opaque(source):
    body = DECLARATION.sub(lambda m: INITIALIZER.sub(r'=zicc_opaque(\1)', m[0]), source)
    assert 'zicc_opaque(' in body, source
    return OPAQUE + body


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    checks.OUT = OUT
    report = {}
    prepared = {}
    batch_specs = []

    for name, raw_source in CASES.items():
        source = opaque(raw_source)
        prepared[name] = source
        host = OUT / (name + '-host.c')
        host.write_text(source, encoding='ascii')
        exe = host.with_suffix('.exe')
        checks.support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                            '/Fo' + str(host.with_suffix('.obj')), '/Fe' + str(exe), host])
        assert subprocess.run([str(exe)], timeout=60).returncode == 0, name

        for key in ('off', 'on'):
            batch_specs.append(dict(
                key=(name, key), name=name + '_' + key, source=source, enabled=True,
                divmod_reuse=(key == 'on'),
            ))

        if name == 'scratch_clobber':
            batch_specs.append(dict(
                key=(name, 'stack'), name=name + '_stack', source=source, enabled=True,
                dp_homes=False,
            ))

    int_ops_source = opaque((ROOT / 'samples/integer_operations.c').read_text())

    for key in ('off', 'on'):
        batch_specs.append(dict(
            key=('integer_operations', key), name='integer_operations_' + key,
            source=int_ops_source, enabled=True, divmod_reuse=(key == 'on'),
        ))

    batch_results = checks.build_batch('divmod_cases', batch_specs)

    for name in CASES:
        pair = {key: batch_results[(name, key)] for key in ('off', 'on')}

        if name in ('unsigned_pair', 'signed_pair', 'remainder_first', 'word_pair', 'byte_divisor_pair', 'scratch_clobber',
                    'compound_after_indirect_store', 'compound_expression', 'both_arms', 'while_condition'):
            assert '; divmod reuse' in pair['on']['assembly'], name

        assert '; divmod ' not in pair['off']['assembly']

        if name in ('alias', 'array_store', 'compound_after_alias_write', 'call',
                    'short_circuit', 'typed_operands'):
            assert '; divmod ' not in pair['on']['assembly'], name

        if name in ('branches', 'short_side_effect', 'conditional'):
            # Inlining can prove that a constant flag takes the path where pairing is safe
            assembly = pair['on']['assembly']
            run = assembly.split('_run:\n', 1)[1].split('__size_run', 1)[0]
            assert '; divmod ' not in run, run

            if name == 'branches':
                main_body = assembly.split('_main:\n', 1)[1].split('__size_main', 1)[0]
                assert main_body.count('; divmod reuse') == 1, main_body

        if name == 'recursion' and '; divmod reuse' in pair['on']['assembly']:
            # Each recursive invocation must keep its own quotient and remainder
            run = pair['on']['assembly'].split('_run:\n', 1)[1].split('__size_run', 1)[0]
            assert run.count('jsr .loword(__sdivmod32)') == 1, run
            assert 'jsr .loword(_run)' in run, run
            assert pair['on']['master_clocks'] < pair['off']['master_clocks'], name

        if name in ('unsigned_pair', 'signed_pair', 'remainder_first', 'word_pair'):
            calls = re.findall(r'(?:jsr|jmp) .loword\(__(?:[us]div(?:mod)?(?:8|16|32)|[us]mod(?:8|16|32))\)', pair['on']['assembly'])
            assert len(calls) == 1, (name, calls)

            if name == 'word_pair':
                assert '__sdivmod16' in calls[0], calls

            assert pair['on']['master_clocks'] < pair['off']['master_clocks'], name

        if name == 'scratch_clobber':
            stack = batch_results[(name, 'stack')]
            assert '; divmod reuse' in stack['assembly'], name
            pair['stack'] = stack

        if name == 'loop_divisor_scale' and os.environ.get('ZICC_IR') == '1':
            assembly = pair['on']['assembly']
            scaled = assembly.split('_scaled_pairs:\n', 1)[1].split('__size_scaled_pairs', 1)[0]
            assert 'sta f:$004206' in scaled and 'jsr .loword(__udiv16_a)' in scaled, scaled

        if name == 'zero_quotient_prefix' and os.environ.get('ZICC_IR') == '1':
            assembly = pair['on']['assembly']
            fixed = assembly.split('_fixed_length:\n', 1)[1].split('__size_fixed_length', 1)[0]
            runtime = assembly.split('_variable_length:\n', 1)[1].split('__size_variable_length', 1)[0]
            assert re.search(r'\b(?:cmp|cpx|cpy) #\$0180\n', fixed), fixed
            assert '#$0180' not in runtime, runtime

        if name == 'bounded_signed_scale' and os.environ.get('ZICC_IR') == '1':
            assembly = pair['on']['assembly']
            divider = assembly.split('_divide16:\n', 1)[1].split('__size_divide16', 1)[0]
            scale = assembly.split('_scale_pair:\n', 1)[1].split('__size_scale_pair', 1)[0]
            assert '    ora #$F000\n' in divider and '    sbc #$0800\n' not in divider, divider
            assert re.search(r'    (?:cmp|cpx|cpy) z:__arith_\S+\n    bcc ', scale), scale
            assert len(re.findall(r'    sta z:__arith_\S+\n    bpl (\w+)\n'
                                  r'    eor #\$FFFF\n    inc a\n\1 = \*\n    sta z:', scale)) == 2, scale

        report[name] = {key: {field: value[field] for field in ('master_clocks', 'code_bytes')}
                        for key, value in pair.items()}
        print('PASS ' + name + ' ' + str(report[name]), flush=True)

    pair = {key: batch_results[('integer_operations', key)] for key in ('off', 'on')}
    division_call = re.compile(r'\b(?:jsr|jmp) \.loword\((__[us](?:divmod|div|quot|mod)32)\)')
    assert division_call.findall(pair['on']['assembly']) == ['__udiv32', '__sdivmod32']
    assert len(division_call.findall(pair['off']['assembly'])) == 4
    assert pair['on']['master_clocks'] < pair['off']['master_clocks']
    report['integer_operations'] = {key: {field: value[field] for field in ('master_clocks', 'code_bytes')}
                                    for key, value in pair.items()}
    (OUT / 'results.json').write_text(json.dumps(report, indent=2), encoding='utf-8')
    print('PASS integer_operations ' + str(report['integer_operations']), flush=True)


if __name__ == '__main__':
    main()
