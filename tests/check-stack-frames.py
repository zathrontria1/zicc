"""Stack-relative frames: Y-frame functions rewritten to N,s addressing.

The same fixtures are compiled with the conversion and with
--no-stack-frames, executed in Mesen (return value and stack balance) and
checked against MSVC. The IR backend can preserve Y for a normal register
value even when the frame itself uses stack-relative addressing.
"""
import os
import importlib.util
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'stack-frame-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = r'''
#ifdef _MSC_VER
#define __far
#define __dpage
#define __noinline __declspec(noinline)
#endif
__dpage volatile unsigned long * __far frame_pointer;
volatile unsigned long frame_values[4];
__noinline unsigned long wide_indexed_frame(unsigned char i) {
    volatile unsigned char local[280];
    unsigned long word;

    local[0] = 0x32;
    local[279] = 0x44;
    word = frame_pointer[i];
    return word + local[0] + local[279];
}

int calls;
volatile int minimum_argument = -32768;
int factorial(int n){if(n<2)return 1;return n*factorial(n-1);}
int fibonacci(int n){int left,right;if(n<2)return n;left=fibonacci(n-1);right=fibonacci(n-2);return left+right;}
int mix3(int a,int b,int c){calls++;return a*3+b*5-c;}
int stack_args(int a,int b,int c,int d){int t=a*b;t+=mix3(c,d,a);return t-c+d;}
int forward(int a,int b,int c){return mix3(a,b,c)+mix3(c,b,a);}
int large(int a){int x=a+1,y=a*3,z=a-7,w;w=mix3(x,y,z);w+=mix3(z,y,x);return x+y+z+w;}
int branches(int a,int b){int t=a-b;if(t>0){t=mix3(t,a,b);}else{t=mix3(b,t,a)+1;}return t+a;}
unsigned char bytes(unsigned char a,int b){unsigned char c=(unsigned char)(a+3);int r=mix3(b,c,a);c=(unsigned char)(c+r);return c;}
long wide(long a,int b){long t=a+b;t+=mix3(b,b,b);return t*2L;}
int args_sum(int a,int b,int c,int d){int t=mix3(a,b,c);t=mix3(t,c,d)+t;return t+c+d;}
int nested(int n){int s=0;while(n>0){s+=mix3(n,s,1);n=n-1;}return s;}
int bounded_choice(unsigned n,int x,int y,int z){
    unsigned b=n&3U;
    int t=mix3(x,y,z);
    return (b>100 ? x : t+y)+z;
}
void fill_local(int *words, int value){
    int *end=words+256;
    while(end!=words){
        *--end=value; *--end=value; *--end=value; *--end=value;
    }
}
int addressed_array(int value){
    int words[256];
    fill_local(words,value);
    return words[0];
}
int main(void){
 frame_values[2] = 0x12345678UL;
 frame_pointer = frame_values;
 if(wide_indexed_frame(2) != 0x123456eeUL)return 13;
 if(addressed_array(6)!=6)return 12;
 if(factorial(6)!=720||fibonacci(10)!=55||fibonacci(minimum_argument)!=-32768)return 1;
 calls=0;if(stack_args(3,4,5,6)!=12+(15+30-3)-5+6||calls!=1)return 2;
 if(forward(1,2,3)!=(3+10-3)+(9+10-1)||calls!=3)return 3;
 if(large(10)!=11+30+3+(33+150-3)+(9+150-11))return 4;
 if(branches(9,4)!=mix3(5,9,4)+9)return 5;
 if(branches(4,9)!=mix3(9,-5,4)+1+4)return 6;
 if(bytes(250,2)!=(unsigned char)(253+mix3(2,253,250)))return 7;
 if(wide(100000L,7)!=(100007L+mix3(7,7,7))*2L)return 8;
 if(nested(4)!=2696)return 9;
 if(args_sum(1,2,3,4)!=mix3(10,3,4)+10+3+4)return 10;
 if(bounded_choice(1024,1,2,3)!=15)return 11;
 return 0;}
'''

GUARDED_FRAME = '''
static unsigned words[511];
void observe_limit(unsigned last, unsigned base, unsigned coefficient);
void observe_word(unsigned value);

void process_words(unsigned count)
{
    unsigned last, i;

    if (count > 896u) {
        return;
    }

    last = ((count * 9u + 15u) >> 4) + 6u;

    for (i = 0; i <= last; ++i) {
        words[i] = 0;
    }

    observe_limit(last, 8u, 24u);
    observe_limit(last, 57u, 8u);
    observe_limit(last, 239u, 4u);
    observe_word(words[0]);

    if (count) {
        observe_word('.');
    }

    while (count) {
        unsigned pair = 0u;

        for (i = last; i != 0u; --i) {
            unsigned value = words[i] * 100u + pair;

            words[i] = value & 63u;
            pair = value >> 6;
        }

        --last;
        observe_word(pair / 10u);

        if (--count) {
            observe_word(pair % 10u);
            --count;
        }
    }
}

typedef struct
{
    int x;
    int y;
    unsigned char pad[19];
    unsigned char hp;
    unsigned char state;
} guarded_actor_t;

typedef struct
{
    int left;
    int top;
    int right;
    int bottom;
} guarded_reach_t;

typedef struct
{
    int a;
    int b;
    int c;
} guarded_triple_t;

unsigned guarded_count;
const int * __far guarded_targets;

__noinline static void fill_guarded_reach(const guarded_actor_t *actor, guarded_reach_t *box)
{
    box->left = actor->x - 7;
    box->top = actor->y - 14;
    box->right = actor->x + 6;
    box->bottom = actor->y - 1;
}

__noinline static void fill_guarded_triple(const guarded_actor_t *actor, guarded_triple_t *triple)
{
    triple->a = actor->x + 1;
    triple->b = actor->y + 2;
    triple->c = actor->x + actor->y;
}

// Large delayed frame (> 8 bytes) after a bcc guard whose body starts with &reach
__noinline int check_guarded_reach(const guarded_actor_t *actor)
{
    unsigned count = guarded_count;

    if (count == 0u || actor->state != 0u) {
        return 0;
    }

    guarded_reach_t reach;
    const int * __far p = guarded_targets;

    fill_guarded_reach(actor, &reach);

    while (count != 0u) {
        int tx = p[0];
        int ty = p[1];

        if (reach.left < tx + 16 && reach.right >= tx &&
            reach.top < ty + 16 && reach.bottom >= ty) {
            return reach.left + reach.top + reach.right + reach.bottom;
        }

        p += 2;
        --count;
    }

    return -1;
}

// Medium delayed frame (6 bytes) after a bcc guard whose body starts with &triple
__noinline int check_guarded_triple(const guarded_actor_t *actor)
{
    if (guarded_count == 0u || actor->state != 0u) {
        return 0;
    }

    guarded_triple_t triple;

    fill_guarded_triple(actor, &triple);
    return triple.a + triple.b + triple.c;
}
'''

GUARDED_FRAME_DRIVER = '''
typedef struct
{
    int x;
    int y;
    unsigned char pad[19];
    unsigned char hp;
    unsigned char state;
} guarded_actor_t;

void process_words(unsigned count);
int check_guarded_reach(const guarded_actor_t *actor);
int check_guarded_triple(const guarded_actor_t *actor);
extern unsigned guarded_count;
extern const int * __far guarded_targets;
volatile unsigned limit, checksum;

void observe_limit(unsigned last, unsigned base, unsigned coefficient)
{
    limit = last + base + coefficient;
}

void observe_word(unsigned value)
{
    checksum += 1u + value;
}

int main(void)
{
    static const int targets[4] = {10, 10, 196, 80};
    guarded_actor_t actor = {200, 94, {0}, 30, 0};

    process_words(219u);

    if (limit != 373u || checksum != 267u) {
        return 1;
    }

    process_words(897u);

    if (limit != 373u || checksum != 267u) {
        return 2;
    }

    process_words(0u);

    if (limit != 249u || checksum != 268u) {
        return 3;
    }

    guarded_targets = targets;
    guarded_count = 0u;

    if (check_guarded_reach(&actor) != 0 || check_guarded_triple(&actor) != 0) {
        return 4;
    }

    guarded_count = 2u;
    actor.state = 1u;

    if (check_guarded_reach(&actor) != 0 || check_guarded_triple(&actor) != 0) {
        return 5;
    }

    actor.state = 0u;

    if (check_guarded_reach(&actor) != (193 + 80 + 206 + 93)) {
        return 6;
    }

    if (check_guarded_triple(&actor) != (201 + 96 + 294)) {
        return 7;
    }

    return 0;
}
'''
CONVERTED = ('factorial', 'fibonacci', 'large', 'branches', 'bytes', 'nested', 'args_sum', 'wide', 'bounded_choice')
Y_WRITES = re.compile(r'^    (?:phy|ply|tay|txy|ldy|iny|dey)\b', re.M)


def body(assembly, name):
    return assembly.split('\n'+name+':\n', 1)[1].split('__size_' + name, 1)[0]


def recursive_frame_checks(labels, expect_shared_word):
    first = labels['fibonacci']
    after = labels['mix3']
    assert first < after

    # Watch the instructions of each individual invocation, including both early return paths
    return f'''
local frames = {{}}
local base_returns, recursive_returns = 0, 0
emu.addMemoryCallback(function(address)
    if done then return end
    local state = emu.getState()
    local sp = state['cpu.sp']
    if address == {first} then
        frames[#frames + 1] = {{sp=sp, low=sp, n=state['cpu.x'], y=state['cpu.y'],
                                d=state['cpu.d'], bank=state['cpu.dbr']}}
    end
    local frame = frames[#frames]
    frame.low = math.min(frame.low, sp)
    if emu.read(address, emu.memType.snesMemory, false) == 0x60 then
        local base = frame.n < 2 or frame.n >= 0x8000
        local expected = frame.n
        if base then
            base_returns = base_returns + 1
        else
            recursive_returns = recursive_returns + 1
            local left, right = 0, 1
            for i=1,frame.n do left, right = right, left + right end
            expected = left
        end
        require_value(state['cpu.a'] == expected, 'recursive result')
        require_value(sp == frame.sp and state['cpu.y'] == frame.y and
                      state['cpu.d'] == frame.d and state['cpu.dbr'] == frame.bank, 'recursive ABI')
        if {str(expect_shared_word).lower()} then
            require_value(frame.sp - frame.low == (base and 0 or 2), 'recursive frame depth '..frame.n..'/'..(frame.sp-frame.low))
        end
        frames[#frames] = nil
    end
end, emu.callbackType.exec, {first}, {after - 1})
emu.addMemoryCallback(function()
    if done then return end
    require_value(#frames == 0 and base_returns == 90 and recursive_returns == 88,
                  'recursive paths '..base_returns..'/'..recursive_returns)
end, emu.callbackType.exec, {labels['__main_exit']}, {labels['__main_exit']})
'''


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    results = {}
    # Disabling direct-page homes makes stack traffic visible in the assembly
    for name, flags in (('default', []), ('converted', ['--no-dp-homes']),
                        ('framed', ['--no-dp-homes', '--no-stack-frames'])):
        cfile, rom, labels = support.compile_case(name, SOURCE, extra_objects=extra, flags=flags)
        checks = recursive_frame_checks(labels, os.environ.get('ZICC_IR') == '1' and name == 'default')
        results[name] = support.emulate(rom, labels, 0, extra_checks=checks)
        if name == 'converted':
            exe = OUT / 'host.exe'
            support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                         '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
            assert subprocess.run([str(exe)], timeout=60).returncode == 0
    converted = (OUT / 'converted.s').read_text()
    framed = (OUT / 'framed.s').read_text()
    ir_backend = os.environ.get('ZICC_IR') == '1'

    for name in CONVERTED:
        part = body(converted, name)
        forced = body(framed, name)

        if ir_backend:
            # Y can hold a regular value. Only the stack-to-Y setup makes it a frame pointer
            assert not re.search(r'    (?:tsc|tcs)\n    tay\n', part), (name, part)
            assert re.search(r'    (?:tsc|tcs)\n    tay\n', forced), (name, forced)
            assert ',y\n' in forced, (name, forced)
        else:
            assert not Y_WRITES.search(part) and ',y\n' not in part, (name, part)
            assert '    tay\n' in forced, name

    if ir_backend:
        for assembly in (converted, framed):
            wide = body(assembly, 'wide_indexed_frame')
            assert wide.count('lda [frame_pointer],y') == 2, wide
            assert '    iny\n    iny\n' in wide, wide

        wide_result = body(converted, 'wide')
        # The result waits in DP while the frame is released, with tcs or by popping its words
        assert re.search(r'    (tcs|pla)\n    lda z:\S+\n    rts', wide_result), wide_result
    else:
        assert '    pla\n' in body(converted, 'wide')

    kernel = OUT / 'guarded-frame.c'
    driver = OUT / 'guarded-driver.c'
    kernel.write_text(GUARDED_FRAME, encoding='ascii')
    driver.write_text(GUARDED_FRAME_DRIVER, encoding='ascii')
    raw = OUT / 'guarded-frame.raw'
    rom = raw.with_suffix('.sfc')
    support.run([sys.executable, ROOT / 'tools/build-rom.py', driver, kernel, '-o', raw])
    support.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])
    symbols = {name.removeprefix('__id_'): int(address, 16) for address, name in
               re.findall(r'^al (\w+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
    symbols['main'] = symbols['main']
    support.emulate(rom, symbols, 0)

    print(f'PASS: {len(CONVERTED)} stack-relative frames, indexed wide load, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
