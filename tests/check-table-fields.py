"""Index table entries off the table symbol (a:.loword(table+field),x) in handlers and ordinary functions."""
import importlib.util
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler_check', ROOT / 'tests/check-compiler.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'table-fields-check'
c.OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / 'tools'))
import interrupt_addressing  # noqa: E402

# A VRAM-style queue walked by entry index: word fields, a byte counted down in place and an end
# marker of length 0, plus packed 3-byte entries. Handlers and ordinary functions use the same shapes
SOURCE = r'''
#include <stdint.h>

#define A1T0 (*(volatile uint16_t * __far)0x004302UL)
#define A1B0 (*(volatile uint8_t * __far)0x004304UL)
#define DAS0 (*(volatile uint16_t * __far)0x004305UL)
#define RDNMI (*(volatile uint8_t * __far)0x004210UL)
#define NMITIMEN (*(volatile uint8_t * __far)0x004200UL)

typedef struct
{
    uint16_t vram;
    uint16_t address;
    uint16_t length; // 0 ends the queue
    uint8_t bank;
    uint8_t more; // Counted down in place
} entry_t;

typedef struct __packed
{
    uint8_t lines;
    uint16_t data;
} packed_t;

__loram entry_t q[9];
__loram entry_t log_entry[4];
__loram uint16_t nmi_slot;
__loram packed_t lp[5];
packed_t rp[5];
__loram uint16_t seen[8];
__loram uint16_t nmi_more;
__loram uint16_t nmi_packed;
volatile __loram uint16_t nmi_count;

__interrupt(nmi) void queue_nmi(void)
{
    uint8_t acknowledge = RDNMI;

    if (nmi_count == 0)
    {
        unsigned i = 0;
        unsigned j = 0;
        uint16_t bytes;

        while ((bytes = q[i].length) != 0)
        {
            A1T0 = q[i].address;
            A1B0 = q[i].bank;
            DAS0 = bytes;

            // Read the registers back so the stores must have reached them
            seen[i] = A1T0 ^ DAS0 ^ q[i].vram;

            while (q[i].more != 0)
            {
                --q[i].more;
                nmi_more++;
            }

            i++;
        }

        while (lp[j].lines != 0)
        {
            nmi_packed += lp[j].data;
            --lp[j].lines;
            j++;
        }

        // Fields of one entry outside a loop share one scaled index too
        log_entry[nmi_slot].vram = (uint16_t)i;
        log_entry[nmi_slot].length = (uint16_t)j;
        log_entry[nmi_slot].more = 1;
    }

    nmi_count++;
    (void)acknowledge;
}

__noinline void write_entry(unsigned i, uint16_t vram, uint16_t address, uint8_t bank, uint16_t length)
{
    q[i].vram = vram;
    q[i].address = address;
    q[i].length = length;
    q[i].bank = bank;
    q[i].more = (uint8_t)i;
}

__noinline unsigned drain(void)
{
    unsigned i = 0;
    unsigned sum = 0;

    while (q[i].length != 0)
    {
        sum += q[i].address + q[i].length;

        while (q[i].more != 0)
        {
            --q[i].more;
            sum++;
        }

        i++;
    }

    return sum;
}

__noinline unsigned packed_sum(void)
{
    unsigned j;
    unsigned sum = 0;

    for (j = 0; rp[j].lines != 0; j++)
    {
        sum += rp[j].data;
        --rp[j].lines;
    }

    return sum;
}

int main(void)
{
    unsigned i;
    unsigned expected = 0;
    uint8_t acknowledge = RDNMI;

    for (i = 0; i < 8; i++)
    {
        write_entry(i, 0x2000 + i, 0x1000 + i * 0x111, 0x7e, 0x10 + i);
    }

    q[8].length = 0;

    for (i = 0; i < 4; i++)
    {
        lp[i].lines = (uint8_t)(i + 1);
        lp[i].data = (uint16_t)(0x100 + i);
        rp[i].lines = (uint8_t)(i + 2);
        rp[i].data = (uint16_t)(0x200 + i);
    }

    lp[4].lines = 0;
    rp[4].lines = 0;
    nmi_slot = 2;
    NMITIMEN = 0x80;

    while (nmi_count < 2)
    {
    }

    NMITIMEN = 0;

    for (i = 0; i < 8; i++)
    {
        if (seen[i] != (uint16_t)((0x1000 + i * 0x111) ^ (0x10 + i) ^ (0x2000 + i)) || q[i].more != 0)
        {
            return 1;
        }
    }

    // more counted 0..7, and the first handler pass took one line from each packed entry
    if (nmi_more != 28 || nmi_packed != 0x100 + 0x101 + 0x102 + 0x103 || lp[0].lines != 0 || lp[3].lines != 3)
    {
        return 2;
    }

    if (A1T0 != 0x1777 || A1B0 != 0x7e || DAS0 != 0x17)
    {
        return 3;
    }

    if (log_entry[2].vram != 8 || log_entry[2].length != 4 || log_entry[2].more != 1 || log_entry[1].more != 0)
    {
        return 6;
    }

    for (i = 0; i < 8; i++)
    {
        write_entry(i, 0, i, 0x7e, 1);
        expected += i + 1 + i;
    }

    if (drain() != expected || q[7].more != 0)
    {
        return 4;
    }

    if (packed_sum() != 0x200 + 0x201 + 0x202 + 0x203 || rp[0].lines != 1 || rp[3].lines != 4)
    {
        return 5;
    }

    (void)acknowledge;
    return 0;
}
'''


def function(text, name):
    return re.search(rf'^{name}:$.*?^__size_{name} = ', text, re.M | re.S)[0]


def handler(text):
    return re.search(r'^__interrupt_body_queue_nmi:$.*?^; allocation function \d+ end$', text, re.M | re.S)[0]


def check_codegen():
    source = c.OUT / 'table.c'
    asm = source.with_suffix('.s')
    source.write_text(SOURCE)
    c.run([ROOT / 'build/zicc.exe', source, '-o', asm, '-I', ROOT / 'include', '--large-rom-objects'])
    text = asm.read_text()
    bodies = {'queue_nmi': handler(text), 'drain': function(text, 'drain'),
              'packed_sum': function(text, 'packed_sum')}

    # Every field is the table plus its offset, indexed by a byte offset that steps by the entry size
    expected = {
        'queue_nmi': [r'lda a:\.loword\(q\+\$0004\),[xy]', r'lda a:\.loword\(q\+\$0002\),[xy]',
                      r'lda a:\.loword\(q\+\$0006\),[xy]', r'a:\.loword\(q\),[xy]',
                      r'(dec|sta) a:\.loword\(q\+\$0007\),[xy]', r'a:\.loword\(lp\+\$0001\),[xy]',
                      r'(dec|sta) a:\.loword\(lp\),[xy]', r'sta a:\.loword\(log_entry\),[xy]',
                      r'sta a:\.loword\(log_entry\+\$0004\),[xy]', r'sta a:\.loword\(log_entry\+\$0007\),[xy]'],
        'drain': [r'a:\.loword\(q\+\$0004\),[xy]', r'a:\.loword\(q\+\$0002\),[xy]',
                  r'(dec|sta) a:\.loword\(q\+\$0007\),[xy]', r'adc #\$0008'],
        'packed_sum': [r'a:\.loword\(rp\+\$0001\),[xy]', r'(dec|sta) a:\.loword\(rp\),[xy]'],
    }

    for name, patterns in expected.items():
        body = bodies[name]

        for pattern in patterns:
            assert re.search(pattern, body), f'{name} lacks {pattern}\n{body}'

        # No cursor starts at the table's address, and no access adds it to an index first
        assert not re.search(r'(ld[xy]|adc) #\.loword\((q|lp|rp|log_entry)\)', body), f'{name} builds a pointer\n{body}'
        assert not re.search(r'a:\$[0-9A-F]{4},[xy]', body), f'{name} indexes off a pointer\n{body}'

    # The packed walk steps by its odd stride
    assert re.search(r'(in[xy]\n    in[xy]\n    in[xy]|adc #\$0003)', bodies['packed_sum']), bodies['packed_sum']
    return text


def check_selection(text):
    sizes = {name: int(size) for name, size in re.findall(r'^__zicc_object_size_(\w+) = (\d+)$', text, re.M)}
    known = {name: (False, size) for name, size in sizes.items() if name != 'rp'}

    # Every handler operand is a known low RAM object or an MMIO register: bank $80 applies
    body = handler(interrupt_addressing.select(text, known, False, True))
    assert 'lda #$80' in body, body


def check_runtime():
    source = c.OUT / 'table-rom.c'
    source.write_text(SOURCE)
    raw = c.OUT / 'table-rom.raw'
    c.run([sys.executable, ROOT / 'tools/build-rom.py', source, '-o', raw], timeout=300)
    sy = {n.removeprefix('__id_'): int(a, 16) for a, n in
          re.findall(r'^al ([0-9A-Fa-f]+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
    rom = raw.with_suffix('.sfc')
    c.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])

    # The handler's DMA register stores must run with the rewritten data bank. Startup clears the DMA
    # registers too, so count only stores from the handler body
    begin = sy['queue_nmi']
    end = min(address for address in sy.values() if address > begin)
    checks = f'''
local stores=0
emu.addMemoryCallback(function()
 local s=emu.getState()
 local pc=(s['cpu.k']<<16)|s['cpu.pc']
 if pc<{begin} or pc>={end} then return end
''' + '''
 require_value(s['cpu.dbr']==0x80,'handler data bank')
 stores=stores+1
end,emu.callbackType.write,0x4302,0x4302)
emu.addMemoryCallback(function()
 require_value(stores==8,'handler stores '..stores)
 print('QUEUE_NMI stores='..stores)
end,emu.callbackType.exec,''' + f"{sy['__main_exit']},{sy['__main_exit']})\n"
    output = c.emulate(rom, sy, 0, extra_checks=checks, timeout_seconds=90)
    print(re.search(r'QUEUE_NMI .*', output)[0], flush=True)


text = check_codegen()
check_selection(text)
check_runtime()
print('PASS: table entry fields off the symbol in handlers and functions, packed strides, bank $80 NMI')
