"""Let interrupt handlers index low RAM tables off the symbol and keep the bank $80 / D=$4300 rewrite."""
import importlib.util
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler_check', ROOT / 'tests/check-compiler.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'interrupt-indexing-check'
c.OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / 'tools'))
import interrupt_addressing  # noqa: E402

# A DMA-style table walk: every field comes from the same byte offset, and slot picks a seen[] entry
# from data, so both accesses rely on staying inside their declared arrays
SOURCE = r'''
#include <stdint.h>

#define A1T0 (*(volatile uint16_t * __far)0x004302UL)
#define A1B0 (*(volatile uint8_t * __far)0x004304UL)
#define DAS0 (*(volatile uint16_t * __far)0x004305UL)
#define RDNMI (*(volatile uint8_t * __far)0x004210UL)
#define NMITIMEN (*(volatile uint8_t * __far)0x004200UL)

__loram uint16_t q_bytes[9];
__loram uint16_t q_address[9];
__loram uint16_t q_bank[9];
__loram uint16_t q_slot[9];
__loram uint16_t seen[8];
volatile __loram uint16_t nmi_count;

__interrupt(nmi) void table_nmi(void)
{
    unsigned off = 0;
    uint8_t acknowledge = RDNMI;

    if (nmi_count == 0)
    {
        while (*(uint16_t *)((uint8_t *)q_bytes + off) != 0)
        {
            unsigned slot = *(uint16_t *)((uint8_t *)q_slot + off);

            A1T0 = *(uint16_t *)((uint8_t *)q_address + off);
            A1B0 = *((uint8_t *)q_bank + off);
            DAS0 = *(uint16_t *)((uint8_t *)q_bytes + off);

            // Read the registers back so the stores must have reached them
            seen[slot] = A1T0 ^ DAS0;
            off += 2;
        }
    }

    nmi_count++;
    (void)acknowledge;
}

int main(void)
{
    unsigned i;
    uint8_t acknowledge = RDNMI;

    for (i = 0; i < 8; i++)
    {
        q_bytes[i] = 0x10 + i;
        q_address[i] = 0x1000 + i * 0x111;
        q_bank[i] = 0x7e;
        q_slot[i] = 7 - i;
    }

    q_bytes[8] = 0;
    NMITIMEN = 0x80;

    while (nmi_count < 2)
    {
    }

    NMITIMEN = 0;

    for (i = 0; i < 8; i++)
    {
        if (seen[7 - i] != (uint16_t)((0x1000 + i * 0x111) ^ (0x10 + i)))
        {
            return 1;
        }
    }

    if (A1T0 != 0x1777 || A1B0 != 0x7e || DAS0 != 0x17)
    {
        return 2;
    }

    (void)acknowledge;
    return 0;
}
'''


def handler(text):
    return re.search(r'^__interrupt_body_table_nmi:$.*?^; allocation function \d+ end$', text, re.M | re.S)[0]


def check_codegen():
    source = c.OUT / 'table.c'
    asm = source.with_suffix('.s')
    source.write_text(SOURCE)
    c.run([ROOT / 'build/zicc.exe', source, '-o', asm, '-I', ROOT / 'include'])
    text = asm.read_text()
    body = handler(text)

    # Each table field is one indexed load off its symbol, with no per-field address sums
    for name in ('q_bytes', 'q_address', 'q_bank', 'q_slot', 'seen'):
        assert re.search(rf'a:\.loword\({name}\),[xy]', body), f'{name} is not indexed off its symbol\n{body}'

    assert not re.search(r'adc #\.loword\((q_|seen)', body), f'handler still adds table addresses\n{body}'

    # Branches inside the NMI segment are relaxed like those in CODE
    assert re.search(r'^    b(?:ne|eq) __cg_\w+$', body, re.M), f'handler kept only long branches\n{body}'
    assert not re.search(r'^    b\w\w :\+\n    jmp ', body, re.M), f'handler has a long branch in reach\n{body}'
    return text


def check_index_stores():
    def fold(body, a='.a16', i='.i16'):
        lines = ['__interrupt_body_h:', i, a, *body.splitlines()]
        widths = []
        a_width = i_width = 2

        for line in lines:
            a_width = {'.a8': 1, '.a16': 2}.get(line, a_width)
            i_width = {'.i8': 1, '.i16': 2}.get(line, i_width)
            widths.append((a_width, i_width))

        stores = {n for n, line in enumerate(lines) if line.startswith('    sta ')}
        interrupt_addressing.store_index_registers(lines, stores, widths)
        return '\n'.join(lines[3:])

    # Y goes straight to the register when the next instruction replaces A and its flags
    assert fold('    tya\n    sta a:$2116\n    lda 1,s') == '    sty a:$2116\n    lda 1,s'
    assert fold('    txa\n    sta z:$05\nL = *\n    lda #$0001') == '    stx z:$05\nL = *\n    lda #$0001'

    # A, its flags or its high byte may still be needed, or a long store has no index form
    kept = ['    tya\n    sta a:$2116\n    cmp 1,s', '    tya\n    sta a:$2116\n    bne L',
            '    tya\n    sta a:$2116\n.a8\n    lda #$01', '    tya\n    sta f:$002116\n    lda 1,s']
    for body in kept:
        assert fold(body) == body, body
    assert fold('    tya\n    sta a:$2116\n    lda 1,s', i='.i8') == '    tya\n    sta a:$2116\n    lda 1,s'


def check_selection(text):
    sizes = {name: int(size) for name, size in re.findall(r'^__zicc_object_size_(\w+) = (\d+)$', text, re.M)}
    known = {name: (False, size) for name, size in sizes.items()}

    # Every indexed symbol is a known low RAM object: bank $80 and D=$4300 both apply
    selected = interrupt_addressing.select(text, known, False, True)
    body = handler(selected)
    assert 'lda #$80' in body and 'pea $4300' in body, body
    assert '.assert q_bytes + 19 <= $7E2000' in body, body

    # Direct-page symbols are mirrored in bank $80 too, so both rewrites still apply
    zp_known = dict(known, seen=(True, sizes['seen']))
    zp_body = handler(interrupt_addressing.select(text, zp_known, False, True))
    assert 'lda #$80' in zp_body and 'pea $4300' in zp_body, zp_body

    # Each case must keep bank $7E, while D=$4300 still applies because a:.loword(sym),x ignores D
    cases = {
        'unknown symbol': (dict(known, seen=None), True),
        'no slack for wide reads': (known, False),
    }

    for label, (records, slack) in cases.items():
        records = {name: record for name, record in records.items() if record}
        rewritten = handler(interrupt_addressing.select(text, records, False, slack))
        assert 'lda #$7E' in rewritten and 'lda #$80' not in rewritten, label
        assert 'pea $4300' in rewritten, label

    past = text.replace('a:.loword(q_bank),', 'a:.loword(q_bank+$12),', 1)
    past_body = handler(interrupt_addressing.select(past, known, False, True))
    assert 'lda #$7E' in past_body and 'lda #$80' not in past_body, 'offset past object'
    assert 'pea $4300' in past_body, 'offset past object'


def check_runtime():
    source = c.OUT / 'table-rom.c'
    source.write_text(SOURCE)
    raw = c.OUT / 'table-rom.raw'
    c.run([sys.executable, ROOT / 'tools/build-rom.py', source, '-o', raw], timeout=300)
    sy = {n.removeprefix('__id_'): int(a, 16) for a, n in
          re.findall(r'^al ([0-9A-Fa-f]+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
    rom = raw.with_suffix('.sfc')
    c.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])

    # The handler's DMA register stores must run with the rewritten data bank and direct page. Startup
    # clears the DMA registers too, so count only stores from the handler body
    begin = sy['table_nmi']
    end = min(address for address in sy.values() if address > begin)
    checks = f'''
local stores=0
emu.addMemoryCallback(function()
 local s=emu.getState()
 local pc=(s['cpu.k']<<16)|s['cpu.pc']
 if pc<{begin} or pc>={end} then return end
''' + '''
 require_value(s['cpu.dbr']==0x80,'handler data bank')
 require_value(s['cpu.d']==0x4300,'handler direct page')
 stores=stores+1
end,emu.callbackType.write,0x4302,0x4302)
emu.addMemoryCallback(function()
 require_value(stores==8,'handler stores '..stores)
 print('TABLE_NMI stores='..stores)
end,emu.callbackType.exec,''' + f"{sy['__main_exit']},{sy['__main_exit']})\n"
    output = c.emulate(rom, sy, 0, extra_checks=checks, timeout_seconds=90)
    print(re.search(r'TABLE_NMI .*', output)[0], flush=True)


text = check_codegen()
check_index_stores()
check_selection(text)
check_runtime()
print('PASS: interrupt table indexing, branches, index stores, address selection and real NMI')
