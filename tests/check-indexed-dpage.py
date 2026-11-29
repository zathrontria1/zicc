"""Verify full-width native DP,X with D=0 for writable array cursors."""
import os
import importlib.util,json,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];OUT=Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'indexed-dpage-check'
spec=importlib.util.spec_from_file_location('strength_checks',Path(__file__).with_name('check-strength.py'));checks=importlib.util.module_from_spec(spec);spec.loader.exec_module(checks)
CASES={
 'stack_pages':'''int main(void){int a[130],i;for(i=0;i<130;i++)a[i]=i*3+7;for(i=0;i<130;i++)if(a[i]!=i*3+7)return 1;return 0;}''',
 'global_pages':'''unsigned long data[80];void fill(unsigned long *p){int i;for(i=0;i<80;i++)p[i]=0x12340000UL+(unsigned long)i;}int main(void){int i;fill(data);for(i=0;i<80;i++)if(data[i]!=0x12340000UL+(unsigned long)i)return 1;return 0;}''',
 'word_results':'''int change(int *p){int i,old;for(i=0;i<4;i++){old=p[i]++;if(old!=i+1)return 1;p[i]+=3;if(++p[i]!=i+6)return 2;}return 0;}int main(void){int a[4];a[0]=1;a[1]=2;a[2]=3;a[3]=4;if(change(a))return 1;return a[3]!=9;}''',
 'long_results':'''#ifdef __ZICC__
#define NEVER __noinline
#else
#define NEVER
#endif
volatile long start=0xfffeL;volatile int count=3;
int main(void){long a[3],old,base=start;int i;for(i=0;i<count;i++){a[i]=base+i;old=a[i]++;if(old!=base+i)return 1;a[i]+=5L;if(a[i]!=base+i+6)return 2;if(--a[i]!=base+i+5)return 3;}return 0;}''',
 'rom_readonly':'''extern const unsigned long table[4];int sum(const unsigned long * __far p){int i;unsigned long n=0;for(i=0;i<4;i++)n+=p[i];return n!=10UL;}int main(void){return sum(table);}''',
}

def check_ir_symbol_edges():
    source = """
typedef unsigned char U8;
__dpage U8 base[4];
extern U8 top[8];

__noinline U8 read_at(unsigned offset) { return base[offset]; }
__noinline void write_at(unsigned offset, U8 value) { base[offset] = value; }

__noinline unsigned long widen(unsigned last) {
    if (last) return (unsigned long)(U8 * __far)(top + 255);
    return (unsigned long)(U8 * __far)(top + 256);
}

int main(void) {
    unsigned offset = 0x3400u - (unsigned)base;
    volatile U8 *p = (volatile U8 *)0x3400u;

    *p = 0x91;
    if (read_at(offset) != 0x91) return 1;
    write_at(offset, 0x35);
    if (*p != 0x35) return 2;
    if (widen(0) != 0 || widen(1) != 0x7effffUL) return 3;
    return 0;
}
"""
    top = OUT / "top.s"
    top.write_text(".export _top\n_top = $7eff00\n", encoding="ascii")
    obj = top.with_suffix(".o")
    checks.support.run([checks.support.CC65 / "ca65.exe", "-o", obj, top])

    for mode in ("absolute", "dp"):
        result = checks.build("symbol_edges_" + mode, source, True, indexed_dpage=mode == "dp",
                              extra_objects=[obj], extra_flags=["--ir", "--ir-verify"])
        assert "z:_base,x" not in result["assembly"]


def check_guarded_near_displacement():
    source = """
typedef unsigned char U8;

__noinline unsigned guarded_byte(U8 *p) {
    if (p <= (U8 *)0xfcdf)
        return p[0x320];

    return 0xffff;
}

__noinline unsigned wrapped_byte(U8 *p) {
    return p[0x320];
}

int main(void) {
    *(volatile U8 * __far)0x7effffUL = 0x35;
    *(volatile U8 * __far)0x7e0300UL = 0x91;
    *(volatile U8 * __far)0x7f0300UL = 0x72;

    if (guarded_byte((U8 *)0xfcdf) != 0x35 || guarded_byte((U8 *)0xfce0) != 0xffff)
        return 1;

    return wrapped_byte((U8 *)0xffe0) != 0x91;
}
"""
    result = checks.build("guarded_near_displacement", source, True,
                          extra_flags=["--ir", "--ir-verify"])
    assembly = result["assembly"]
    guarded = assembly.split("_guarded_byte:", 1)[1].split("__size_guarded_byte", 1)[0]
    wrapped = assembly.split("_wrapped_byte:", 1)[1].split("__size_wrapped_byte", 1)[0]
    assert "lda a:$0320,x" in guarded, guarded
    assert "adc #$0320" in wrapped and "lda a:$0000,x" in wrapped, wrapped


def check_near_neighbor_guards():
    source = """
typedef unsigned char U8;
#define BYTE(addr) (*(volatile U8 * __far)(addr))

__noinline void neighbors(U8 *p, U8 ink, unsigned cycles) {
    do {
        if (*p == 0xff) {
            ++p;
            continue;
        }

        if (p[-32] == 0)
            p[-32] = ink;

        if (p[-1] == 0)
            p[-1] = ink;

        if (p[1] == 0)
            p[1] = ink;

        if (p[64] == 0)
            p[64] = ink;

        ++p;
    } while (--cycles);
}

int main(void) {
    BYTE(0x7effbfUL) = 0;
    BYTE(0x7eff9fUL) = 0;
    BYTE(0x7effbeUL) = 0x51;
    BYTE(0x7effc0UL) = 0;
    BYTE(0x7effffUL) = 0;
    neighbors((U8 *)0xffbf, 0x39, 1);

    if (BYTE(0x7eff9fUL) != 0x39 || BYTE(0x7effbeUL) != 0x51 ||
        BYTE(0x7effc0UL) != 0x39 || BYTE(0x7effffUL) != 0x39)
        return 1;

    BYTE(0x7efff0UL) = 0;
    BYTE(0x7effd0UL) = 0;
    BYTE(0x7effefUL) = 0;
    BYTE(0x7efff1UL) = 0;
    BYTE(0x7e0030UL) = 0;
    BYTE(0x7f0030UL) = 0x72;
    neighbors((U8 *)0xfff0, 0x65, 1);

    return BYTE(0x7effd0UL) != 0x65 || BYTE(0x7effefUL) != 0x65 ||
           BYTE(0x7efff1UL) != 0x65 || BYTE(0x7e0030UL) != 0x65 ||
           BYTE(0x7f0030UL) != 0x72;
}
"""
    result = checks.build("near_neighbor_guards", source, True,
                          extra_flags=["--ir", "--ir-verify"])
    assembly = result["assembly"]
    neighbors = assembly.split("_neighbors:", 1)[1].split("__size_neighbors", 1)[0]
    assert "cpy #$FFA0" in neighbors, neighbors
    assert "lda a:$0060,y" in neighbors and "sta a:$0060,y" in neighbors, neighbors


def main():
 OUT.mkdir(parents=True, exist_ok=True);checks.OUT=OUT;report={}
 strict_ir=os.environ.get('ZICC_IR')=='1'
 table=OUT/'table.s';table.write_text('.export _table\n.segment "RODATA"\n_table: .dword 1,2,3,4\n',encoding='ascii')
 checks.support.run([checks.support.CC65/'ca65.exe','--cpu','65816','-g','-o',OUT/'table.o',table])
 for name,source in CASES.items():
  host=OUT/(name+'-host.c');host.write_text(source+('\nconst unsigned long table[4]={1,2,3,4};' if name=='rom_readonly' else ''),encoding='ascii');exe=OUT/(name+'-host.exe')
  checks.support.run([ROOT/'tools/msvc.cmd','/nologo','/std:c17','/O2','/Fo'+str(OUT/(name+'-host.obj')),'/Fe'+str(exe),host]);assert subprocess.run([str(exe)],timeout=60).returncode==0,name
  extra=(OUT/'table.o',) if name=='rom_readonly' else ()
  pair={k:checks.build(name+'_'+k,source,True,indexed_dpage=k=='dp',extra_objects=extra) for k in ('absolute','dp')}
  assert 'z:$0000,x' not in pair['absolute']['assembly'],name
  if name in ('rom_readonly','global_pages','word_results') or strict_ir and name=='long_results':assert 'z:$0000,x' not in pair['dp']['assembly']
  else:assert 'z:$0000,x' in pair['dp']['assembly']
  report[name]={k:dict(master_clocks=v['master_clocks']) for k,v in pair.items()}
  print('PASS '+name,flush=True)
 check_ir_symbol_edges()
 check_guarded_near_displacement()
 check_near_neighbor_guards()
 (OUT/'results.json').write_text(json.dumps(report,indent=2),encoding='utf-8')

if __name__=='__main__':main()
