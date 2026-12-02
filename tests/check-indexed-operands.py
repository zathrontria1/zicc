"""Check which array accesses can use indexed instructions and when the compiler needs its usual address calculation."""
import importlib.util,json,os,re,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('indexed_support',ROOT/'tests/check-compiler.py')
support=importlib.util.module_from_spec(spec);spec.loader.exec_module(support)
OUT=support.OUT

SOURCE=r'''
#include <stdint.h>
int words[16];
unsigned bits[16];
int8_t bytes[16];
struct Row { char a,b,c; } rows[16];
union Buffer { unsigned char bytes[64]; unsigned word; } buffer;
volatile int opaque;
int calls,index_value;
int addend;
__noinline int get_index(void){calls++;return index_value;}
__noinline int change(void){index_value=7;words[1]=100;return 7;}
__noinline int read_word(int i){return words[i];}
__noinline int read_bounded_word(unsigned i)
{
    if (i >= 16u) {
        return -321;
    }

    return words[i];
}
__noinline int add_bounded_word(unsigned i, int add)
{
    if (i >= 16u) {
        return -321;
    }

    return add + words[i];
}
__noinline void write_bounded_word(unsigned i, int value)
{
    if (i < 16u) {
        words[i] = value;
    }
}
__noinline int read_byte(int i){return bytes[i];}
__noinline int arithmetic(int a,int i){return (a+words[i])^(a-words[i]);}
__noinline unsigned bitops(unsigned n,int i){return (n+bits[i])^(n-bits[i])^(n&bits[i])^(n|bits[i]);}
__noinline int fixed_fallback(void){return words[2];}
__noinline int compare(int a,int i){return (a<words[i])+2*(a>words[i])+4*(a==words[i]);}
__noinline int scaled(int i,int v){buffer.bytes[i*4+3]=v;return buffer.bytes[i*4+3];}
__noinline int member(int i,int v){rows[i].c=v;return rows[i].c;}
__noinline int compound(int i,int n){words[i]+=n;words[i]-=n;words[i]^=n;words[i]^=n;return words[i];}
__noinline void indexed_sum(int i){words[i]=words[i]+addend;}
__noinline int snapshot(void){index_value=1;words[1]=3;int i=get_index();words[i]+=change();return words[1];}
__noinline int once(void){index_value=3;return words[get_index()]=17;}
__noinline int nested(int a){return a+words[get_index()];}
volatile unsigned char volatile_bytes[4];
__noinline int volatile_fallback(int i){volatile_bytes[i]=3;return volatile_bytes[i];}
long wide[4];
__noinline long wide_fallback(int i,long n){wide[i]=n;return wide[i];}
__noinline int local_fallback(int i){int a[4];a[i]=9;return a[i];}
__noinline int pointer_fallback(int *p,int i){return p[i];}
extern unsigned edge[8];
__noinline unsigned boundary(int i,unsigned n){edge[i]=n;return edge[i];}
struct Pair { unsigned x,y; } src[8],dst[8];
__noinline void parallel(unsigned count){
 struct Pair *p=src,*q=dst;
 struct Pair *end=src+count;
 while(p!=end){
  if(p->x==99){p->x=3;continue;}
  q->x=p->x+q->y;
  q->y=p->y;
  p++;q++;
 }
}
__noinline unsigned casted(unsigned off){
 return *(unsigned*)((unsigned char*)src+2+off)+*(unsigned*)((unsigned char*)dst+off);
}
struct Writer { unsigned *next; unsigned sum,position; } writer;
static void append_pair(unsigned x,unsigned y){
 *writer.next++=x;
 *writer.next++=y;
 writer.sum+=x+y;
 if(++writer.position==2)writer.position=0;
}
__noinline void append_many(unsigned n){
 unsigned i;writer.next=bits;writer.position=0;writer.sum=0;
 for(i=0;i<n;i++)append_pair(i,i+7);
}
unsigned group[32];
volatile unsigned offsets[3];
volatile unsigned observed[3];
__noinline void gather(void)
{
    volatile unsigned *index = offsets;
    volatile unsigned *result = observed;

    do
    {
        unsigned off = *index;
        uint8_t *base = (uint8_t *)group;
        unsigned value = *(unsigned *)(base + off + 2) +
                         *(unsigned *)(base + off + 6) +
                         *(unsigned *)(base + off + 10) +
                         *(unsigned *)(base + off + 14) +
                         *(unsigned *)(base + off + 18);
        *result++ = value;
        index++;
    } while (index != offsets + 3);
}

// A byte offset into a declared object stays inside it, so strict IR folds the field into sym+disp,x
struct Actor { uint16_t x, y; uint8_t pad[16]; uint8_t kind; uint8_t hp; } actors[8];
uint16_t glyph_rows[64];

__noinline uint8_t object_field(unsigned offset)
{
    return *((uint8_t *)actors + offset + 20);
}

__noinline void object_rows(unsigned offset, uint16_t value)
{
    uint16_t *dest = (uint16_t *)((uint8_t *)glyph_rows + offset);

    dest[0] |= value;
    dest[1] |= value;
    dest[8] = value;
}

// A pointer of unknown origin keeps its 16-bit wrap
__noinline uint16_t unknown_origin(uint16_t *pointer, unsigned i)
{
    return pointer[i + 3];
}

// A signed index may step back below the displacement
__noinline uint8_t signed_back(int i)
{
    return *((uint8_t *)actors + 22 + i);
}

// The unsigned index sum wraps to a small subscript, so its constant cannot join the operand
uint8_t wrap_bytes[64];

__noinline uint8_t wrapped_index(unsigned k)
{
    return wrap_bytes[(uint16_t)(k + 40U)];
}

__noinline void strided_clear_loop(unsigned offset, unsigned count)
{
    for (unsigned i = 0; i < count; ++i, ++offset) {
        glyph_rows[offset] = 0;
        glyph_rows[offset + 8] = 0;
    }
}

__noinline void strided_mask_loop(unsigned offset, unsigned count, uint16_t mask)
{
    for (unsigned i = 0; i < count; ++i, ++offset) {
        glyph_rows[offset] &= mask;
        glyph_rows[offset + 8] &= mask;
    }
}

__noinline void ptr_pair_clear(uint16_t *p, unsigned count)
{
    for (unsigned i = 0; i < count; ++i, ++p) {
        p[0] = 0;
        p[8] = 0;
    }
}

__noinline void volatile_pair_clear(volatile uint16_t *p, unsigned count)
{
    for (unsigned i = 0; i < count; ++i, ++p) {
        p[0] = 0;
        p[8] = 0;
    }
}

__noinline void dom_switch_clear(uint16_t *p, unsigned count)
{
    p[0] = 0;
    p[8] = 0;

    switch (count) {
    case 4: p[3] = 0; p[11] = 0;
    case 3: p[2] = 0; p[10] = 0;
    case 2: p[1] = 0; p[9] = 0;
    }
}

__noinline void sibling_branch_clear(uint16_t *p, unsigned cond)
{
    if (cond) {
        p[0] = 0;
    } else {
        p[8] = 0;
    }
}

__noinline void volatile_dom_clear(volatile uint16_t *p, unsigned cond)
{
    p[0] = 0;

    if (cond) {
        p[8] = 0;
    }
}

__noinline int check_object_folds(void)
{
    actors[2].kind = 9;
    actors[2].pad[1] = 4;
    glyph_rows[3] = 1;
    glyph_rows[4] = 2;

    object_rows(6, 0x30);

    if (object_field(2 * sizeof(struct Actor)) != 9 || signed_back(2 * sizeof(struct Actor) - 17) != 4)
        return 1;

    if (glyph_rows[3] != 0x31 || glyph_rows[4] != 0x32 || glyph_rows[11] != 0x30)
        return 2;

    wrap_bytes[34] = 77;

    if (wrapped_index(65530U) != 77)
        return 3;

    if (unknown_origin(glyph_rows + 1, 7) != 0x30)
        return 4;

    for (unsigned i = 0; i < 32; ++i) {
        glyph_rows[i] = 0x55AAU;
    }

    strided_clear_loop(2, 3);

    if (glyph_rows[1] != 0x55AAU || glyph_rows[2] != 0 || glyph_rows[4] != 0 ||
        glyph_rows[5] != 0x55AAU || glyph_rows[10] != 0 || glyph_rows[12] != 0 ||
        glyph_rows[13] != 0x55AAU) {
        return 5;
    }

    strided_mask_loop(16, 2, 0x0F0FU);

    if (glyph_rows[15] != 0x55AAU || glyph_rows[16] != 0x050AU || glyph_rows[17] != 0x050AU ||
        glyph_rows[18] != 0x55AAU || glyph_rows[24] != 0x050AU || glyph_rows[25] != 0x050AU ||
        glyph_rows[26] != 0x55AAU) {
        return 6;
    }

    ptr_pair_clear(glyph_rows + 16, 2);

    if (glyph_rows[16] != 0 || glyph_rows[17] != 0 || glyph_rows[24] != 0 || glyph_rows[25] != 0) {
        return 7;
    }

    glyph_rows[16] = 0x1234U;
    glyph_rows[24] = 0x5678U;
    volatile_pair_clear(glyph_rows + 16, 1);

    if (glyph_rows[16] != 0 || glyph_rows[24] != 0) {
        return 8;
    }

    for (unsigned i = 0; i < 32; ++i) {
        glyph_rows[i] = 0x55AAU;
    }

    dom_switch_clear(glyph_rows + 16, 4);

    if (glyph_rows[16] != 0 || glyph_rows[19] != 0 || glyph_rows[20] != 0x55AAU ||
        glyph_rows[24] != 0 || glyph_rows[27] != 0 || glyph_rows[28] != 0x55AAU) {
        return 9;
    }

    glyph_rows[16] = 0x1111U;
    glyph_rows[24] = 0x2222U;
    sibling_branch_clear(glyph_rows + 16, 0);

    if (glyph_rows[16] != 0x1111U || glyph_rows[24] != 0) {
        return 10;
    }

    glyph_rows[16] = 0x3333U;
    glyph_rows[24] = 0x4444U;
    volatile_dom_clear(glyph_rows + 16, 1);

    if (glyph_rows[16] != 0 || glyph_rows[24] != 0) {
        return 11;
    }

    return 0;
}
extern uint16_t cursor_positions[4], cursor_ages[4], cursor_velocities[4];
uint16_t *volatile cursor_end_pointer;
volatile uint16_t cursor_checksum, cursor_visits, cursor_age_replacements, cursor_velocity_replacements;

__noinline static void cursor_replace_age(uint16_t *age)
{
    *age = 7;
    cursor_end_pointer = cursor_positions + 8;
    ++cursor_age_replacements;
}

__noinline static void cursor_replace_velocity(uint16_t *velocity)
{
    *velocity = 13;
    cursor_end_pointer = cursor_positions + 6;
    ++cursor_velocity_replacements;
}

__noinline static void cursor_scan(void)
{
    uint16_t *position = cursor_positions;
    uint16_t *age = cursor_ages;
    uint16_t *velocity = cursor_velocities;
    uint16_t *end = cursor_end_pointer;

    while (position != end)
    {
        if (*age == 2)
        {
            cursor_replace_age(age);
            end = cursor_end_pointer;
            continue;
        }

        if (*velocity == 10)
        {
            cursor_replace_velocity(velocity);
            end = cursor_end_pointer;
            continue;
        }

        cursor_checksum = (cursor_checksum << 1) ^ *position ^ (*age + *velocity);
        cursor_visits++;
        position += 2;
        age += 2;
        velocity += 2;
    }
}

static int check_parallel_cursor(void)
{
    cursor_positions[0] = 1;
    cursor_positions[2] = 5;
    cursor_positions[4] = 9;
    cursor_ages[0] = 2;
    cursor_ages[2] = 3;
    cursor_ages[4] = 4;
    cursor_velocities[0] = 6;
    cursor_velocities[2] = 10;
    cursor_velocities[4] = 8;
    cursor_end_pointer = cursor_positions + 4;
    cursor_scan();

    return cursor_checksum != 31 || cursor_visits != 3 || cursor_age_replacements != 1 || cursor_velocity_replacements != 1;
}

int main(void){
 int i,a,b,expected;
 opaque=15;
 for(i=0;i<=opaque;i++){words[i]=i*17-120;bits[i]=i*257;bytes[i]=(int8_t)(i*17);}
 for(i=0;i<=opaque;i++){
  a=i*17-120;b=i*17;expected=b<128?b:b-256;
  if(read_word(i)!=a||read_byte(i)!=expected)return 1;
  if(read_bounded_word((unsigned)i)!=a)return 20;
  if(add_bounded_word((unsigned)i,31)!=a+31)return 22;
  if(arithmetic(31,i)!=((31+a)^(31-a)))return 2;
  if(bitops(0xF000U,i)!=((0xF000U+bits[i])^(0xF000U-bits[i])^(0xF000U&bits[i])^(0xF000U|bits[i])))return 15;
  if(compare(a,i)!=4||compare(a-1,i)!=1||compare(a+1,i)!=2)return 3;
  if(compound(i,23)!=a)return 4;
  if(scaled(i,i+128)!=i+128||member(i,i+128)!=i+128)return 5;
 }
 calls=0;if(snapshot()!=107||calls!=1||index_value!=7)return 6;
 calls=0;if(once()!=17||calls!=1||words[3]!=17)return 7;
 if(nested(100)!=117||calls!=2)return 8;
 if(volatile_fallback(opaque&3)!=3||local_fallback(opaque&3)!=9)return 9;
 if(wide_fallback(opaque&3,0x12345678L)!=0x12345678L)return 10;
 if(pointer_fallback(words,3)!=17)return 11;
 words[3]=-32768;if(compare(32767,3)!=2)return 12;
 words[3]=32767;if(compare(-32768,3)!=1)return 13;
 for(i=0;i<8;i++)if(boundary(i,0x8000U+i)!=(0x8000U+i))return 14;
 src[0].x=99;src[0].y=12;dst[0].y=6;src[1].x=7;src[1].y=13;dst[1].y=2;
 parallel(opaque&2);
 if(src[0].x!=3||dst[0].x!=9||dst[0].y!=12||dst[1].x!=9||dst[1].y!=13)return 16;
 if(casted((opaque&1)*4)!=22)return 17;
 append_many(opaque&3);
 if(writer.next!=bits+6||writer.sum!=27||writer.position!=1||bits[0]!=0||bits[5]!=9)return 18;
 words[2]=100;words[6]=-19;addend=14;
 indexed_sum(opaque&6);indexed_sum(opaque&2);
 if(words[2]!=114||words[6]!=-5)return 19;
 if(read_bounded_word((unsigned)opaque+1u)!=-321)return 21;
 if(add_bounded_word((unsigned)opaque+1u,31)!=-321)return 23;
 write_bounded_word((unsigned)opaque,401);
 write_bounded_word((unsigned)opaque|0x8000u,400);
 if(words[15]!=401)return 24;
 for (unsigned n = 0; n < 32; ++n)
     group[n] = 3 * n + 1;

 offsets[0] = 4;
 offsets[1] = 44;
 offsets[2] = 0;
 gather();

 if (observed[0] != 110 || observed[1] != 410 || observed[2] != 80)
     return 25;
 if (check_parallel_cursor())
     return 26;
 if (check_object_folds())
     return 27;
 return 0;
}
'''

def body(assembly,name):return assembly.split('\n'+name+':',1)[1].split('__size_'+name,1)[0]

def main():
 OUT.mkdir(parents=True,exist_ok=True)
 external=OUT/'indexed-boundary.s'
 external.write_text(
     '.export edge, cursor_positions, cursor_ages, cursor_velocities\n'
     'edge = $FFF0\n'
     '.segment "BSS"\n'
     'cursor_positions: .res 20\n'
     'cursor_ages: .res 20\n'
     'cursor_velocities: .res 20\n'
 )
 obj=external.with_suffix('.o');support.run([support.CC65/'ca65.exe','-o',obj,external])
 runtime=ROOT/'build/integers.o'
 source = SOURCE
 rows=[]
 for name,flags in [('selected',[]),('disabled',['--no-indexed-operands']),
                    ('general',['--no-body-optimizations','--no-line-passes','--no-stack-frames','--no-dp-homes','--no-region-homes'])]:
  _,rom,labels=support.compile_case('indexed_'+name,source,extra_objects=[obj,runtime],flags=['-I',ROOT/'include',*flags])
  support.emulate(rom,labels,0)

  # Strict IR folds in-object offsets into the symbol and keeps wrapping elsewhere
  if os.environ.get('ZICC_IR') == '1' and name == 'selected':
   assembly = rom.with_suffix('.s').read_text()

   assert 'lda a:.loword(actors+$0014),x' in body(assembly, 'object_field')
   assert 'ora a:.loword(glyph_rows+$0002),x' in body(assembly, 'object_rows')
   assert 'sta a:.loword(glyph_rows+$0010),x' in body(assembly, 'object_rows')
   assert 'a:.loword(group+$0002),x' in body(assembly, 'gather')

   assert 'wrap_bytes+$0028),x' not in body(assembly, 'wrapped_index')

   for fn in ('strided_clear_loop', 'ptr_pair_clear'):
    text = body(assembly, fn)
    assert 'stz a:$0010,x' in text, fn + '\n' + text
    assert 'dey' in text, fn + '\n' + text
    assert 'adc #$0010' not in text, fn + '\n' + text

   mask_text = body(assembly, 'strided_mask_loop')
   assert 'and a:$0010,x' in mask_text, mask_text
   assert 'sta a:$0010,x' in mask_text, mask_text
   assert 'dey' in mask_text, mask_text
   assert 'adc #$0010' not in mask_text, mask_text

   assert 'stz a:$0010,x' not in body(assembly, 'volatile_pair_clear')

   dom_text = body(assembly, 'dom_switch_clear')
   assert 'stz a:$0006,x' in dom_text, dom_text
   assert 'stz a:$0016,x' in dom_text, dom_text
   assert 'adc #$0006' not in dom_text, dom_text
   assert 'adc #$0016' not in dom_text, dom_text

   assert 'stz a:$0010,x' not in body(assembly, 'sibling_branch_clear')
   assert 'stz a:$0010,x' not in body(assembly, 'volatile_dom_clear')

   for fn in ('unknown_origin', 'signed_back'):
    assert 'a:$0000,' in body(assembly, fn), fn

  if os.environ.get('ZICC_IR') != '1':
   assembly=rom.with_suffix('.s').read_text()
   if name=='selected':
    for fn in ('read_word','read_byte','arithmetic','bitops','compare','scaled','member','compound','snapshot','once','nested','boundary'):
     assert '; direct indexed operand' in body(assembly,fn),fn
    for fn in ('volatile_fallback','wide_fallback','local_fallback','pointer_fallback','fixed_fallback'):
     assert '; direct indexed operand' not in body(assembly,fn),fn
    assert re.search(r'\b(?:adc|sbc) a:\.loword\(words\+\$0000\),x',assembly)
    assert 'adc a:.loword(words+$0000),x' in body(assembly,'indexed_sum')
    assert 'adc a:.loword(dst+$0000),x' in body(assembly,'casted')
    assert 'lda a:.loword(src+$0002),x' in body(assembly,'parallel')
   if name=='disabled':assert '; direct indexed operand' not in assembly
  rows.append(dict(mode=name,rom_bytes=rom.stat().st_size))
 (OUT/'indexed-operands.json').write_text(json.dumps(rows,indent=2)+'\n')
 print('PASS direct indexed loads/stores/ALU/comparisons; signed bytes, odd strides, aliasing/calls, bank end and fallbacks (three emission modes)')

if __name__=='__main__':main()
