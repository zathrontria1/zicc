struct Record { short quantity; unsigned long price; };
__noinline unsigned long reduce_far(const struct Record * __far p,int count);
struct Record ram_records[500];
unsigned scan_far(const char * __far p);
int equal_far(const char * __far a,const char * __far b);
int copy_far(char *d,const char * __far s);
unsigned bounded_copy(char * __far d, const char * __far s, unsigned n);
unsigned long stream_counters(const char * __far p, unsigned up, unsigned down);
void store_far_offset(volatile unsigned char * __far p, unsigned offset, unsigned char value);
unsigned last_stream_pair(const volatile unsigned char * __far left,
                          const volatile unsigned char * __far right, unsigned long count);
__noinline unsigned next_far_sum(const volatile unsigned char * __far p);
__noinline const volatile unsigned char * __far far_stream_end(const volatile unsigned char * __far p);
__noinline const volatile unsigned char * __far far_bounded_end(const volatile unsigned char * __far p, unsigned limit);
unsigned reverse_far(unsigned char * __far d, const unsigned char * __far s, unsigned n);
void seed_far_loop_data(void);
void loop_interrupt_enable(void);
void loop_interrupt_disable(void);
unsigned irq_status;
volatile unsigned nmis,irqs;
volatile unsigned long interrupt_mix;
char copied[12001];
__interrupt(nmi) void loop_nmi(void)
{
    ++nmis;
    interrupt_mix=(interrupt_mix<<(nmis&7))+0x10001UL;
}
__interrupt(irq) void loop_irq(void)
{
    unsigned before=nmis;
    irq_status=*(volatile unsigned char * __far)0x4211UL;
    ++irqs;
    interrupt_mix=(interrupt_mix<<(irqs&7))+0x10001UL;
    if(irqs==1)while(nmis==before){}
}
int main(void)
{
    unsigned i;
    const char * __far p=(const char * __far)0x7e8000UL;
    for(i=0;i<500;++i){ram_records[i].quantity=1;ram_records[i].price=2UL;}
    seed_far_loop_data();
    loop_interrupt_enable();
    if(reduce_far(rom_records,500)!=1000UL||reduce_far(ram_records,500)!=1000UL)return 8;
    if(copy_far(copied,(const char * __far)0x7fa000UL)!=12000)return 1;
    if(copied[0]!=3||copied[11999]!=3||copied[12000]!=0)return 2;
    /* 65793 bytes force both a physical bank crossing and a full Y wrap */
    if(scan_far(p)!=257u)return 3;
    if(!equal_far(p,p)||equal_far(p,p+1))return 4;
    if(reduce_far((const struct Record * __far)p,11000)!=EXPECTED_SUM)return 7;
    loop_interrupt_disable();
    if(!nmis||!irqs)return 5;

    if (stream_counters(p, 65534u, 3u) != 0x00FFFF02UL) {
        return 12;
    }

    {
        volatile unsigned char * __far left = (volatile unsigned char * __far)0x7e8000UL;
        volatile unsigned char * __far right = left + 2u;
        volatile unsigned char * __far next_bank = (volatile unsigned char * __far)0x7f8000UL;

        const volatile unsigned char * __far terminator = next_bank + 257u;

        if (far_stream_end(left) != terminator || far_stream_end(terminator) != terminator) {
            return 16;
        }

        if (far_bounded_end(left, 65535u) != next_bank - 1u ||
            far_bounded_end(terminator - 2u, 10) != terminator || far_bounded_end(left, 0) != left) {
            return 17;
        }

        left[0] = 3;
        left[1] = 7;
        next_bank[0] = 11;
        next_bank[1] = 13;

        // Include the byte after each cursor and the terminator across the Y wrap
        if (next_far_sum(left) != 29u) {
            return 15;
        }

        left[1] = 1;
        left[0] = 1;
        right[0] = 2;
        next_bank[0] = 3;
        next_bank[2] = 4;
        next_bank[1] = 5;
        next_bank[3] = 6;

        if (last_stream_pair(left, right, 1) != 0x0102) {
            return 9;
        }

        if (last_stream_pair(left, right, 65537UL) != 0x0304) {
            return 10;
        }

        if (last_stream_pair(left, right, 65538UL) != 0x0506) {
            return 11;
        }

        store_far_offset(left + 1u, 65535u, 0xA5);
        if (left[0] != 1 || next_bank[0] != 0xA5 || next_bank[1] != 5) {
            return 13;
        }

        if (bounded_copy((char * __far)(left + 1u), (const char * __far)left, 65535u) != 65535u ||
            left[1] != 1 || left[65535u] != 1 || next_bank[0] != 0xA5) {
            return 14;
        }

        left[-1] = 0x39;
        next_bank[-1] = 0xAB;

        if (reverse_far((unsigned char * __far)(next_bank - 2u), (const unsigned char * __far)(next_bank - 1u),
                        65535u) != 1u || left[-1] != 0x39 || left[0] != 0xAB ||
            next_bank[-2] != 0xAB || next_bank[-1] != 0xAB || next_bank[0] != 0xA5) {
            return 18;
        }
    }

    return 0;
}
