struct Payload {
    unsigned char bytes[128];
};

struct Payload packet;

__noinline unsigned inspect(struct Payload value, unsigned i)
{
    return value.bytes[i & 127u] + value.bytes[127] + value.bytes[0];
}

int main(void)
{
    unsigned i;
    unsigned errors = 0;

    for (i = 0; i < 128; ++i) {
        packet.bytes[i] = (unsigned char)(i + 1);
    }

    *(volatile unsigned char * __far)0x4210UL;
    *(volatile unsigned char * __far)0x4200UL = 0x80;

    for (i = 0; i < 600; ++i) {
        if (inspect(packet, i) != (i & 127u) + 130u) {
            ++errors;
        }
    }

    *(volatile unsigned char * __far)0x4200UL = 0;
    return errors || !counts[0];
}
