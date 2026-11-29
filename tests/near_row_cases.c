volatile unsigned saved_addresses[4];
unsigned glyphs[24];
const unsigned font[8] = {
    0x23a7, 0xf1e5, 0x5090, 0x8151, 0x1719, 0xfe0f, 0xc39a, 0x1234
};

__noinline void record_addresses(unsigned char *base)
{
    saved_addresses[0] = (unsigned)(base + 6);
    saved_addresses[1] = (unsigned)(base + 7);
    saved_addresses[2] = (unsigned)(base + 8);
    saved_addresses[3] = (unsigned)(base + 10);
}

__noinline void draw_rows(unsigned *dest, unsigned start)
{
    const unsigned * __far src = &font[start];

    dest[0] |= src[0] >> 3;
    dest[1] |= src[1] >> 3;
    dest[2] |= src[2] >> 3;
    dest[3] |= src[3] >> 3;
    dest[4] |= src[4] >> 3;
    dest[5] |= src[5] >> 3;
    dest[6] |= src[6] >> 3;
    dest[7] |= src[7] >> 3;
}

__noinline void record_words(volatile unsigned *base, unsigned value)
{
    base[0] |= value;
    base[129] |= value + 1;
    base[130] |= value + 2;
    base[131] |= value + 3;
}

int main(void)
{
    volatile unsigned *low = (volatile unsigned *)0x80;
    volatile unsigned *high = (volatile unsigned *)0xff7e;
    unsigned i;
    unsigned run;

    record_addresses((unsigned char *)0xfff8);

    if (saved_addresses[0] != 0xfffe || saved_addresses[1] != 0xffff ||
        saved_addresses[2] != 0 || saved_addresses[3] != 2) {
        return 1;
    }

    *high = 1;

    for (i = 0; i < 3; ++i) {
        low[i] = 0x3000;
    }

    record_words(high, 0x4060);

    if (*high != 0x4061 || low[0] != 0x7061 || low[1] != 0x7062 || low[2] != 0x7063) {
        return 2;
    }

    for (run = 0; run < 16; ++run) {
        for (i = 0; i < 8; ++i) {
            glyphs[run + i] = 257 * i + run;
        }

        draw_rows(&glyphs[run], 0);

        for (i = 0; i < 8; ++i) {
            if (glyphs[run + i] != ((257 * i + run) | (font[i] >> 3))) {
                return 3;
            }
        }
    }

    return 0;
}
