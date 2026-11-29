#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

// Two named byte arrays walked by one counter up to a count held in memory, as Dragon's
// video_oam_flicker_restore() puts saved Y values back into the sprite table
unsigned char table[512];
unsigned char saved_slot[128];
unsigned char saved_y[128];
unsigned char copy_from[128];
unsigned char copy_to[128];
unsigned saved_count;
unsigned char expected[512];

__noinline void restore(void)
{
    for (unsigned i = 0; i < saved_count; i++)
    {
        table[saved_slot[i] * 4 + 1] = saved_y[i];
    }
}

__noinline void copy_bytes(unsigned count)
{
    for (unsigned i = 0; i < count; i++)
    {
        copy_to[i] = copy_from[i] + 3;
    }
}

static unsigned seed;

static unsigned next_random(void)
{
    seed = seed * 25173u + 13849u;
    return seed >> 8;
}

// Fill both tables, repeating some slots so a later entry must win
static void build(unsigned count)
{
    unsigned k;

    for (k = 0; k < 512; ++k)
    {
        table[k] = (unsigned char)k;
        expected[k] = (unsigned char)k;
    }

    for (k = 0; k < count; ++k)
    {
        unsigned char slot = (unsigned char)(next_random() & 127u);

        if (k > 2 && (k & 7u) == 0)
        {
            slot = saved_slot[k - 3];
        }

        saved_slot[k] = slot;
        saved_y[k] = (unsigned char)next_random();
        expected[slot * 4 + 1] = saved_y[k];
    }

    saved_count = count;
}

static const unsigned word_offsets[8] = {0, 1, 3, 4, 8, 9, 12, 15};
static const unsigned word_bits[16] = {
    0, 1, 2, 4, 8, 16, 32, 64, 0, 128, 256, 512, 1024, 2048, 4096, 8192
};
static unsigned char slot_codes[8];
static unsigned reserved_bits;

__noinline unsigned scan_words(const unsigned char *field, unsigned base)
{
    unsigned mask = 0;

    for (unsigned idx = 1; idx < 8; ++idx) {
        unsigned cell = base + word_offsets[idx];

        if (cell < 24) {
            if ((unsigned char)(field[cell] - 2) < 9) {
                mask |= word_bits[idx];
            }

            if ((unsigned char)(field[cell ^ 1u] - 2) < 9) {
                mask |= word_bits[idx | 8u];
            }
        }
    }

    return mask;
}

__noinline void clear_slot(unsigned index)
{
    unsigned code = slot_codes[index] & 15u;

    if (code & 7u) {
        reserved_bits &= ~word_bits[code];
    }

    slot_codes[index] = 0x20;
}

__noinline unsigned pick_available(unsigned allowed, unsigned taken, unsigned initial)
{
    unsigned free = allowed & ~taken;
    unsigned side = 0;
    unsigned result = 0;

    for (unsigned pass = 0; pass < 2 && result == 0; ++pass) {
        unsigned slot = initial;

        while (slot > 7) {
            slot -= 7;
        }

        for (unsigned count = 0; count < 7; ++count) {
            if (free & word_bits[slot | side]) {
                result = slot | side;
                break;
            }

            slot = slot == 7 ? 1 : slot + 1;
        }

        side ^= 8;
    }

    return result;
}

static unsigned char cells[24];

static int check_word_offsets(void)
{
    static const unsigned char probes[] = {0, 1, 2, 10, 11, 255};

    for (unsigned i = 0; i < sizeof cells; ++i) {
        cells[i] = probes[i % sizeof probes];
    }

    for (unsigned base = 0; base < 26; ++base) {
        unsigned expected_mask = 0;

        for (unsigned i = 1; i < 8; ++i) {
            unsigned cell = base + word_offsets[i];

            if (cell < 24 && cells[cell] >= 2 && cells[cell] <= 10) {
                expected_mask |= word_bits[i];
            }

            if (cell < 24 && cells[cell ^ 1u] >= 2 && cells[cell ^ 1u] <= 10) {
                expected_mask |= word_bits[i + 8u];
            }
        }

        if (scan_words(cells, base) != expected_mask) {
            return 1;
        }
    }

    reserved_bits = 0x7fff;
    slot_codes[4] = 0x88;
    slot_codes[5] = 0x85;
    clear_slot(4);

    if (reserved_bits != 0x7fff || slot_codes[4] != 0x20 || slot_codes[5] != 0x85) {
        return 2;
    }

    clear_slot(5);

    if (reserved_bits != (0x7fff & ~16u) || slot_codes[5] != 0x20) {
        return 3;
    }

    if (pick_available(0, 0, 9) != 0 ||
        pick_available(5, 1, 7) != 3 ||
        pick_available(260, 4, 9) != 10) {
        return 4;
    }

    return 0;
}

int main(void)
{
    static const unsigned counts[] = {0, 1, 2, 7, 64, 127, 128};
    unsigned round;
    unsigned k;

    seed = 91;

    for (round = 0; round < sizeof counts / sizeof counts[0]; ++round)
    {
        build(counts[round]);
        restore();

        for (k = 0; k < 512; ++k)
        {
            if (table[k] != expected[k])
            {
                return 1 + round;
            }
        }

        for (k = 0; k < 128; ++k)
        {
            copy_from[k] = (unsigned char)next_random();
            copy_to[k] = 0x5a;
        }

        copy_bytes(counts[round]);

        for (k = 0; k < 128; ++k)
        {
            unsigned char want = k < counts[round] ? (unsigned char)(copy_from[k] + 3) : 0x5a;

            if (copy_to[k] != want)
            {
                return 20 + round;
            }
        }
    }

    if (check_word_offsets()) {
        return 30;
    }

    return 0;
}
