// A row builder that indexes a table by a computed entry: the entry is stored to a scratch slot and copied into X,
// and later reads of the slot must come from X. A second builder steps the entry between reads, so X stops matching
// the slot and must be reloaded.

static unsigned char grid[64];
// In ROM, so it is read with long addressing like a far data table
static const unsigned short table[128] = {
    0x1003, 0xae3a, 0x4c71, 0xeaa8, 0x88df, 0x2716, 0xc54d, 0x6384,
    0x01bb, 0x9ff2, 0x3e29, 0xdc60, 0x7a97, 0x18ce, 0xb705, 0x553c,
    0xf373, 0x91aa, 0x2fe1, 0xce18, 0x6c4f, 0x0a86, 0xa8bd, 0x46f4,
    0xe52b, 0x8362, 0x2199, 0xbfd0, 0x5e07, 0xfc3e, 0x9a75, 0x38ac,
    0xd6e3, 0x751a, 0x1351, 0xb188, 0x4fbf, 0xedf6, 0x8c2d, 0x2a64,
    0xc89b, 0x66d2, 0x0509, 0xa340, 0x4177, 0xdfae, 0x7de5, 0x1c1c,
    0xba53, 0x588a, 0xf6c1, 0x94f8, 0x332f, 0xd166, 0x6f9d, 0x0dd4,
    0xac0b, 0x4a42, 0xe879, 0x86b0, 0x24e7, 0xc31e, 0x6155, 0xff8c,
    0x9dc3, 0x3bfa, 0xda31, 0x7868, 0x169f, 0xb4d6, 0x530d, 0xf144,
    0x8f7b, 0x2db2, 0xcbe9, 0x6a20, 0x0857, 0xa68e, 0x44c5, 0xe2fc,
    0x8133, 0x1f6a, 0xbda1, 0x5bd8, 0xfa0f, 0x9846, 0x367d, 0xd4b4,
    0x72eb, 0x1122, 0xaf59, 0x4d90, 0xebc7, 0x89fe, 0x2835, 0xc66c,
    0x64a3, 0x02da, 0xa111, 0x3f48, 0xdd7f, 0x7bb6, 0x19ed, 0xb824,
    0x565b, 0xf492, 0x92c9, 0x3100, 0xcf37, 0x6d6e, 0x0ba5, 0xa9dc,
    0x4813, 0xe64a, 0x8481, 0x22b8, 0xc0ef, 0x5f26, 0xfd5d, 0x9b94,
    0x39cb, 0xd802, 0x7639, 0x1470, 0xb2a7, 0x50de, 0xef15, 0x8d4c,
};
static unsigned short rows[128];
static unsigned short expected[128];
static unsigned seed;

static unsigned next_random(void)
{
    seed = seed * 25173u + 13849u;

    return seed >> 8;
}

#define ROW_CELL(k) \
    entry = ((unsigned)grid[cell + (k)] << 3) | half; \
    rows[n + (k) * 2] = *(const unsigned short * __far)((const unsigned char * __far)table + 4 + entry); \
    rows[n + (k) * 2 + 1] = *(const unsigned short * __far)((const unsigned char * __far)table + 6 + entry); \
    rows[n + (k) * 2 + 64] = *(const unsigned short * __far)((const unsigned char * __far)table + entry); \
    rows[n + (k) * 2 + 65] = *(const unsigned short * __far)((const unsigned char * __far)table + 2 + entry)

__noinline void build_row(unsigned row)
{
    unsigned cell = (row >> 1) << 5;
    unsigned half = (row & 1) << 1;
    unsigned entry;

    for (unsigned n = 0; n < 64; n += 4)
    {
        ROW_CELL(0);
        ROW_CELL(1);
        cell += 2;
    }

    return;
}

// The entry moves on between reads, so each read needs the new value
__noinline void build_stepped(unsigned row)
{
    unsigned cell = (row >> 1) << 5;

    for (unsigned n = 0; n < 32; n++)
    {
        unsigned entry = (unsigned)grid[cell + n] << 3;
        rows[n * 2] = *(const unsigned short * __far)((const unsigned char * __far)table + entry);
        entry += 2;
        rows[n * 2 + 1] = *(const unsigned short * __far)((const unsigned char * __far)table + entry);
    }

    return;
}

static void reference_row(unsigned row)
{
    unsigned base = (row >> 1) * 32;
    unsigned half = (row & 1) * 2;

    for (unsigned i = 0; i < 32; i++)
    {
        unsigned word = grid[base + i] * 4 + half / 2;

        expected[i * 2] = table[word + 2];
        expected[i * 2 + 1] = table[word + 3];
        expected[i * 2 + 64] = table[word];
        expected[i * 2 + 65] = table[word + 1];
    }

    return;
}

int main(void)
{
    seed = 57;

    for (unsigned k = 0; k < 64; k++)
    {
        grid[k] = (unsigned char)(next_random() & 15);
    }

    for (unsigned row = 0; row < 4; row++)
    {
        for (unsigned k = 0; k < 128; k++)
        {
            rows[k] = 0xa5a5;
            expected[k] = 0x5a5a;
        }

        build_row(row);
        reference_row(row);

        for (unsigned k = 0; k < 128; k++)
        {
            if (rows[k] != expected[k])
            {
                return 1 + row;
            }
        }

        build_stepped(row);

        for (unsigned n = 0; n < 32; n++)
        {
            unsigned word = grid[(row >> 1) * 32 + n] * 4;

            if (rows[n * 2] != table[word] || rows[n * 2 + 1] != table[word + 1])
            {
                return 10 + row;
            }
        }
    }

    return 0;
}
