typedef unsigned char byte;

byte group[256];
byte shadow[1100];
volatile byte expected[1100];
volatile byte phase_input;
unsigned limits[] = { 0, 63, 64, 65, 126, 127, 128, 129, 130, 131, 132, 133, 140, 201, 255 };

__noinline void update(unsigned limit, byte phase)
{
    unsigned i;

    for (i = 64; i < limit; ++i) {
        if (group[i] == phase) {
            shadow[4 * i + 1] = 240;
        }
    }

    for (i = 64; i < limit; ++i) {
        if (group[i] == phase) {
            shadow[512 + i / 4] &= ~(2u << (2u * (i & 3)));
        }
    }
}

__noinline void reference(unsigned limit, byte phase)
{
    unsigned i;

    for (i = 64; i < limit; ++i) {
        if (group[i] == phase) {
            expected[4 * i + 1] = 240;
        }
    }

    for (i = 64; i < limit; ++i) {
        if (group[i] == phase) {
            expected[512 + i / 4] &= ~(2u << (2u * (i & 3)));
        }
    }
}

__noinline void changes_predicate(unsigned limit)
{
    unsigned i;

    for (i = 64; i < limit; ++i) {
        if (group[i] == 0) {
            group[i] = 3;
            shadow[4 * i + 1] = 240;
        }
    }

    for (i = 64; i < limit; ++i) {
        if (group[i] == 0) {
            shadow[512 + i / 4] = 42;
        }
    }
}

// Saved bytes, then the scan's group bytes, then its phase, all in one object so a saved
// index can legally reach the next scan's predicate
byte raw_bytes[128 + 256 + 1];
unsigned raw_count;

#define raw_saved raw_bytes
#define raw_group (raw_bytes + 128)
#define raw_phase raw_bytes[384]

__noinline void raw_update(unsigned limit)
{
    unsigned i;

    for (i = 64; i < limit; ++i) {
        if (raw_group[i] == raw_phase) {
            raw_saved[raw_count++] = 0;
            shadow[4u * i + 1u] = 240;
        }
    }

    for (i = 64; i < limit; ++i) {
        if (raw_group[i] == raw_phase) {
            shadow[512u + i / 4u] = 42;
        }
    }
}

int main(void)
{
    unsigned i, test, phase;

    for (i = 0; i < 256; ++i) {
        group[i] = i & 1;
    }

    for (phase = 0; phase < 2; ++phase) {
        phase_input = phase;

        for (test = 0; test < sizeof(limits) / sizeof(limits[0]); ++test) {
            for (i = 0; i < 1100; ++i) {
                expected[i] = shadow[i] = 255;
            }

            update(limits[test], phase_input);
            reference(limits[test], phase_input);

            for (i = 0; i < 1100; ++i) {
                if (shadow[i] != expected[i]) {
                    return 1;
                }
            }
        }
    }

    for (i = 0; i < 1100; ++i) {
        shadow[i] = 255;
    }

    changes_predicate(190);

    for (i = 512; i < 560; ++i) {
        if (shadow[i] == 42) {
            return 2;
        }
    }

    for (i = 0; i < 256; ++i) {
        raw_group[i] = 1;
    }

    for (i = 0; i < 1100; ++i) {
        shadow[i] = 0;
    }

    raw_phase = 1;
    // Point a saved index forward into the next scan's predicate
    raw_count = (unsigned)(raw_group + 64) - (unsigned)raw_saved;
    raw_update(96);

    for (i = 64; i < 96; ++i) {
        if (raw_group[i] || shadow[512u + i / 4u] == 42u) {
            return 3;
        }
    }

    for (i = 0; i < 256; ++i) {
        raw_group[i] = 1;
    }

    for (i = 0; i < 1100; ++i) {
        shadow[i] = 0;
    }

    raw_phase = 1;
    raw_count = (unsigned)&raw_phase - (unsigned)raw_saved;
    raw_update(65);

    if (raw_phase != 0 || shadow[528] == 42u) {
        return 4;
    }
    return 0;
}
