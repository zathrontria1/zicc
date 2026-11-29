unsigned values[12];
unsigned weights[12];
unsigned outputs[12];
unsigned *replacement;

static inline unsigned mix(unsigned left, unsigned right)
{
    return left + right;
}

__noinline void scan_changing(unsigned *end)
{
    unsigned *p = values;
    unsigned *q = weights;
    unsigned *r = outputs;

    while (p != end) {
        if (*q == 3) {
            end = replacement;
        }

        *r = mix(*p, *q);
        ++p;
        ++q;
        ++r;
    }
}

__noinline void scan_fixed(unsigned *end)
{
    unsigned *p = values;
    unsigned *q = weights;
    unsigned *r = outputs;

    while (p != end) {
        if (*q == 3) {
            end = values + 7;
        }

        *r = mix(*p, *q);
        ++p;
        ++q;
        ++r;
    }
}

__noinline void scan_stable(unsigned *end)
{
    unsigned *p = values;
    unsigned *q = weights;
    unsigned *r = outputs;

    while (p != end) {
        *r = mix(*p, *q);
        ++p;
        ++q;
        ++r;
    }
}

int main(void)
{
    unsigned i;

    for (i = 0; i < 12; ++i) {
        values[i] = 0x1210 + i;
        weights[i] = 3 * i;
        outputs[i] = 0xff;
    }

    replacement = values + 5;
    scan_changing(values + 9);

    for (i = 0; i < 12; ++i) {
        unsigned expected = i < 5 ? 0x1210 + 4 * i : 0xff;

        if (outputs[i] != expected) {
            return 1;
        }
    }

    replacement = values + 10;
    scan_changing(values + 2);
    if (outputs[9] != 0x1234 || outputs[10] != 0xff) {
        return 2;
    }

    for (i = 0; i < 12; ++i) {
        outputs[i] = 0xff;
    }

    scan_fixed(values + 9);

    if (outputs[6] != 0x1228 || outputs[7] != 0xff) {
        return 3;
    }

    scan_stable(values + 12);

    for (i = 0; i < 12; ++i) {
        if (outputs[i] != 0x1210 + 4 * i) {
            return 2;
        }
    }

    return 0;
}
