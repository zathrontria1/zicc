#ifndef ZICC_WORD_SCALE_H
#define ZICC_WORD_SCALE_H

typedef struct {
    unsigned factor, shifts, cost;
    int subtract, negate;
} WordScale;

enum { SCALE_SHIFT, SCALE_BYTE_SHIFT, SCALE_ADD, SCALE_SUBTRACT, SCALE_NEGATE, SCALE_ZERO };

static WordScale word_scale_candidate(unsigned factor, int negate, int save, int shuffle)
{
    WordScale p = {0};

    unsigned n = factor, bits = 0, ones = 0;
    p.factor = factor;
    p.negate = negate;

    while (n) {
        ++bits;
        ones += n & 1;
        n >>= 1;
    }

    p.shifts = bits ? bits - 1 : 0;
    p.cost =
        factor ? p.shifts * 2 + (ones - 1) * 8 + (negate ? 4 : 0) + (ones > 1 && save ? 4 : 0) : 3;

    if (factor > 1 && !(factor & (factor + 1))) {
        unsigned cost = bits * 2 + 8 + (negate ? 4 : 0) + (save ? 4 : 0);

        if (cost < p.cost) {
            p.subtract = 1;
            p.shifts = bits;
            p.cost = cost;
        }
    }

    if (p.shifts >= 8 && shuffle &&
        (p.subtract || !(factor & 0xFEu))) {
        p.cost = p.cost >= 11 ? p.cost - 11 : 1;
    }

    return p;
}

static int choose_word_scale(unsigned factor, int save, int shuffle, WordScale *out)
{
    WordScale p = word_scale_candidate(factor & 65535, 0, save, shuffle), negative;

    if (factor & 65535) {
        negative = word_scale_candidate((0u - factor) & 65535, 1, save, shuffle);

        if (negative.cost < p.cost)
            p = negative;
    }

    /* A bounded inline chain beats even the byte helper plus call/setup.
     * Eight cycles per add/sub conservatively includes its word operand. */
    *out = p;
    return p.cost <= 40;
}

static int word_scale_needs_base(WordScale *p)
{
    return p->subtract || (p->factor && (p->factor & (p->factor - 1)));
}

static void word_scale_emit_shifts(unsigned count, int shuffle, void (*step)(void *, int), void *context)
{
    if (count >= 8 && shuffle) {
        step(context, SCALE_BYTE_SHIFT);
        count -= 8;
    }

    while (count--) {
        step(context, SCALE_SHIFT);
    }
}

static void walk_word_scale(WordScale *p, int shuffle, void (*step)(void *, int), void *context)
{
    unsigned bit, pending = 0;

    if (!p->factor) {
        step(context, SCALE_ZERO);
        return;
    }

    if (p->subtract) {
        word_scale_emit_shifts(p->shifts, shuffle, step, context);
        step(context, SCALE_SUBTRACT);
    } else {
        for (bit = p->shifts; bit;) {
            --bit;
            ++pending;

            if (p->factor & (1u << bit)) {
                word_scale_emit_shifts(pending, shuffle, step, context);
                pending = 0;
                step(context, SCALE_ADD);
            }
        }

        if (pending)
            word_scale_emit_shifts(pending, shuffle, step, context);
    }

    if (p->negate)
        step(context, SCALE_NEGATE);
}

#endif
