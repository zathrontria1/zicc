#ifndef ZICC_WORD_SHIFT_H
#define ZICC_WORD_SHIFT_H

typedef struct {
    unsigned mask, steps;
    int left;
} WordShift;

// XBA moves eight places at once. Known zero bits can save the cleanup mask
static inline int plan_word_shift(int left, unsigned count, unsigned zero, WordShift *plan)
{
    unsigned cost;

    if (!count || count >= 16) {
        return 0;
    }

    plan->mask = 0;

    if (count >= 8) {
        unsigned wrapped_bits = left ? 0xff00 : 0x00ff;

        plan->left = left;
        plan->steps = count - 8;

        // XBA sets byte flags, so keep the mask when no full-word shift follows
        if (count == 8 || (zero & wrapped_bits) != wrapped_bits) {
            plan->mask = wrapped_bits;
        }
    } else {
        unsigned need = ((1u << (8 - count)) - 1u) << 8;

        plan->left = !left;
        plan->steps = 8 - count;

        if (left && (zero & 0xff00) != 0xff00) {
            if (count < 6 || (zero & need) != need) {
                return 0;
            }

            plan->mask = 0xff00;
        } else if (!left && (zero & 0xff) != 0xff) {
            return 0;
        }
    }

    cost = 3 + (plan->mask ? 3 : 0) + 2 * plan->steps;
    return cost < 2 * count;
}

#endif
