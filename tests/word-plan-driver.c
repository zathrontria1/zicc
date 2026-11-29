// Check the multiplier recipes used by MIR modulo 2^16
#include <stdio.h>
#include "../src/headers/word_scale.h"

typedef struct {
    unsigned base, value;
    int reads_base;
} ScaleCheck;

static void check_scale_step(void *context, int step)
{
    ScaleCheck *s = context;

    switch (step) {
    case SCALE_SHIFT:
        s->value *= 2;
        break;
    case SCALE_BYTE_SHIFT:
        s->value <<= 8;
        break;
    case SCALE_ADD:
        s->value += s->base;
        s->reads_base = 1;
        break;
    case SCALE_SUBTRACT:
        s->value -= s->base;
        s->reads_base = 1;
        break;
    case SCALE_NEGATE:
        s->value = 0u - s->value;
        break;
    default:
        s->value = 0;
        break;
    }

    s->value &= 65535u;
}

int main(void)
{
    static const unsigned inputs[] = {0, 1, 2, 127, 128, 255, 32767, 32768, 65534, 65535};
    unsigned plans = 0;
    unsigned checks = 0;
    WordScale plan;

    for (int shuffle = 0; shuffle < 2; ++shuffle) {
        for (unsigned factor = 0; factor < 65536u; ++factor) {
            for (int save = 0; save < 2; ++save) {
                if (!choose_word_scale(factor, save, shuffle, &plan)) {
                    continue;
                }

                ++plans;

                for (size_t i = 0; i < sizeof inputs / sizeof inputs[0]; ++i) {
                    ScaleCheck check = {inputs[i], inputs[i], 0};

                    walk_word_scale(&plan, shuffle, check_scale_step, &check);

                    if (check.value != ((inputs[i] * factor) & 65535u) ||
                        check.reads_base != word_scale_needs_base(&plan)) {
                        return 1;
                    }

                    ++checks;
                }
            }
        }
    }

    if (!choose_word_scale(3, 1, 1, &plan) || !choose_word_scale(7, 1, 1, &plan) ||
        !choose_word_scale(255, 1, 1, &plan) || choose_word_scale(12345, 1, 1, &plan)) {
        return 2;
    }

    printf("PASS %u selected plans and %u input checks across 262144 candidates\n", plans, checks);
    return 0;
}
