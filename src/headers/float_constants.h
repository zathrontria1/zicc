#ifndef ZICC_FLOAT_CONSTANTS_H
#define ZICC_FLOAT_CONSTANTS_H

#include "ast.h"
#include <string.h>

typedef struct {
    uint32_t toward_zero;
    uint32_t away_from_zero;
    int nearest_is_away;
    int negative;
} Binary32Endpoints;

static inline float binary32_from_bits(uint32_t bits)
{
    float value;

    memcpy(&value, &bits, sizeof value);
    return value;
}

static inline Binary32Endpoints binary32_integer_endpoints(uint64_t raw, int is_unsigned)
{
    Binary32Endpoints ends = {0};
    uint64_t magnitude;
    uint64_t significant;
    uint64_t discarded;
    unsigned shift = 0;
    float exact;

    ends.negative = !is_unsigned && (raw >> 63);
    magnitude = ends.negative ? 0 - raw : raw;
    significant = magnitude;

    // Keep the top 24 bits so the host conversion is exact under every rounding mode
    while (significant > UINT64_C(0xffffff)) {
        significant >>= 1;
        ++shift;
    }

    exact = (float)(significant << shift);
    memcpy(&ends.toward_zero, &exact, sizeof exact);

    if (ends.negative) {
        ends.toward_zero |= UINT32_C(0x80000000);
    }

    discarded = magnitude - (significant << shift);
    ends.away_from_zero = ends.toward_zero;

    if (discarded) {
        uint64_t half = UINT64_C(1) << (shift - 1u);

        ++ends.away_from_zero;
        ends.nearest_is_away = discarded > half || (discarded == half && (significant & 1u));
    }

    return ends;
}

// The binary32 to word and long helpers truncate and leave floating-point flags unchanged
static inline int binary32_truncate_integer(uint32_t bits, unsigned width, int is_unsigned,
                                            uint32_t *result)
{
    double value = binary32_from_bits(bits);
    double limit = (double)(UINT64_C(1) << (width - !is_unsigned));
    double lower = is_unsigned ? -1.0 : -limit - 1.0;

    if (!(value > lower && value < limit)) {
        return 0;
    }

    *result = (uint32_t)(int64_t)value;
    return 1;
}

static inline int exact_binary32_wide_integer(uint32_t bits, int is_unsigned, uint64_t *result)
{
    int negative = (bits >> 31) != 0;
    uint32_t absolute = bits & UINT32_C(0x7fffffff);
    int exponent = (int)(absolute >> 23) - 127;
    uint64_t magnitude = (absolute & UINT32_C(0x7fffff)) | UINT32_C(0x800000);

    if (!absolute) {
        *result = 0;
        return 1;
    }
    if (exponent < 0 || exponent > 63 || (negative && is_unsigned))
        return 0;

    if (exponent < 23) {
        unsigned shift = (unsigned)(23 - exponent);

        if (magnitude & ((UINT64_C(1) << shift) - 1))
            return 0;

        magnitude >>= shift;
    } else
        magnitude <<= (unsigned)(exponent - 23);

    if (!is_unsigned && magnitude > (uint64_t)INT64_MAX + (unsigned)negative)
        return 0;

    *result = negative ? 0 - magnitude : magnitude;
    return 1;
}

static inline int binary32_compare(int op, float x, float y, uint32_t *result)
{
    switch (op) {
    case TOK_EQ:
        *result = x == y;
        return 1;
    case TOK_NE:
        *result = x != y;
        return 1;
    case '<':
        *result = x < y;
        return 1;
    case '>':
        *result = x > y;
        return 1;
    case TOK_LE:
        *result = x <= y;
        return 1;
    case TOK_GE:
        *result = x >= y;
        return 1;
    default:
        return 0;
    }
}

#endif
