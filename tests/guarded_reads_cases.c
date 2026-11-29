#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdint.h>

typedef struct {
    uint16_t x;
    uint16_t y;
    uint8_t ticks;
} Point;

static uint16_t origin_x, origin_y;
static uint16_t mix_state;
static Point point;
static volatile uint16_t observed;

static const uint16_t table_x[8] = {1, 23, 35, 471, 583, 607, 709, 813};
static const uint16_t table_y[8] = {91, 8, 67, 543, 21, 568, 34, 789};
static const uint32_t table_wide[8] = {
    0x01020304UL, 0x11050709UL, 0x14060908UL, 0x2008090AUL,
    0x22345678UL, 0x12344491UL, 0x8000DBFEUL, 0x4000FE55UL
};

__noinline uint16_t guarded_difference(const Point *actor, uint16_t enable)
{
    uint16_t dx = origin_x - actor->x;
    uint16_t dy = origin_y - actor->y;

    if (enable && (uint16_t)(dx + 32u) <= 64u && (uint16_t)(dy + 12u) <= 24u) {
        return (uint16_t)(dx ^ dy);
    }

    return 0xdead;
}

__noinline uint16_t difference_before_write(const Point *actor, uint16_t update, uint16_t enable)
{
    uint16_t dx = origin_x - actor->x;

    if (update) {
        origin_x = 0x4567u;
    }

    if (enable && (uint16_t)(dx + 32u) <= 64u) {
        return dx;
    }

    return 0xdead;
}

__noinline uint16_t shared_word_index(uint8_t index)
{
    uint16_t x = table_x[index];
    uint16_t y = table_y[index];

    return (uint16_t)(x + y);
}

__noinline uint16_t mixed_index_scales(uint8_t index)
{
    uint16_t x = table_x[index];
    uint32_t y = table_wide[index];
    uint16_t z = table_y[index];

    return (uint16_t)(x + (uint16_t)(y >> 16) + z);
}

__noinline uint16_t mix_word(void)
{
    mix_state ^= mix_state << 7;
    mix_state ^= mix_state >> 9;
    mix_state ^= mix_state << 8;
    return mix_state;
}

__noinline void watch_point(const Point *p);

__noinline uint8_t step_ticks(Point *p, uint16_t touch)
{
    if (p->x == 0u) {
        return 7;
    }

    if (p->ticks == 0u && touch != 0u) {
        watch_point(p);
        p->ticks = (uint8_t)touch;
    }

    if (--p->ticks == 0u) {
        return 5;
    }

    return 1;
}

__noinline void watch_point(const Point *p)
{
    observed ^= p->y;
}

int main(void)
{
    origin_x = 0x1000u;
    origin_y = 0x2000u;
    point.x = 0x0ff2u;
    point.y = 0x2002u;

    if (guarded_difference(&point, 0) != 0xdeadu ||
        guarded_difference(&point, 1) != 0xfff0u ||
        difference_before_write(&point, 1, 1) != 14u || origin_x != 0x4567u) {
        return 1;
    }

    if (guarded_difference(&point, 1) != 0xdeadu) {
        return 2;
    }

    origin_x = 0x1000u;
    point.y = 0x2200u;

    if (guarded_difference(&point, 1) != 0xdeadu) {
        return 3;
    }

    for (uint8_t i = 0; i < 8; ++i) {
        if (shared_word_index(i) != (uint16_t)(table_x[i] + table_y[i]) ||
            mixed_index_scales(i) != (uint16_t)(table_x[i] + (uint16_t)(table_wide[i] >> 16) + table_y[i])) {
            return 4;
        }
    }

    for (uint16_t i = 0; i < 512; ++i) {
        volatile uint16_t expected = (uint16_t)(i * 491u);

        mix_state = expected;
        expected ^= expected << 7;
        expected ^= expected >> 9;
        expected ^= expected << 8;

        if (mix_word() != expected || mix_state != expected) {
            return 5;
        }
    }

    point.x = 1;
    point.ticks = 0;

    if (step_ticks(&point, 1) != 5u || point.ticks != 0u ||
        step_ticks(&point, 0) != 1u || point.ticks != UINT8_MAX) {
        return 6;
    }

    point.x = 0;

    if (step_ticks(&point, 0) != 7u || point.ticks != UINT8_MAX) {
        return 7;
    }

    return 0;
}
