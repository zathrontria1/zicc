#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdint.h>

// A global compared in one block and used again in a later one, as a camera clamp does: the
// compare takes the global from memory and the later block reads it again
typedef struct
{
    int16_t x;
    int16_t y;
} point_t;

point_t points[4];
uint16_t cam_max_x;
uint16_t cam_max_y;
int16_t cam_x;
int16_t cam_y;
uint16_t *walk_end;
uint16_t walk_out;
uint16_t guard_limit;
uint16_t call_limit;
unsigned bumps;
uint16_t words[16];

__noinline void bump(void)
{
    bumps++;
}

__noinline void clamp_camera(void)
{
    int16_t x = (int16_t)((points[0].x >> 4) - 128);
    int16_t y = (int16_t)((points[0].y >> 4) - 112);

    if (x < 0)
    {
        x = 0;
    }
    else if ((uint16_t)x > cam_max_x)
    {
        x = (int16_t)cam_max_x;
    }

    if (y < 0)
    {
        y = 0;
    }
    else if ((uint16_t)y > cam_max_y)
    {
        y = (int16_t)cam_max_y;
    }

    cam_x = x;
    cam_y = y;
}

// The loop head compares against the global, and the exit uses it again
__noinline void fill_words(uint16_t *entry)
{
    while (entry < walk_end)
    {
        *entry = 0xF000u;
        entry += 2;
    }

    walk_out = (uint16_t)((uintptr_t)walk_end + 15u);
}

// A store between the compare and the later use means that use must keep the old value
__noinline uint16_t store_between(uint16_t v)
{
    uint16_t limit = guard_limit;

    if (v > limit)
    {
        guard_limit = 5u;

        return (uint16_t)(limit + 1u);
    }

    return v;
}

// A call between them may change the global just the same
__noinline uint16_t call_between(uint16_t v)
{
    uint16_t limit = call_limit;

    if (v > limit)
    {
        bump();

        return (uint16_t)(limit + 1u);
    }

    return v;
}

int main(void)
{
    static const int16_t raw[] = {0, 2047, 2048, 2049, 3000, 5000, 9000, 20000, -5, -3000};
    unsigned i;
    unsigned j;

    for (i = 0; i < 10; ++i)
    {
        for (j = 0; j < 10; ++j)
        {
            static const uint16_t limits[] = {0, 100, 900, 1200, 0x7fff, 0xffffu};
            int32_t want_x;
            int32_t want_y;
            uint16_t lim_x = limits[i % 6u];
            uint16_t lim_y = limits[(j + 1u) % 6u];

            points[0].x = raw[i];
            points[0].y = raw[j];
            cam_max_x = lim_x;
            cam_max_y = lim_y;
            want_x = (int16_t)((raw[i] >> 4) - 128);
            want_y = (int16_t)((raw[j] >> 4) - 112);

            if (want_x < 0)
            {
                want_x = 0;
            }
            else if ((uint16_t)want_x > lim_x)
            {
                want_x = (int16_t)lim_x;
            }

            if (want_y < 0)
            {
                want_y = 0;
            }
            else if ((uint16_t)want_y > lim_y)
            {
                want_y = (int16_t)lim_y;
            }

            clamp_camera();

            if (cam_x != (int16_t)want_x || cam_y != (int16_t)want_y)
            {
                return 1;
            }
        }
    }

    for (i = 0; i < 16; ++i)
    {
        words[i] = (uint16_t)i;
    }

    walk_end = words + 9;
    fill_words(words);

    if (walk_out != (uint16_t)((uintptr_t)walk_end + 15u) || words[0] != 0xF000u ||
        words[2] != 0xF000u || words[8] != 0xF000u || words[1] != 1u || words[9] != 9u)
    {
        return 2;
    }

    walk_end = words;
    fill_words(words);

    if (walk_out != (uint16_t)((uintptr_t)words + 15u) || words[1] != 1u)
    {
        return 3;
    }

    guard_limit = 10u;

    if (store_between(20u) != 11u || guard_limit != 5u || store_between(3u) != 3u ||
        store_between(5u) != 5u || store_between(6u) != 6u)
    {
        return 4;
    }

    call_limit = 10u;

    if (call_between(20u) != 11u || bumps != 1u || call_between(10u) != 10u || bumps != 1u)
    {
        return 5;
    }

    return 0;
}
