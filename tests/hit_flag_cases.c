#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdbool.h>
#include <stdint.h>

// A hit test that returns its flag after maybe using up a hit point, as Dragon's
// obj_hit_by_fireball() does: the flag only needs to outlive the test on the path that missed
typedef struct
{
    int16_t x;
    int16_t y;
    uint8_t kind;
    uint8_t hp;
} body_t;

typedef struct
{
    uint16_t x;
    uint16_t y;
} shot_t;

typedef struct
{
    uint16_t min_x;
    uint16_t min_y;
    uint16_t span_x;
    uint16_t span_y;
} range_t;

uint16_t shot_x;
uint16_t shot_y;
unsigned box_calls;
shot_t shots[24];
shot_t *shots_end;
range_t shot_range;
unsigned spent;
uint16_t spent_sum;
uint16_t sprite_words[66];
uint16_t animation_word;
const uint16_t direction_words[8] = {3, 29, 5, 31, 7, 37, 11, 41};

// Defined after their callers, so those compiles can't see inside, as with a call into another file
__noinline bool hit_box(uint16_t left, uint16_t top, uint16_t width, uint16_t height);
__noinline uint16_t mix(uint16_t a, uint16_t b, uint16_t c, uint16_t d);

// Called only for the shot that hits, so the walk keeps its cursor in X and saves it just here
__noinline void spend_shot(shot_t *s)
{
    spent++;
    spent_sum = (uint16_t)(spent_sum + s->x);
}

__noinline void remove_shot(shot_t *s)
{
    *s = *--shots_end;
}

__noinline bool any_shot_hits(uint16_t left, uint16_t top, uint16_t width, uint16_t height)
{
    shot_t *s = shots;

    while (s != shots_end)
    {
        if ((uint16_t)(s->x - left) < width && (uint16_t)(s->y - top) < height)
        {
            spend_shot(s);
            remove_shot(s);
            return true;
        }

        s++;
    }

    return false;
}

// The y side is only read once the x side passes, so a miss on x never builds it
__noinline bool in_shot_range(uint16_t left, uint16_t top, uint16_t width, uint16_t height)
{
    uint16_t last_x = width - 1;
    uint16_t last_y = height - 1;
    uint16_t span_x = shot_range.span_x;
    uint16_t span_y = shot_range.span_y;

    if (span_x <= (uint16_t)(0xffff - last_x) &&
        (uint16_t)(left + last_x - shot_range.min_x) > (uint16_t)(span_x + last_x))
    {
        return false;
    }

    if (span_y <= (uint16_t)(0xffff - last_y) &&
        (uint16_t)(top + last_y - shot_range.min_y) > (uint16_t)(span_y + last_y))
    {
        return false;
    }

    return true;
}

// The guarded call forwards both original stack words in the same order
__noinline bool bounded_shot_test(uint16_t left, uint16_t top, uint16_t width, uint16_t height)
{
    uint16_t last_x = width - 1;
    uint16_t last_y = height - 1;
    uint16_t span_x = shot_range.span_x;
    uint16_t span_y = shot_range.span_y;

    if (span_x <= (uint16_t)(0xffff - last_x) &&
        (uint16_t)(left + last_x - shot_range.min_x) > (uint16_t)(span_x + last_x)) {
        return false;
    }

    if (span_y <= (uint16_t)(0xffff - last_y) &&
        (uint16_t)(top + last_y - shot_range.min_y) > (uint16_t)(span_y + last_y)) {
        return false;
    }

    return any_shot_hits(left, top, width, height);
}

__noinline bool hit_by_shot(body_t *o, int16_t offset_x, int16_t offset_y, uint16_t width,
                            uint16_t height)
{
    uint16_t left = (uint16_t)o->x + offset_x;
    uint16_t top = (uint16_t)o->y + offset_y;
    bool hit = hit_box(left, top, width, height);

    if (hit && o->hp != 0)
    {
        o->hp--;
    }

    return hit;
}

// Stack arguments passed on in another order, with one sum computed before the pushes
__noinline uint16_t relay(uint16_t a, uint16_t b, uint16_t c, uint16_t d, uint16_t e)
{
    uint16_t sum = c + b;

    return mix(e, sum, d, a);
}

__noinline bool hit_box(uint16_t left, uint16_t top, uint16_t width, uint16_t height)
{
    box_calls++;
    return (uint16_t)(shot_x - left) < width && (uint16_t)(shot_y - top) < height;
}

__noinline uint16_t mix(uint16_t a, uint16_t b, uint16_t c, uint16_t d)
{
    return (uint16_t)(a * 3u + b * 5u + c * 7u + d * 11u);
}

__noinline void hide_sprite_positions(void)
{
    uint16_t *pos = sprite_words + 2;
    unsigned remaining = 32;

    do {
        *pos = 0xf000;
        pos += 2;
    } while (--remaining);
}

__noinline void advance_animation_word(void)
{
    animation_word ^= 0x4000;

    if ((animation_word & 0x4000) == 0) {
        animation_word += 2;

        if (animation_word == 0x29e8) {
            animation_word = 0x29e0;
        }
    }
}

__noinline uint16_t read_direction_pair(uint16_t direction)
{
    uint16_t index = (uint16_t)((direction & 3u) << 1u);

    return mix(5, direction, direction_words[index], direction_words[index + 1u]);
}

static bool check_sprite_and_direction_updates(void)
{
    static const uint16_t animation_inputs[] = {0, 0x4000, 0x29e6, 0x69e6, 0x69e4, 0xffff};

    for (unsigned i = 0; i < 66u; ++i) {
        sprite_words[i] = (uint16_t)(i ^ 0xa500u);
    }

    hide_sprite_positions();

    for (unsigned i = 0; i < 66u; ++i) {
        uint16_t expected = i >= 2u && !(i & 1u) ? 0xf000u : (uint16_t)(i ^ 0xa500u);

        if (sprite_words[i] != expected) {
            return false;
        }
    }

    for (unsigned i = 0; i < sizeof animation_inputs / sizeof animation_inputs[0]; ++i) {
        uint16_t expected = animation_inputs[i] ^ 0x4000;

        if (!(expected & 0x4000)) {
            expected += 2;

            if (expected == 0x29e8) {
                expected = 0x29e0;
            }
        }

        animation_word = animation_inputs[i];
        advance_animation_word();

        if (animation_word != expected) {
            return false;
        }
    }

    for (uint16_t direction = 0; direction < 16u; ++direction) {
        uint16_t index = (uint16_t)((direction & 3u) * 2u);
        uint16_t expected = (uint16_t)(15u + direction * 5u + direction_words[index] * 7u +
                                      direction_words[index + 1u] * 11u);

        if (read_direction_pair(direction) != expected) {
            return false;
        }
    }

    return true;
}

static bool check_grouped_scan(void)
{
    static const unsigned counts[] = {0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 23, 24};

    shot_range.min_x = 100;
    shot_range.min_y = 0;
    shot_range.span_x = 23;
    shot_range.span_y = 70;

    for (unsigned c = 0; c < sizeof counts / sizeof counts[0]; ++c) {
        unsigned count = counts[c];

        for (unsigned hit = 0; hit <= count; ++hit) {
            unsigned expected_remaining = count - (hit < count);

            for (unsigned i = 0; i < count; ++i) {
                shots[i].x = (uint16_t)(100u + i);
                shots[i].y = (uint16_t)(i >= hit ? 22u : (i & 1u ? 0u : 70u));
            }

            spent = 0;
            spent_sum = 0;
            shots_end = shots + count;

            if (bounded_shot_test(4000, 20, 24, 5) || spent || shots_end != shots + count) {
                return false;
            }

            if (bounded_shot_test(100, 20, 24, 5) != (hit < count) ||
                spent != (hit < count) || shots_end != shots + expected_remaining) {
                return false;
            }

            if (hit < count && (spent_sum != 100u + hit || shots[hit].x != 99u + count)) {
                return false;
            }
        }
    }

    return true;
}

int main(void)
{
    static const int16_t xs[] = {0, 100, 128, 143, 144, 160, 200, 300};
    static const int16_t ys[] = {0, 200, 255, 256, 400, 511, 512, 600};
    unsigned i;
    unsigned j;
    body_t o;

    for (i = 0; i < sizeof xs / sizeof xs[0]; ++i)
    {
        for (j = 0; j < sizeof ys / sizeof ys[0]; ++j)
        {
            for (unsigned hp = 0; hp < 3; ++hp)
            {
                uint16_t left = (uint16_t)(xs[i] - 144);
                uint16_t top = (uint16_t)(ys[j] - 512);
                bool want;
                bool got;

                shot_x = (uint16_t)(150 + i * 7u);
                shot_y = (uint16_t)(300 + j * 11u);
                want = (uint16_t)(shot_x - left) < 288u && (uint16_t)(shot_y - top) < 512u;
                o.x = xs[i];
                o.y = ys[j];
                o.kind = 9;
                o.hp = (uint8_t)hp;
                got = hit_by_shot(&o, -144, -512, 288, 512);

                if (got != want || o.kind != 9)
                {
                    return 1;
                }

                if (o.hp != (uint8_t)(want && hp != 0 ? hp - 1u : hp))
                {
                    return 2;
                }

                // The same test with its flag ignored still uses up the hit point
                o.hp = (uint8_t)hp;
                hit_by_shot(&o, -144, -512, 288, 512);

                if (o.hp != (uint8_t)(want && hp != 0 ? hp - 1u : hp))
                {
                    return 3;
                }
            }
        }
    }

    for (i = 0; i < 40; ++i)
    {
        uint16_t a = (uint16_t)(i * 977u);
        uint16_t b = (uint16_t)(i * 31u + 5u);
        uint16_t c = (uint16_t)(60000u - i * 1234u);
        uint16_t d = (uint16_t)(i ^ 0x5A5Au);
        uint16_t e = (uint16_t)(i * i);
        uint16_t want = (uint16_t)(e * 3u + (uint16_t)(c + b) * 5u + d * 7u + a * 11u);

        if (relay(a, b, c, d, e) != want)
        {
            return 4;
        }
    }

    if (box_calls != 2u * 8u * 8u * 3u)
    {
        return 5;
    }

    // Each hit spends and removes the first shot inside the box, a miss changes nothing
    for (i = 0; i < 6; ++i)
    {
        shots[i].x = (uint16_t)(40u * i + 10u);
        shots[i].y = (uint16_t)(1000u - 90u * i);
    }

    shots_end = shots + 6;

    if (any_shot_hits(500, 500, 20, 20) || spent != 0)
    {
        return 6;
    }

    if (!any_shot_hits(85, 700, 10, 200) || spent != 1 || spent_sum != 90u || shots_end != shots + 5 ||
        shots[2].x != 210u)
    {
        return 7;
    }

    if (!any_shot_hits(0, 0, 0xffffu, 0xffffu) || spent_sum != 100u || shots_end != shots + 4)
    {
        return 8;
    }

    // Range checks against a plain wide-arithmetic version, including boxes that wrap
    for (i = 0; i < 12; ++i)
    {
        for (j = 0; j < 12; ++j)
        {
            static const uint16_t edges[] = {0, 1, 100, 200, 300, 0x7fff, 0x8000, 0xfff0, 0xffff};
            uint16_t left = edges[i % 9u];
            uint16_t top = edges[j % 9u];
            uint16_t width = (uint16_t)(i < 9 ? 16u : 0x9000u);
            uint16_t height = (uint16_t)(j < 9 ? 32u : 0xf000u);
            uint32_t last_x = width - 1u;
            uint32_t last_y = height - 1u;
            bool want_x;
            bool want_y;

            shot_range.min_x = (uint16_t)(90u + i * 13u);
            shot_range.min_y = (uint16_t)(180u + j * 7u);
            shot_range.span_x = (uint16_t)(i * 40u);
            shot_range.span_y = (uint16_t)(j < 6 ? j * 30u : 0xff00u);
            want_x = shot_range.span_x + last_x > 0xffffu ||
                     (uint16_t)(left + last_x - shot_range.min_x) <= (uint16_t)(shot_range.span_x + last_x);
            want_y = shot_range.span_y + last_y > 0xffffu ||
                     (uint16_t)(top + last_y - shot_range.min_y) <= (uint16_t)(shot_range.span_y + last_y);

            if (in_shot_range(left, top, width, height) != (want_x && want_y))
            {
                return 9;
            }
        }
    }

    if (!check_grouped_scan()) {
        return 10;
    }

    if (!check_sprite_and_direction_updates()) {
        return 11;
    }

    return 0;
}
