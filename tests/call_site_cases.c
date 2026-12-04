#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __loram
#define __far
#endif

#include <stdbool.h>
#include <stdint.h>

// Shapes from Dragon's lizardman combat analysis: literal-argument hit tests, tiny wrappers in
// crowded callers, far parameters fed near objects, low-RAM word tables and flags tested later
typedef struct
{
    uint16_t x;
    uint16_t y;
    uint8_t kind;
    uint8_t hp;
} body_t;

body_t bodies[4];
uint16_t shot_x;
uint16_t shot_y;
volatile uint16_t sink;
uint16_t depth_rows[8];
__loram uint16_t low_words[32];
__loram uint8_t low_bytes[32];

// Never called, so no copy of it should be emitted
static __forceinline uint16_t unused_forced(uint16_t v)
{
    return (uint16_t)(v * 3u + 1u);
}

// Every argument but the object is a literal at its call sites
static bool hit_box(body_t * o, int16_t offset_x, int16_t offset_y, uint16_t width, uint16_t height)
{
    uint16_t left = (uint16_t)(o->x + offset_x);
    uint16_t top = (uint16_t)(o->y + offset_y);
    bool hit = (uint16_t)(shot_x - left) < width && (uint16_t)(shot_y - top) < height;

    if (hit)
    {
        o->hp--;
    }

    return hit;
}

__noinline unsigned hits_for(body_t * o)
{
    unsigned hits = 0;

    if (o->kind == 1)
    {
        hits += hit_box(o, -(8 << 4), -(16 << 4), 16 << 4, 16 << 4);
    }
    else
    {
        hits += hit_box(o, -(9 << 4), -(32 << 4), 18 << 4, 32 << 4);
    }

    return hits;
}

static __noinline unsigned depth_at(uint16_t x, uint16_t y)
{
    uint16_t depth = depth_rows[(y >> 8) & 7u] + (x >> 8);

    return y > (uint16_t)(depth << 4) ? 0x3000u : 0x2000u;
}

// A far parameter that the callers only ever give near objects
static unsigned depth_of(const body_t * __far o)
{
    return depth_at(o->x, o->y);
}

// No bigger than the call it replaces
static unsigned depth_first(void)
{
    return depth_at(bodies[0].x, bodies[0].y);
}

__noinline uint16_t crowded(body_t * o, uint16_t a, uint16_t b, uint16_t c, uint16_t d, uint16_t e)
{
    uint16_t t0 = (uint16_t)(a * 3u + b);
    uint16_t t1 = (uint16_t)(b * 5u + c);
    uint16_t t2 = (uint16_t)(c * 7u + d);
    uint16_t t3 = (uint16_t)(d * 9u + e);

    sink = (uint16_t)(depth_first() + t0);
    sink = (uint16_t)(depth_of(o) + t1);
    sink = (uint16_t)(depth_first() + t2 + t3);
    return (uint16_t)(t0 ^ t1 ^ t2 ^ t3);
}

__noinline void store_low(unsigned i, uint16_t v)
{
    low_words[i] = v;
    low_bytes[i] = (uint8_t)v;
}

// Each flag is only tested later, so it should never be kept as a stored 0/1
__noinline uint16_t flags_later(body_t * o, uint16_t dx)
{
    bool slime = o->kind == 4;
    bool archer = o->kind == 8;
    uint16_t result = 0;

    if (o->hp)
    {
        o->hp--;
    }

    result += slime ? 16u : 8u;

    if (archer && dx > 0x700u)
    {
        o->kind = 0;
        result += 100u;
    }

    if (slime && dx < 3u)
    {
        result += 1000u;
    }

    return result;
}

typedef struct
{
    uint16_t x;
    uint16_t y;
} shot_t;

shot_t shots[8];
uint16_t shot_life[8];
uint16_t shot_vel[8];
uint16_t shot_out[8];
uint16_t row_starts[16];
uint8_t cell_walls[64];

// A loop walking several arrays at once, with table lookups that should use Y and leave X alone
__noinline void move_shots(unsigned count)
{
    for (unsigned i = 0; i < count; ++i)
    {
        uint16_t x = (uint16_t)(shots[i].x + shot_vel[i]);
        uint16_t row = (uint16_t)(shots[i].y >> 8) & 15u;

        if (cell_walls[(row_starts[row] + (x >> 8)) & 63u])
        {
            x = shots[i].x;
            shot_vel[i] = 0;
        }

        shots[i].x = x;
        shot_life[i] = (uint16_t)(shot_life[i] - 1u);
        shot_out[i] = (uint16_t)(x + shot_life[i]);
    }
}

static uint16_t expected_depth(uint16_t x, uint16_t y)
{
    uint16_t depth = (uint16_t)(depth_rows[(y >> 8) & 7u] + (x >> 8));

    return y > (uint16_t)(depth << 4) ? 0x3000u : 0x2000u;
}

int main(void)
{
    static const uint16_t positions[] = {0x0100, 0x0400, 0x0880, 0x1000, 0x7ff0, 0xfff0};
    unsigned i;
    unsigned j;

    for (i = 0; i < 8; ++i)
    {
        depth_rows[i] = (uint16_t)(i * 37u + 5u);
    }

    // Hit tests against both boxes, with the hit point spent only on a hit
    for (i = 0; i < 6; ++i)
    {
        for (j = 0; j < 6; ++j)
        {
            body_t o = {positions[i], positions[j], (uint8_t)(1u + (i & 1u)), 5};
            bool slime = o.kind == 1;
            int16_t ox = slime ? -(8 << 4) : -(9 << 4);
            int16_t oy = slime ? -(16 << 4) : -(32 << 4);
            uint16_t w = slime ? 16u << 4 : 18u << 4;
            uint16_t h = slime ? 16u << 4 : 32u << 4;
            bool want;

            shot_x = (uint16_t)(positions[(i + j) % 6u] + j * 9u);
            shot_y = (uint16_t)(positions[(i * 5u + j) % 6u] - i * 7u);
            want = (uint16_t)(shot_x - (uint16_t)(o.x + ox)) < w &&
                   (uint16_t)(shot_y - (uint16_t)(o.y + oy)) < h;

            if (hits_for(&o) != (unsigned)want || o.hp != (want ? 4 : 5))
            {
                return 1;
            }
        }
    }

    // Near objects through a far parameter and a wrapper
    for (i = 0; i < 4; ++i)
    {
        uint16_t t;

        bodies[0].x = positions[i];
        bodies[0].y = positions[i + 1u];
        bodies[1].x = positions[i + 2u];
        bodies[1].y = positions[i];
        t = crowded(&bodies[1], (uint16_t)i, 2, 3, 4, 5);

        if (sink != (uint16_t)(expected_depth(bodies[0].x, bodies[0].y) + (uint16_t)(3u * 7u + 4u) +
                               (uint16_t)(4u * 9u + 5u)))
        {
            return 2;
        }

        if (t != (uint16_t)((uint16_t)(i * 3u + 2u) ^ 13u ^ 25u ^ 41u))
        {
            return 3;
        }
    }

    // Low RAM tables written at variable indexes
    for (i = 0; i < 32; ++i)
    {
        store_low(i, (uint16_t)(0x1234u + i * 0x0101u));
    }

    for (i = 0; i < 32; ++i)
    {
        uint16_t v = (uint16_t)(0x1234u + i * 0x0101u);

        if (low_words[i] != v || low_bytes[i] != (uint8_t)v)
        {
            return 4;
        }
    }

    // Flags tested after other work
    for (i = 0; i < 10; ++i)
    {
        for (j = 0; j < 4; ++j)
        {
            static const uint16_t dxs[] = {0, 2, 0x700, 0x701};
            body_t o = {0, 0, (uint8_t)i, (uint8_t)(i & 1u)};
            uint16_t want = (uint16_t)((i == 4 ? 16u : 8u) + (i == 8 && dxs[j] > 0x700u ? 100u : 0u) +
                                       (i == 4 && dxs[j] < 3u ? 1000u : 0u));

            if (flags_later(&o, dxs[j]) != want)
            {
                return 5;
            }

            if (o.kind != ((i == 8 && dxs[j] > 0x700u) ? 0u : i) || o.hp != 0)
            {
                return 6;
            }
        }
    }

    // Shots moving through a wall map, checked against the same steps done here
    for (i = 0; i < 16; ++i)
    {
        row_starts[i] = (uint16_t)(i * 5u + 3u);
    }

    for (i = 0; i < 64; ++i)
    {
        cell_walls[i] = (uint8_t)((i * 7u) % 3u == 0u);
    }

    for (i = 0; i < 8; ++i)
    {
        shots[i].x = (uint16_t)(i * 0x1300u + 0x80u);
        shots[i].y = (uint16_t)(i * 0x0b00u + 0x40u);
        shot_vel[i] = (uint16_t)(0x0100u + i * 0x0090u);
        shot_life[i] = (uint16_t)(20u + i);
    }

    move_shots(8);

    for (i = 0; i < 8; ++i)
    {
        uint16_t old_x = (uint16_t)(i * 0x1300u + 0x80u);
        uint16_t vel = (uint16_t)(0x0100u + i * 0x0090u);
        uint16_t x = (uint16_t)(old_x + vel);
        uint16_t row = (uint16_t)((uint16_t)(i * 0x0b00u + 0x40u) >> 8) & 15u;
        bool wall = (((row * 5u + 3u) + (x >> 8)) & 63u) * 7u % 3u == 0u;
        uint16_t life = (uint16_t)(19u + i);

        if (wall)
        {
            x = old_x;
            vel = 0;
        }

        if (shots[i].x != x || shot_vel[i] != vel || shot_life[i] != life ||
            shot_out[i] != (uint16_t)(x + life))
        {
            return 7;
        }
    }

    return 0;
}
