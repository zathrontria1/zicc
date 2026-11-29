#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __loram
#endif

#include <stdint.h>

// Spawn counters like Dragon's item_spawn(): the old count picks a slot and the count steps up
uint16_t count;
uint16_t slots[16];

__noinline void add_slot(uint16_t value)
{
    unsigned i = count++;

    slots[i] = value;
}

// A byte toggle like Dragon's explosion_spawn(): only the low bit of the old value is kept
uint8_t group;
uint8_t groups[16];

__noinline void mark_group(unsigned slot)
{
    groups[slot] = group++ & 1;
}

// A sprite counter like enemy_projectile_draw_sprite(): the old value is read twice
uint16_t sprite_count;
uint16_t sprite_x[16];
uint16_t sprite_y[16];

__noinline void add_sprite(uint16_t x, uint16_t y)
{
    unsigned index = sprite_count++;

    sprite_x[index] = x;
    sprite_y[index] = y + index;
}

// A flicker patch like Dragon's video_oam_flicker_patch_small(): the old count indexes
// byte tables in X, and the saved copy is read again after X is reused
uint8_t phase;
uint8_t kinds[128];
__loram uint8_t oam_y[544];
uint8_t saved_slot[128];
uint8_t saved_y[128];
uint16_t saved_count;

static void patch_small(unsigned first, unsigned end)
{
    for (unsigned i = first; i < end; i++)
    {
        if (kinds[i] == phase)
        {
            unsigned saved = saved_count++;

            saved_slot[saved] = (uint8_t)i;
            saved_y[saved] = oam_y[i * 4 + 1];
            oam_y[i * 4 + 1] = 240;
        }
    }
}

uint16_t pool_end;

__noinline void patch_pools(unsigned first)
{
    patch_small(first, pool_end);
    patch_small(0, first);
}

// The old count indexes a byte table in X, X is reused, and the count is needed again
uint16_t log_count;
uint8_t log_a[64];
uint8_t log_b[64];
uint16_t log_at[64];

__noinline void log_pair(uint8_t a, unsigned at)
{
    unsigned n = log_count++;

    log_a[n] = a;
    log_at[at] = (uint16_t)n;
    log_b[n] = a;
}

// A call with stack arguments right before the frame is freed, like Dragon's func_player()
unsigned seen;

__noinline void finish(unsigned a, unsigned b, unsigned c, unsigned d, unsigned e)
{
    seen = a + b * 3u + c * 5u + d * 7u + e;
}

__noinline void fill(unsigned *p)
{
    p[1] = p[0] + 1u;
    p[2] = p[0] + 2u;
    p[3] = p[0] + 3u;
}

__noinline void run(unsigned x)
{
    unsigned local[4];

    local[0] = x;
    fill(local);
    finish(x, local[1], local[2], local[3], 5);
}

int main(void)
{
    count = 0;

    for (unsigned i = 0; i < 16; ++i)
    {
        add_slot((uint16_t)(i * 9u + 4u));
    }

    if (count != 16)
    {
        return 1;
    }

    for (unsigned i = 0; i < 16; ++i)
    {
        if (slots[i] != i * 9u + 4u)
        {
            return 2;
        }
    }

    group = 0xfe;

    mark_group(4);
    mark_group(5);
    mark_group(6);

    if (groups[4] != 0 || groups[5] != 1 || groups[6] != 0 || group != 1)
    {
        return 3;
    }

    sprite_count = 2;
    add_sprite(40, 50);
    add_sprite(41, 60);

    if (sprite_count != 4 || sprite_x[2] != 40 || sprite_y[2] != 52 ||
        sprite_x[3] != 41 || sprite_y[3] != 63)
    {
        return 4;
    }

    for (unsigned i = 0; i < 32; ++i)
    {
        kinds[i] = (uint8_t)(i % 3u);
        oam_y[i * 4 + 1] = (uint8_t)(i + 7u);
    }

    phase = 1;
    saved_count = 0;
    pool_end = 20;
    patch_pools(2);

    if (saved_count != 7)
    {
        return 6;
    }

    if (saved_slot[6] != 1 || saved_y[6] != 8)
    {
        return 8;
    }

    for (unsigned n = 0; n < 6; ++n)
    {
        unsigned i = 4u + n * 3u;

        if (saved_slot[n] != i || saved_y[n] != i + 7u || oam_y[i * 4 + 1] != 240)
        {
            return 7;
        }
    }

    log_count = 3;
    log_pair(77, 9);

    if (log_count != 4 || log_a[3] != 77 || log_b[3] != 77 || log_at[9] != 3)
    {
        return 9;
    }

    run(10);

    if (seen != 10u + 11u * 3u + 12u * 5u + 13u * 7u + 5u)
    {
        return 5;
    }

    return 0;
}
