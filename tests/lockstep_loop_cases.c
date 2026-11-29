#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __loram
#endif

#include <stdint.h>

// A pool walk like Dragon's fireball_update_live(): one item pointer, two word arrays and a
// low-RAM sprite cursor all advance by one 4-byte slot together, and removing an item moves
// the last one into its slot and shrinks the end
#define COUNT 32

typedef struct
{
    uint16_t x;
    uint16_t y;
} item_t;

item_t items[COUNT];
uint16_t item_life[COUNT * 2];
uint16_t item_vel[COUNT * 2];
__loram uint8_t sprite_bytes[COUNT * 4];
item_t *items_end;
uint16_t visible_count;

item_t ref_items[COUNT];
uint16_t ref_life[COUNT * 2];
uint16_t ref_vel[COUNT * 2];
uint16_t ref_sprites[COUNT * 2];
uint16_t ref_count;
uint16_t ref_visible;

static __noinline void despawn(item_t *it)
{
    uint16_t slot = (uint16_t)(it - items);
    uint16_t last;

    --items_end;
    last = (uint16_t)(items_end - items);
    *it = *items_end;
    item_life[slot * 2] = item_life[last * 2];
    item_vel[slot * 2] = item_vel[last * 2];
    item_vel[slot * 2 + 1] = item_vel[last * 2 + 1];
}

__noinline void update_items(void)
{
    item_t *f = items;
    item_t *end = items_end;
    uint16_t *life = item_life;
    uint16_t *vel = item_vel;
    uint16_t *o = (uint16_t *)sprite_bytes;

    while (f != end)
    {
        if (--*life == 0)
        {
            despawn(f);
            end = items_end;
            continue;
        }

        f->x += vel[0];
        f->y += vel[1];

        // Items that drift off the bottom despawn too, from a second place
        if (f->y >= 0xf000u)
        {
            despawn(f);
            end = items_end;
            continue;
        }

        if (f->x < 0x8000u)
        {
            *o++ = f->x;
            *o++ = f->y;
            ++visible_count;
        }
        else
        {
            *o = 0xf000;
            o += 2;
        }

        f++;
        life += 2;
        vel += 2;
    }
}

// The same walk with plain indexes, as the expected result
static void reference_despawn(uint16_t k)
{
    --ref_count;
    ref_items[k] = ref_items[ref_count];
    ref_life[k * 2] = ref_life[ref_count * 2];
    ref_vel[k * 2] = ref_vel[ref_count * 2];
    ref_vel[k * 2 + 1] = ref_vel[ref_count * 2 + 1];
}

static void update_reference(void)
{
    uint16_t k = 0;

    while (k != ref_count)
    {
        if (--ref_life[k * 2] == 0)
        {
            reference_despawn(k);
            continue;
        }

        ref_items[k].x += ref_vel[k * 2];
        ref_items[k].y += ref_vel[k * 2 + 1];

        if (ref_items[k].y >= 0xf000u)
        {
            reference_despawn(k);
            continue;
        }

        if (ref_items[k].x < 0x8000u)
        {
            ref_sprites[k * 2] = ref_items[k].x;
            ref_sprites[k * 2 + 1] = ref_items[k].y;
            ++ref_visible;
        }
        else
        {
            ref_sprites[k * 2] = 0xf000;
        }

        ++k;
    }
}

// A byte scan like Dragon's flicker_patch_small(): the end has a known limit, so the group
// array is read by index with no separate pointer
uint8_t groups[128];
uint8_t phase;
uint8_t saved_slot[128];
uint8_t saved_y[128];
uint16_t saved_count;
uint8_t oam_bytes[512];

__noinline void hide_phase(uint16_t first, uint16_t end0)
{
    uint16_t end = end0 & 0xff;

    for (uint16_t i = first; i < end; i++)
    {
        if (groups[i] == phase)
        {
            uint16_t s = saved_count++;

            saved_slot[s] = (uint8_t)i;
            saved_y[s] = oam_bytes[i * 4 + 1];
            oam_bytes[i * 4 + 1] = 240;
        }
    }
}

static uint16_t seed = 0x1234u;

static uint16_t next_value(void)
{
    seed = (uint16_t)(seed * 25173u + 13849u);
    return seed;
}

static void fill_pool(uint16_t count)
{
    for (uint16_t k = 0; k < COUNT; ++k)
    {
        uint16_t life = (uint16_t)(1u + (next_value() & 7u));
        uint16_t vx = (uint16_t)(next_value() & 0x0fffu);
        uint16_t vy = next_value();
        uint16_t x = next_value();
        uint16_t y = next_value();

        items[k].x = x;
        items[k].y = y;
        ref_items[k].x = x;
        ref_items[k].y = y;
        item_life[k * 2] = life;
        ref_life[k * 2] = life;
        item_vel[k * 2] = vx;
        item_vel[k * 2 + 1] = vy;
        ref_vel[k * 2] = vx;
        ref_vel[k * 2 + 1] = vy;
    }

    items_end = items + count;
    ref_count = count;
    visible_count = 0;
    ref_visible = 0;
}

static int pool_matches(void)
{
    uint16_t count = (uint16_t)(items_end - items);

    if (count != ref_count || visible_count != ref_visible)
    {
        return 0;
    }

    for (uint16_t k = 0; k < count; ++k)
    {
        const uint16_t *sprite = (const uint16_t *)sprite_bytes + k * 2;

        if (items[k].x != ref_items[k].x || items[k].y != ref_items[k].y ||
            item_life[k * 2] != ref_life[k * 2] || item_vel[k * 2] != ref_vel[k * 2] ||
            item_vel[k * 2 + 1] != ref_vel[k * 2 + 1] || sprite[0] != ref_sprites[k * 2])
        {
            return 0;
        }

        if (sprite[0] != 0xf000u && sprite[1] != ref_sprites[k * 2 + 1])
        {
            return 0;
        }
    }

    return 1;
}

int main(void)
{
    // Empty, partial and full pools, each run for frames until items despawn
    static const uint16_t sizes[] = {0, 1, 2, 7, 16, 31, COUNT};

    for (uint16_t s = 0; s < sizeof sizes / sizeof sizes[0]; ++s)
    {
        fill_pool(sizes[s]);

        for (uint16_t frame = 0; frame < 10; ++frame)
        {
            update_items();
            update_reference();

            if (!pool_matches())
            {
                return 1 + s;
            }
        }

        if (items_end != items)
        {
            return 20 + s;
        }
    }

    // Byte scans over several ranges, against a plain count of the matches
    for (uint16_t round = 0; round < 6; ++round)
    {
        uint16_t first = (uint16_t)(round * 9u);
        uint16_t end = (uint16_t)(round == 5 ? 128u : 40u + round * 17u);
        uint16_t want = 0;

        for (uint16_t i = 0; i < 128; ++i)
        {
            groups[i] = (uint8_t)(next_value() & 3u);
        }

        for (uint16_t i = 0; i < 512; ++i)
        {
            oam_bytes[i] = (uint8_t)i;
        }

        phase = (uint8_t)(round & 3u);
        saved_count = 0;

        for (uint16_t i = first; i < end; ++i)
        {
            want += groups[i] == phase;
        }

        hide_phase(first, (uint16_t)(end | 0x300u));

        if (saved_count != want)
        {
            return 40 + round;
        }

        for (uint16_t s = 0; s < saved_count; ++s)
        {
            uint16_t i = saved_slot[s];

            if (i < first || i >= end || groups[i] != phase || saved_y[s] != (uint8_t)(i * 4u + 1u) ||
                oam_bytes[i * 4 + 1] != 240)
            {
                return 50 + round;
            }
        }
    }

    return 0;
}
