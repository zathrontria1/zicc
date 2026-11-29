#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stddef.h>
#include <stdint.h>

// A sprite packer like Dragon's obj_draw_objects(): a static writer struct holds cursors into
// two OAM arrays, and each visible section is appended through them. Objects are found by a
// byte offset into a named array, read from an order list
#define OBJ_COUNT 12
#define SECTIONS 3

typedef struct
{
    uint16_t xy;
    uint16_t attr;
    uint16_t hi;
} spr_t;

typedef struct
{
    uint16_t kind;
    uint16_t index;
    uint16_t section_count;
    uint16_t pad[5];
    spr_t spr[SECTIONS];
} obj_t;

typedef struct
{
    uint16_t *entry;
    uint8_t *high_entry;
    uint16_t high;
    uint16_t position;
    uint8_t *group_entry;
    uint8_t group;
} writer_t;

obj_t objects[OBJ_COUNT];
uint16_t order[OBJ_COUNT];
uint16_t *order_end;
spr_t extra[4];
uint8_t extra_groups[4];
uint16_t extra_count;
uint8_t oam[544];
uint8_t oam_group[128];
uint8_t ref_oam[544];
uint8_t ref_group[128];

static writer_t writer;

#define obj_field(off, field) (*(uint16_t *)((uint8_t *)objects + (off) + offsetof(obj_t, field)))
#define spr_field(off, field) \
    (*(uint16_t *)((uint8_t *)objects + (off) + offsetof(obj_t, spr) + offsetof(spr_t, field)))

static void emit(uint16_t xy, uint16_t attr, uint16_t high)
{
    *writer.group_entry++ = writer.group;
    *writer.entry++ = xy;
    *writer.entry++ = attr;
    writer.high = (writer.high >> 2) | high;

    if (++writer.position == 4)
    {
        writer.position = 0;
        *writer.high_entry++ = (uint8_t)writer.high;
    }
}

__noinline void finish(void)
{
    if (writer.position != 0)
    {
        *writer.high_entry++ = (uint8_t)(writer.high >> (2 * (4 - writer.position)));
    }
}

__noinline void pack_sprites(void)
{
    uint16_t *cursor = order;

    writer.entry = (uint16_t *)&oam[64 * 4];
    writer.high_entry = &oam[512 + 64 / 4];
    writer.group_entry = &oam_group[64];
    writer.high = 0;
    writer.position = 0;

    do
    {
        uint16_t off = *cursor;
        unsigned count;

        writer.group = off == 0 ? 2 : obj_field(off, index) & 1;

        if (spr_field(off, xy) != 0xe000)
        {
            emit(spr_field(off, xy), spr_field(off, attr), spr_field(off, hi));
        }

        count = obj_field(off, section_count);

        if (count != 1)
        {
            uint16_t next = off;

            do
            {
                next += sizeof(spr_t);

                if (spr_field(next, xy) != 0xe000)
                {
                    emit(spr_field(next, xy), spr_field(next, attr), spr_field(next, hi));
                }
            } while (--count != 1);
        }

        cursor++;
    } while (cursor != order_end);

    // A second loop picks the writer up where the first one left it
    for (uint16_t i = 0; i < extra_count; i++)
    {
        const spr_t *sprite = &extra[i];

        writer.group = extra_groups[i];
        emit(sprite->xy, sprite->attr, sprite->hi);
    }

    finish();
}

// Fields at fixed offsets of each listed object, read by its loaded byte offset
__noinline uint16_t sum_visible(void)
{
    uint16_t *cursor = order;
    uint16_t sum = 0;

    do
    {
        uint16_t off = *cursor;

        if (spr_field(off, xy) != 0xe000)
        {
            sum += spr_field(off, attr) ^ spr_field(off, hi);
            sum += obj_field(off, index) + obj_field(off, section_count) + obj_field(off, kind);
        }

        cursor++;
    } while (cursor != order_end);

    return sum;
}

static uint16_t reference_sum(uint16_t used)
{
    uint16_t sum = 0;

    for (uint16_t k = 0; k < used; ++k)
    {
        const obj_t *o = &objects[order[k] / sizeof(obj_t)];

        if (o->spr[0].xy != 0xe000)
        {
            sum += o->spr[0].attr ^ o->spr[0].hi;
            sum += o->index + o->section_count + o->kind;
        }
    }

    return sum;
}

// The same packing with plain indexes
static void reference(uint16_t used)
{
    uint16_t entry = 64 * 4;
    uint16_t high_entry = 512 + 64 / 4;
    uint16_t group_entry = 64;
    uint16_t high = 0;
    uint16_t position = 0;

    for (uint16_t k = 0; k < used; ++k)
    {
        const obj_t *o = &objects[order[k] / sizeof(obj_t)];
        uint8_t group = order[k] == 0 ? 2 : (uint8_t)(o->index & 1);

        for (uint16_t s = 0; s < o->section_count; ++s)
        {
            if (o->spr[s].xy == 0xe000)
            {
                continue;
            }

            ref_group[group_entry++] = group;
            ref_oam[entry++] = (uint8_t)o->spr[s].xy;
            ref_oam[entry++] = (uint8_t)(o->spr[s].xy >> 8);
            ref_oam[entry++] = (uint8_t)o->spr[s].attr;
            ref_oam[entry++] = (uint8_t)(o->spr[s].attr >> 8);
            high = (uint16_t)((high >> 2) | o->spr[s].hi);

            if (++position == 4)
            {
                position = 0;
                ref_oam[high_entry++] = (uint8_t)high;
            }
        }
    }

    for (uint16_t i = 0; i < extra_count; i++)
    {
        ref_group[group_entry++] = extra_groups[i];
        ref_oam[entry++] = (uint8_t)extra[i].xy;
        ref_oam[entry++] = (uint8_t)(extra[i].xy >> 8);
        ref_oam[entry++] = (uint8_t)extra[i].attr;
        ref_oam[entry++] = (uint8_t)(extra[i].attr >> 8);
        high = (uint16_t)((high >> 2) | extra[i].hi);

        if (++position == 4)
        {
            position = 0;
            ref_oam[high_entry++] = (uint8_t)high;
        }
    }

    if (position != 0)
    {
        ref_oam[high_entry++] = (uint8_t)(high >> (2 * (4 - position)));
    }
}

static uint16_t seed = 0x2468u;

static uint16_t next_value(void)
{
    seed = (uint16_t)(seed * 25173u + 13849u);
    return seed;
}

int main(void)
{
    for (uint16_t round = 0; round < 8; ++round)
    {
        uint16_t used = (uint16_t)(1u + round % OBJ_COUNT + (round > 5 ? 4u : 0u));

        if (used > OBJ_COUNT)
        {
            used = OBJ_COUNT;
        }

        for (uint16_t i = 0; i < OBJ_COUNT; ++i)
        {
            objects[i].kind = next_value();
            objects[i].index = i;
            objects[i].section_count = (uint16_t)(1u + (round & 1 ? next_value() % SECTIONS : 0u));

            for (uint16_t s = 0; s < SECTIONS; ++s)
            {
                uint16_t value = next_value();

                objects[i].spr[s].xy = (value & 3u) == 0 ? 0xe000u : value;
                objects[i].spr[s].attr = next_value();
                objects[i].spr[s].hi = (uint16_t)((next_value() & 3u) << 6);
            }

            order[i] = (uint16_t)(((i * 5u + round) % OBJ_COUNT) * sizeof(obj_t));
        }

        order_end = &order[used];
        extra_count = round & 3u;

        for (uint16_t i = 0; i < 4; ++i)
        {
            extra[i].xy = next_value();
            extra[i].attr = next_value();
            extra[i].hi = (uint16_t)((next_value() & 3u) << 6);
            extra_groups[i] = (uint8_t)(next_value() & 1u);
        }

        for (uint16_t i = 0; i < sizeof oam; ++i)
        {
            oam[i] = ref_oam[i] = (uint8_t)(i * 7u);
        }

        for (uint16_t i = 0; i < sizeof oam_group; ++i)
        {
            oam_group[i] = ref_group[i] = 0x55;
        }

        if (sum_visible() != reference_sum(used))
        {
            return 40 + round;
        }

        pack_sprites();
        reference(used);

        for (uint16_t i = 0; i < sizeof oam; ++i)
        {
            if (oam[i] != ref_oam[i])
            {
                return 1 + round;
            }
        }

        for (uint16_t i = 0; i < sizeof oam_group; ++i)
        {
            if (oam_group[i] != ref_group[i])
            {
                return 20 + round;
            }
        }
    }

    return 0;
}
