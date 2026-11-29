#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdint.h>

enum { SLOT_COUNT = 12, GROUP_COUNT = 4 };

static uint16_t slots[2 * SLOT_COUNT];
static uint8_t groups[GROUP_COUNT];
static uint16_t *saved_end;

static struct {
    uint16_t *next;
    uint8_t *group;
    uint16_t bits;
    uint16_t position;
} writer;

__noinline void finish_slots(void)
{
    if (writer.position != 0u) {
        do {
            writer.bits >>= 2;
        } while (++writer.position != 4u);

        *writer.group++ = (uint8_t)writer.bits;
    }

    uint16_t *entry = writer.next;
    uint16_t *drawn_end = entry;

    if (entry < saved_end) {
        do {
            *entry = 0xf000;
            entry += 2;
        } while (entry < saved_end);

        uint8_t *group_end = groups + ((saved_end - slots + 7) >> 3);

        while (writer.group < group_end) {
            *writer.group++ = 0;
        }
    }

    saved_end = drawn_end;
}

static int check_finish(uint16_t start, uint16_t end, uint16_t position)
{
    const uint16_t initial_bits = 0xd2b4;
    const uint16_t shifts = (uint16_t)(4u - position);
    const uint16_t final_bits = position == 0u ? initial_bits :
                                shifts < 8u && shifts ? (uint16_t)(initial_bits >> (2u * shifts)) : 0u;
    const uint16_t first_group = start / 4u;
    const uint16_t after_partial = first_group + (position != 0u);
    const uint16_t group_end = (end + 3u) / 4u;
    const uint16_t final_group = start < end && group_end > after_partial ? group_end : after_partial;

    for (uint16_t i = 0; i < 2u * SLOT_COUNT; ++i) {
        slots[i] = 0x1234;
    }

    for (uint16_t i = 0; i < GROUP_COUNT; ++i) {
        groups[i] = 0x5a;
    }

    writer.next = slots + 2u * start;
    writer.group = groups + first_group;
    writer.bits = initial_bits;
    writer.position = position;
    saved_end = slots + 2u * end;
    finish_slots();

    if (saved_end != writer.next || writer.group != groups + final_group ||
        writer.bits != final_bits || writer.position != (position ? 4u : 0u)) {
        return 1;
    }

    for (uint16_t i = 0; i < SLOT_COUNT; ++i) {
        uint16_t expected = i >= start && i < end ? 0xf000 : 0x1234;

        if (slots[2u * i] != expected || slots[2u * i + 1u] != 0x1234) {
            return 2;
        }
    }

    for (uint16_t i = 0; i < GROUP_COUNT; ++i) {
        uint8_t expected = 0x5a;

        if (position && i == first_group) {
            expected = (uint8_t)final_bits;
        } else if (i >= after_partial && i < final_group) {
            expected = 0;
        }

        if (groups[i] != expected) {
            return 3;
        }
    }

    return 0;
}

int main(void)
{
    static const uint16_t positions[] = {0, 1, 2, 3, 4, UINT16_MAX};

    for (uint16_t i = 0; i < sizeof positions / sizeof positions[0]; ++i) {
        uint16_t position = positions[i];

        if (check_finish(3, 10, position) || check_finish(8, 8, position) ||
            check_finish(8, 4, position)) {
            return 1;
        }
    }

    return 0;
}
