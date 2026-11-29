#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __far
#define __dpage
#endif

#include <stdint.h>

// A row builder like Dragon's map_build_row(): a far cursor made from a near named grid reads
// one byte per cell, and each byte picks a word from a table
uint8_t grid[512];
uint16_t rows[16];
uint8_t tiles[16 * 16 + 16];

__noinline void build_row(unsigned world_row)
{
    const uint8_t * __far cell = grid + ((world_row >> 1) << 5);
    unsigned half = (world_row & 1) << 2;
    unsigned entry;

    entry = ((unsigned)cell[0] << 4) | half;
    rows[0] = *(const uint16_t * __far)(tiles + 8 + entry);
    entry = ((unsigned)cell[1] << 4) | half;
    rows[1] = *(const uint16_t * __far)(tiles + 8 + entry);
    entry = ((unsigned)cell[2] << 4) | half;
    rows[2] = *(const uint16_t * __far)(tiles + 8 + entry);
    entry = ((unsigned)cell[31] << 4) | half;
    rows[3] = *(const uint16_t * __far)(tiles + 8 + entry);
}

// A field lookup like Dragon's pathfinding_steps(): a direct page pointer global is tested and
// then indexed, and the result steps down by a small constant
__dpage uint8_t *ready;
uint8_t field[64];

__noinline unsigned steps(unsigned cell)
{
    uint8_t *here_field = ready;

    if (!here_field)
    {
        return 0xffff;
    }

    uint8_t here = here_field[cell];

    if (here < 2)
    {
        return 0xffff;
    }

    return here - 2;
}

static uint16_t tile_word(unsigned entry)
{
    return (uint16_t)(tiles[8 + entry] | (tiles[9 + entry] << 8));
}

int main(void)
{
    for (unsigned i = 0; i < sizeof grid; ++i)
    {
        grid[i] = (uint8_t)((i * 37u + 11u) & 15u);
    }

    for (unsigned i = 0; i < sizeof tiles; ++i)
    {
        tiles[i] = (uint8_t)(i * 13u + 7u);
    }

    for (unsigned row = 0; row < 32; row += 7)
    {
        const uint8_t *cells = grid + ((row >> 1) << 5);
        unsigned half = (row & 1) << 2;

        build_row(row);

        if (rows[0] != tile_word(((unsigned)cells[0] << 4) | half) ||
            rows[1] != tile_word(((unsigned)cells[1] << 4) | half) ||
            rows[2] != tile_word(((unsigned)cells[2] << 4) | half) ||
            rows[3] != tile_word(((unsigned)cells[31] << 4) | half))
        {
            return 1;
        }
    }

    ready = 0;

    if (steps(3) != 0xffff)
    {
        return 2;
    }

    for (unsigned i = 0; i < sizeof field; ++i)
    {
        field[i] = (uint8_t)(i * 5u);
    }

    ready = field;

    for (unsigned i = 0; i < sizeof field; ++i)
    {
        unsigned expected = field[i] < 2 ? 0xffffu : field[i] - 2u;

        if (steps(i) != expected)
        {
            return 3;
        }
    }

    return 0;
}
