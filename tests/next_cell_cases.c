#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __dpage
#endif

// A flow-field step: pick a neighbour one step closer to the target that no one holds, as Dragon's
// pathfinding_next_cell() does. Neighbours sit at plus or minus one cell and plus or minus one row
#define ROW_SHIFT 5
#define ROWS 12
#define CELLS (ROWS << ROW_SHIFT)
#define NONE 0xffff
#define TARGET 2

unsigned char field[CELLS];
unsigned char taken[CELLS];
__dpage unsigned char *field_ready; // read through memory, as a field that swaps between buffers would be
unsigned target_cell;

__noinline unsigned next_cell(unsigned cell)
{
    unsigned char *f = field_ready;

    if (!f)
    {
        return NONE;
    }

    unsigned char *c = f + cell;
    unsigned char here = *c;

    if (here <= TARGET + 1)
    {
        return NONE;
    }

    unsigned char closer = here - 1;
    unsigned target = target_cell;
    int side = (target & 31) < (cell & 31) ? -1 : 1;
    int row = target < (cell & ~31u) ? -(1 << ROW_SHIFT) : (1 << ROW_SHIFT);
    unsigned char *t = taken + cell;

    if (c[side] == closer && t[side] == 0)
    {
        return cell + side;
    }

    if (c[row] == closer && t[row] == 0)
    {
        return cell + row;
    }

    if (c[-side] == closer && t[-side] == 0)
    {
        return cell - side;
    }

    if (c[-row] == closer && t[-row] == 0)
    {
        return cell - row;
    }

    return NONE;
}

// The same choice written out with plain array indexes
static unsigned reference_next(unsigned cell)
{
    static const int order[4] = { 0, 1, 2, 3 };
    int side;
    int row;
    int k;

    if (!field_ready || field[cell] <= TARGET + 1)
    {
        return NONE;
    }

    side = (target_cell & 31) < (cell & 31) ? -1 : 1;
    row = target_cell < (cell & ~31u) ? -(1 << ROW_SHIFT) : (1 << ROW_SHIFT);

    for (k = 0; k < 4; ++k)
    {
        int step = order[k] == 0 ? side : order[k] == 1 ? row : order[k] == 2 ? -side : -row;
        unsigned near_cell = cell + step;

        if (field[near_cell] == field[cell] - 1 && taken[near_cell] == 0)
        {
            return near_cell;
        }
    }

    return NONE;
}

// A distance field over a walled grid, with a few held cells and a moving target
static void build(unsigned seed)
{
    unsigned i;

    for (i = 0; i < CELLS; ++i)
    {
        unsigned x = i & 31;
        unsigned y = i >> ROW_SHIFT;
        unsigned dx = x > 12 ? x - 12 : 12 - x;
        unsigned dy = y > 5 ? y - 5 : 5 - y;

        seed = seed * 109u + 89u;
        field[i] = x == 0 || y == 0 || x == 31 || y == ROWS - 1 ? 1 : (unsigned char)(TARGET + dx + dy);

        // Some floor cells stay unreached and some are held by another object
        if ((seed & 0x1c00) == 0x1c00 && field[i] != 1)
        {
            field[i] = 0;
        }

        taken[i] = (seed & 0x0700) == 0x0300;
    }
}

int main(void)
{
    unsigned round;
    unsigned cell;

    field_ready = 0;

    if (next_cell(40) != NONE)
    {
        return 1;
    }

    field_ready = field;

    for (round = 0; round < 6; ++round)
    {
        build(round * 37u + 5u);
        target_cell = (round * 71u) % CELLS;

        for (cell = 33; cell < CELLS - 33; ++cell)
        {
            if (next_cell(cell) != reference_next(cell))
            {
                return 2 + round;
            }
        }
    }

    return 0;
}
