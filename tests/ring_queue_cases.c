#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

// A breadth-first flood over a walled grid, grown a few cells per call through a word ring
#define ROW_SHIFT 4
#define ROWS 12
#define CELLS (ROWS << ROW_SHIFT)
#define QUEUE_MASK 63 // small enough that the read and write positions wrap during one flood
#define FAR 0xfe

unsigned char field[CELLS];
unsigned char reference[CELLS];
unsigned short queue[QUEUE_MASK + 1];
unsigned short head;
unsigned short tail;
unsigned char *field_ptr; // read through memory, as a field that swaps between buffers would be
unsigned char busy;

// Grow the flood by up to eight cells
__noinline void flood_step(void)
{
    unsigned char *f = field_ptr;
    unsigned h = head;
    unsigned t = tail;
    unsigned budget = 8;

    do
    {
        if (h == t)
        {
            busy = 0;
            break;
        }

        unsigned cell = queue[h];
        h = (h + 1) & QUEUE_MASK;

        unsigned char *c = f + cell;
        unsigned char step = *c + 1;

        if (step > FAR)
        {
            continue;
        }

        if (c[-1] == 0)
        {
            c[-1] = step;
            queue[t] = cell - 1;
            t = (t + 1) & QUEUE_MASK;
        }

        if (c[1] == 0)
        {
            c[1] = step;
            queue[t] = cell + 1;
            t = (t + 1) & QUEUE_MASK;
        }

        if (c[-(1 << ROW_SHIFT)] == 0)
        {
            c[-(1 << ROW_SHIFT)] = step;
            queue[t] = cell - (1 << ROW_SHIFT);
            t = (t + 1) & QUEUE_MASK;
        }

        if (c[1 << ROW_SHIFT] == 0)
        {
            c[1 << ROW_SHIFT] = step;
            queue[t] = cell + (1 << ROW_SHIFT);
            t = (t + 1) & QUEUE_MASK;
        }
    } while (--budget);

    head = h;
    tail = t;
}

// Walls on the border plus a few inside, written the same way into both grids
static void build_grid(unsigned char *grid, unsigned seed)
{
    unsigned i;

    for (i = 0; i < CELLS; ++i)
    {
        unsigned x = i & ((1 << ROW_SHIFT) - 1);
        unsigned y = i >> ROW_SHIFT;

        seed = seed * 109u + 89u;
        grid[i] = x == 0 || y == 0 || x == (1 << ROW_SHIFT) - 1 || y == ROWS - 1 || (seed & 0x700) == 0x700;
    }
}

// The same flood in one pass with a plain queue
__noinline void reference_flood(unsigned target)
{
    static unsigned short plain[CELLS];
    unsigned read = 0;
    unsigned write = 1;

    reference[target] = 2;
    plain[0] = (unsigned short)target;

    while (read != write)
    {
        unsigned cell = plain[read++];
        unsigned char step = reference[cell] + 1;
        int k;
        static const int offsets[4] = { -1, 1, -(1 << ROW_SHIFT), 1 << ROW_SHIFT };

        for (k = 0; k < 4; ++k)
        {
            if (reference[cell + offsets[k]] == 0)
            {
                reference[cell + offsets[k]] = step;
                plain[write++] = (unsigned short)(cell + offsets[k]);
            }
        }
    }
}

static int flood_matches(unsigned seed, unsigned target, unsigned start)
{
    unsigned calls = 0;
    unsigned i;

    build_grid(field, seed);
    build_grid(reference, seed);
    field[target] = 0;
    reference[target] = 0;
    reference_flood(target);

    // Start near the end of the ring so both positions wrap while the flood grows
    field[target] = 2;
    queue[start] = (unsigned short)target;
    head = (unsigned short)start;
    tail = (unsigned short)((start + 1) & QUEUE_MASK);
    field_ptr = field;
    busy = 1;

    while (busy)
    {
        flood_step();

        if (++calls > 1000)
        {
            return 0;
        }
    }

    for (i = 0; i < CELLS; ++i)
    {
        if (field[i] != reference[i])
        {
            return 0;
        }
    }

    return 1;
}

int main(void)
{
    if (!flood_matches(1, 5 * 16 + 7, 0))
    {
        return 1;
    }

    if (!flood_matches(7, 3 * 16 + 3, 60))
    {
        return 2;
    }

    if (!flood_matches(23, 9 * 16 + 12, 31))
    {
        return 3;
    }

    if (!flood_matches(41, 6 * 16 + 1, 63))
    {
        return 4;
    }

    return 0;
}
