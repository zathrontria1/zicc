// Grid neighbours read at constant offsets. flood() keeps a queue of pointers to the cell one row above each
// reached cell, so every neighbour is a non-negative offset from it; the first two reads come before the
// unconditional p[0] read that proves p points into the grid. step_back() reads a[cell - 1] and a[cell - 32], which
// may address from the symbol minus the step. step_forward() reads a[cell + 32], where an index sum that wraps at 64K
// is well defined, so it must keep its wrap

#define ROW 32
#define ROWS 16

static unsigned char grid[ROW * ROWS];
static unsigned char expected[ROW * ROWS];
static unsigned char *queue[ROW * ROWS];
static unsigned short reference_queue[ROW * ROWS];
static unsigned cells[8];
static unsigned seed;

static unsigned next_random(void)
{
    seed = seed * 25173u + 13849u;

    return seed >> 8;
}

// Breadth-first distances from start, 2 at the start; 0 is open floor and 1 is wall
__noinline void flood(unsigned start)
{
    unsigned char **head = queue;
    unsigned char **tail = queue;

    grid[start] = 2;
    *tail++ = grid + start - ROW;

    while (head != tail)
    {
        unsigned char *above = *head++;
        unsigned char step = above[ROW] + 1;

        if (above[ROW - 1] == 0)
        {
            above[ROW - 1] = step;
            *tail++ = above - 1;
        }

        if (above[ROW + 1] == 0)
        {
            above[ROW + 1] = step;
            *tail++ = above + 1;
        }

        if (above[0] == 0)
        {
            above[0] = step;
            *tail++ = above - ROW;
        }

        if (above[ROW * 2] == 0)
        {
            above[ROW * 2] = step;
            *tail++ = above + ROW;
        }
    }

    return;
}

__noinline unsigned step_back(unsigned k)
{
    unsigned cell = cells[k];

    return grid[cell - 1] + grid[cell - ROW];
}

__noinline unsigned step_forward(unsigned k)
{
    unsigned cell = cells[k];

    // The cast keeps the 16-bit wrap on a host with wider int
    return grid[(unsigned short)(cell + ROW)];
}

static void make_grid(unsigned char *out)
{
    for (unsigned i = 0; i < ROW * ROWS; i++)
    {
        unsigned x = i % ROW;
        unsigned y = i / ROW;

        out[i] = x == 0 || x == ROW - 1 || y == 0 || y == ROWS - 1 || (next_random() & 7) == 0;
    }

    return;
}

static void reference_flood(unsigned start)
{
    static const int steps[4] = { -1, 1, -ROW, ROW };
    unsigned head = 0;
    unsigned tail = 0;

    expected[start] = 2;
    reference_queue[tail++] = (unsigned short)start;

    while (head != tail)
    {
        unsigned cell = reference_queue[head++];

        for (unsigned d = 0; d < 4; d++)
        {
            unsigned next = (unsigned)((int)cell + steps[d]);

            if (expected[next] == 0)
            {
                expected[next] = (unsigned char)(expected[cell] + 1);
                reference_queue[tail++] = (unsigned short)next;
            }
        }
    }

    return;
}

int main(void)
{
    seed = 91;

    for (unsigned round = 0; round < 4; round++)
    {
        unsigned start = ROW * (2 + round * 3) + 3 + round * 7;

        make_grid(grid);
        grid[start] = 0;

        for (unsigned i = 0; i < ROW * ROWS; i++)
        {
            expected[i] = grid[i];
        }

        flood(start);
        reference_flood(start);

        for (unsigned i = 0; i < ROW * ROWS; i++)
        {
            if (grid[i] != expected[i])
            {
                return 1 + round;
            }
        }
    }

    for (unsigned k = 0; k < 8; k++)
    {
        cells[k] = ROW + 1 + next_random() % (ROW * (ROWS - 2) - 2);

        if (step_back(k) != (unsigned)grid[cells[k] - 1] + grid[cells[k] - ROW])
        {
            return 10 + k;
        }

        if (step_forward(k) != grid[(unsigned short)(cells[k] + ROW)])
        {
            return 20 + k;
        }
    }

    // A wrapped index sum is well defined: 0xffff + ROW reads grid[ROW - 1]
    cells[0] = 0xffffu;

    if (step_forward(0) != grid[ROW - 1])
    {
        return 30;
    }

    return 0;
}
