// Grid neighbours read at constant offsets. flood() keeps a queue of pointers to the cell one row above each
// reached cell, so every neighbour is a non-negative offset from it; the first two reads come before the
// unconditional p[0] read that proves p points into the grid. step_back() reads a[cell - 1] and a[cell - 32], which
// may address from the symbol minus the step. step_forward() reads a[cell + 32], where an index sum that wraps at 64K
// is well defined, so it must keep its wrap. step_forward_proved() and rom_window() also read a[cell] itself, which
// keeps cell inside the object, so their sums cannot wrap. rom_forward() reads only a ROM table's wrapped sum.
// clear_words() stores eight words at a time through p, starting with p[0], which keeps p[1] to p[7] in p's bank

#define ROW 32
#define ROWS 16

static const unsigned short weights[16] = {
    0x0301, 0x0402, 0x1503, 0x0904, 0x2605, 0x5306, 0x5807, 0x9708,
    0x9309, 0x230a, 0x840b, 0x620c, 0x640d, 0x330e, 0x830f, 0x2710
};

static unsigned char grid[ROW * ROWS];
static unsigned char expected[ROW * ROWS];
static unsigned char *queue[ROW * ROWS];
static unsigned short reference_queue[ROW * ROWS];
static unsigned cells[8];
static unsigned short words[24];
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

__noinline unsigned step_forward_proved(unsigned k)
{
    unsigned cell = cells[k];

    return grid[cell] + grid[(unsigned short)(cell + ROW)];
}

// The first read comes before the proving weights[i] read and the last one after it
__noinline unsigned rom_window(unsigned i)
{
    unsigned before = weights[(unsigned short)(i + 2)];
    unsigned here = weights[i];

    return before + here + weights[(unsigned short)(i + 3)];
}

__noinline unsigned rom_forward(unsigned i)
{
    return weights[(unsigned short)(i + 1)];
}

// The next block steps from p itself, not from the address of the last store
__noinline void clear_words(unsigned short *p, unsigned count)
{
    for (; count >= 8; count -= 8, p += 8)
    {
        p[0] = 0;
        p[1] = 0;
        p[2] = 0;
        p[3] = 0;
        p[4] = 0;
        p[5] = 0;
        p[6] = 0;
        p[7] = 0;
    }

    for (; count != 0; count--)
    {
        *p++ = 0;
    }

    return;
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

        if (step_forward_proved(k) != (unsigned)grid[cells[k]] + grid[cells[k] + ROW])
        {
            return 40 + k;
        }
    }

    for (unsigned i = 0; i < 13; i++)
    {
        if (rom_window(i) != (unsigned)weights[i + 2] + weights[i] + weights[i + 3])
        {
            return 50 + i;
        }
    }

    // A wrapped ROM index sum is well defined too: 0xffff + 1 reads weights[0]
    if (rom_forward(0xffffu) != weights[0] || rom_forward(4) != weights[5])
    {
        return 70;
    }

    for (unsigned i = 0; i < 24; i++)
    {
        words[i] = (unsigned short)(0x1111u * (i + 1));
    }

    clear_words(words + 1, 19);

    for (unsigned i = 0; i < 24; i++)
    {
        if (words[i] != (i >= 1 && i < 20 ? 0u : (unsigned short)(0x1111u * (i + 1))))
        {
            return 80;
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
