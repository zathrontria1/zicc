#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

// An object step that slides along walls, as Dragon's obj_move() does: each axis is tried on its
// own, a blocked two-pixel step retries one pixel, and a still object returns before any frame work
typedef struct
{
    int x;
    int y;
} body_t;

unsigned char walls[64];
unsigned blocked_calls;
unsigned retry_calls;

// Defined after move(), so its compile can't see what they touch, as with a call into another file
__noinline int is_blocked(int x, int y, int flying);
__noinline int retry_one_pixel(int x, int y, int velocity, int vertical, int flying);

__noinline void move(body_t *o, int vel_x, int vel_y, int flying)
{
    int new_x = o->x + vel_x;
    int new_y = o->y;

    if (vel_x != 0 && is_blocked(new_x, new_y, flying))
    {
        new_x = o->x;

        if (vel_x == -32 || vel_x == 32)
        {
            new_x = retry_one_pixel(o->x, new_y, vel_x, 0, flying);
        }
    }

    new_y = o->y + vel_y;

    if (vel_y != 0 && is_blocked(new_x, new_y, flying))
    {
        new_y = o->y;

        if (vel_y == -32 || vel_y == 32)
        {
            new_y = retry_one_pixel(new_x, o->y, vel_y, 1, flying);
        }
    }

    o->x = new_x;
    o->y = new_y;
}

__noinline int is_blocked(int x, int y, int flying)
{
    unsigned cell = ((unsigned)x >> 4 & 7u) + (((unsigned)y >> 4 & 7u) << 3);

    blocked_calls++;
    return walls[cell] > (flying ? 1u : 0u);
}

__noinline int retry_one_pixel(int x, int y, int velocity, int vertical, int flying)
{
    int current = vertical ? y : x;
    int candidate = current + (velocity < 0 ? -16 : 16);

    retry_calls++;

    if (vertical)
    {
        return is_blocked(x, candidate, flying) ? current : candidate;
    }

    return is_blocked(candidate, y, flying) ? current : candidate;
}

// The same step written as plain checks, for comparison
static int blocked_at(int x, int y, int flying)
{
    unsigned cell = ((unsigned)x >> 4 & 7u) + (((unsigned)y >> 4 & 7u) << 3);

    return walls[cell] > (flying ? 1u : 0u);
}

static int reference_axis(int fixed, int from, int velocity, int vertical, int flying)
{
    int to = from + velocity;
    int half = from + (velocity < 0 ? -16 : 16);

    if (velocity == 0)
    {
        return from;
    }

    if (!(vertical ? blocked_at(fixed, to, flying) : blocked_at(to, fixed, flying)))
    {
        return to;
    }

    if (velocity != -32 && velocity != 32)
    {
        return from;
    }

    return (vertical ? blocked_at(fixed, half, flying) : blocked_at(half, fixed, flying)) ? from : half;
}

int main(void)
{
    static const int speeds[] = {0, 16, -16, 32, -32, 48, -5};
    unsigned seed = 7;
    unsigned k;
    unsigned a;
    unsigned b;
    body_t o;

    for (k = 0; k < 64; ++k)
    {
        seed = seed * 25173u + 13849u;
        walls[k] = (unsigned char)((seed >> 9) % 3u);
    }

    // A still object makes no calls at all
    o.x = 40;
    o.y = 40;
    move(&o, 0, 0, 0);

    if (o.x != 40 || o.y != 40 || blocked_calls != 0)
    {
        return 1;
    }

    for (k = 0; k < 24; ++k)
    {
        for (a = 0; a < sizeof speeds / sizeof speeds[0]; ++a)
        {
            for (b = 0; b < sizeof speeds / sizeof speeds[0]; ++b)
            {
                int flying = (int)(k & 1u);
                int start_x = 16 + (int)(k * 37u % 96u);
                int start_y = 16 + (int)(k * 53u % 96u);
                int want_x = reference_axis(start_y, start_x, speeds[a], 0, flying);
                int want_y = reference_axis(want_x, start_y, speeds[b], 1, flying);

                o.x = start_x;
                o.y = start_y;
                move(&o, speeds[a], speeds[b], flying);

                if (o.x != want_x || o.y != want_y)
                {
                    return 2;
                }
            }
        }
    }

    return retry_calls != 0 ? 0 : 3;
}
