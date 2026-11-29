#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdbool.h>
#include <stdint.h>

// A mover like Dragon's func_player_move(): vel_y != 0 steers a branch and is also part of
// the result, so it should be tested again instead of kept as a stored flag
uint16_t keys;
int moved_y;

typedef struct
{
    int x;
    int y;
} obj_t;

__noinline void move(obj_t *o, int vx, int vy)
{
    o->x += vx;
    o->y += vy / 2;
    moved_y = vy;
}

__noinline int round_v(int x, int y, int r, int vx)
{
    return x + y + r + vx;
}

__noinline bool step(obj_t *o, bool running)
{
    int vel_x = 0;
    int vel_y = 0;
    int speed = running ? 32 : 16;

    if (keys & 0x200)
    {
        vel_x = -speed;
    }
    else if (keys & 0x100)
    {
        vel_x = speed;
    }

    if (keys & 0x800)
    {
        vel_y = -speed;
    }
    else if (keys & 0x400)
    {
        vel_y = speed;
    }

    int old_y = o->y;

    move(o, vel_x, vel_y);

    if (vel_y != 0 && o->y != old_y + vel_y)
    {
        int r = old_y + vel_y - o->y;
        int ax = round_v(o->x, o->y, r, vel_x);

        if (ax != o->x)
        {
            o->x = ax;
            o->y += r;
        }
    }

    return vel_x != 0 || vel_y != 0;
}

// A busy scan like Dragon's video_boss_prepare(): twelve fixed slots of one table are
// checked two at a time, so the pairs need no entry check and no single step left over
typedef struct
{
    uint16_t address;
    uint8_t bank;
    uint8_t active;
} slot_t;

slot_t frames[16];
uint16_t loaded;

__noinline void prepare(void)
{
    for (unsigned i = 1; i < 13; i++)
    {
        if (frames[i].active)
        {
            return;
        }
    }

    loaded++;
}

// A pacing counter like Dragon's map_update_water_anim(): the wrapped value steps from the
// new sum, not from the old value kept alive in a register
uint16_t accum;
uint16_t length;

__noinline void tick(void)
{
    unsigned count = 5;

    accum += 11;

    if (accum >= 15)
    {
        accum -= 15;
        count++;
    }

    length = count << 5;
}

// A sprite placement like Dragon's func_player_finish(): left = x - cam - 16 is shared with a
// later block that adds the 16 back, which should simply reuse x - cam
int seen_left;
int seen_mid;

__noinline void place(int x, int cam, bool wide)
{
    int mid = x - cam;
    int left = mid - 16;

    seen_left = left;

    if (wide)
    {
        seen_mid = left + 16;
    }
}

int main(void)
{
    obj_t o = {100, 200};

    keys = 0;

    if (step(&o, false) || o.x != 100 || o.y != 200)
    {
        return 1;
    }

    keys = 0x200;

    if (!step(&o, true) || o.x != 68 || o.y != 200)
    {
        return 2;
    }

    // Moving down only goes half way, so the vertical rounding moves x
    keys = 0x400;

    if (!step(&o, false) || moved_y != 16 || o.x != 68 + 208 + 8 || o.y != 216)
    {
        return 3;
    }

    loaded = 0;
    prepare();

    if (loaded != 1)
    {
        return 4;
    }

    frames[12].active = 1;
    prepare();
    frames[12].active = 0;
    frames[1].active = 1;
    prepare();

    if (loaded != 1)
    {
        return 5;
    }

    frames[1].active = 0;
    frames[13].active = 1;
    prepare();

    if (loaded != 2)
    {
        return 6;
    }

    accum = 0;

    for (unsigned n = 0; n < 15; ++n)
    {
        unsigned before = accum + 11;

        tick();

        if (accum != (before >= 15 ? before - 15 : before) || length != (before >= 15 ? 192 : 160))
        {
            return 7;
        }
    }

    place(300, 40, true);

    if (seen_left != 244 || seen_mid != 260)
    {
        return 8;
    }

    return 0;
}
