#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __far
#endif

#include <stdint.h>

// A saturating add like Dragon's frame_pending_add(): the sum is below an addend after a carry
uint16_t pending;

__noinline void pending_add(uint16_t n)
{
    uint16_t sum = pending + n;

    if (sum < n) {
        sum = 0xffffu;
    }

    pending = sum;
}

// A guarded release like enemy_ground_release_cell(): $FFFF means no cell
#define NO_CELL 0xffffu

uint16_t cells[8];
uint8_t taken[32];

__noinline void release_cell(unsigned i)
{
    unsigned cell = cells[i];

    if (cell != NO_CELL) {
        taken[cell]--;
    }
}

// A fixed table reset like video_boss_reset(): the pointer steps by 6 onto an exact end
struct sprite {
    uint16_t tile;
    uint16_t pad;
    uint16_t pose;
};

struct sprite sprites[21];

__noinline void reset_sprites(void)
{
    for (unsigned i = 0; i < 21; ++i) {
        sprites[i].tile = 0xe000u;
        sprites[i].pose = 0;
    }
}

// Spawns like enemy_ground_spawn() and bat_spawn(): a far spawn record is read twice
struct spawn {
    int16_t x;
    int16_t y;
};

struct object {
    int16_t x;
    int16_t y;
    uint16_t speed;
    uint16_t clip;
    uint8_t pad[6];
    uint16_t index;
    uint8_t more[10];
    uint8_t kind;
    uint8_t hp;
};

int16_t home_x[8];
int16_t home_y[8];

__noinline void place(struct object *o, const struct spawn * __far s)
{
    o->x = s->x;
    o->y = s->y;
    o->speed = 6;
    o->hp = 1;
}

__noinline void place_home(struct object *o, const struct spawn * __far s)
{
    unsigned i = o->index;

    o->x = s->x;
    o->y = s->y;
    o->speed = 6;
    o->hp = 1;
    home_x[i] = s->x;
    home_y[i] = s->y;
}

__noinline void spawn_slime(struct object *o, const struct spawn * __far s)
{
    place(o, s);
    o->kind = 4;
    o->clip = 4;
}

// A ready table lookup like pathfinding_steps(): a byte is tested and then used as a word
uint8_t *ready;

__noinline int steps_left(unsigned i)
{
    unsigned n;

    if (!ready) {
        return -1;
    }

    n = ready[i];

    if (n < 2) {
        return -1;
    }

    return (int)n - 2;
}

// A bounded counter like enemy_projectile_spawn(): the old count picks the slot
struct shot {
    int16_t x;
    int16_t y;
    int16_t dx;
    int16_t dy;
};

struct shot shots[12];
uint16_t shot_count;

__noinline void add_shot(int16_t x, int16_t y)
{
    struct shot *s;

    if (shot_count >= 12) {
        return;
    }

    s = &shots[shot_count++];
    s->x = x;
    s->y = y;
}

// A dirty range commit like interface_commit(): the rare dirty arm is much larger
uint16_t dirty_start = 0x380;
uint16_t dirty_end;
uint16_t upload[3];
uint8_t upload_on;
uint16_t commits;

__noinline void after_commit(void)
{
    ++commits;
}

__noinline void commit(void)
{
    if (dirty_start < dirty_end) {
        upload[0] = 0x5c00u + dirty_start;
        upload[1] = dirty_start * 2u;
        upload[2] = (dirty_end - dirty_start) * 2u;
        upload_on = 1;
        dirty_start = 0x380;
        dirty_end = 0;
    } else {
        upload_on = 0;
    }

    after_commit();
}

// A rounding probe like func_player_round_vertical(): both register arguments go to the frame
static const int16_t round_offsets[16] = {0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0};
uint8_t solid[64];
uint16_t row_start[16];
unsigned probes;

__noinline int blocked(int x, int y, int fall)
{
    probes += 1u + (unsigned)fall;
    return solid[((unsigned)x >> 4 & 7u) + ((unsigned)y >> 4 & 7u) * 8u] != 0;
}

__noinline int round_vertical(int x, int y, int velocity, int other)
{
    int candidate = y + velocity;
    unsigned edge = ((uint16_t)(x - 0x70) >> 4) & 15u;
    int offset;

    if (other != 0) {
        if (!blocked(x + 16, candidate, 0) && !blocked(x + 16, y, 0)) {
            return x + 16;
        }

        offset = 1;
    } else {
        offset = round_offsets[edge];

        if (offset != 0) {
            unsigned column = (uint16_t)(x + offset) >> 8;
            int top = velocity < 0 ? candidate : y;
            int bottom = velocity < 0 ? y : candidate;

            if (solid[column + row_start[(uint16_t)top >> 8 & 15u]] == 0 &&
                solid[column + row_start[(uint16_t)bottom >> 8 & 15u]] == 0) {
                return x + offset;
            }
        }

        return x;
    }

    if (!blocked(x + offset, candidate, 0) && !blocked(x + offset, y, 0)) {
        return x + offset;
    }

    return x;
}

// Both register arguments stay live across calls in a frame built with pushes
__noinline int keep_args(int x, int y, int velocity, int other)
{
    int a = x + velocity;
    int b = y - other;
    int r = blocked(a, b, 0);

    r += blocked(b, a, 0);
    return r + x + y + a + b;
}

// Text cells like interface_draw_count4(): each digit gets its palette bits while still in A
uint16_t text[4];

__noinline void split_digits(unsigned value, uint8_t *digits)
{
    digits[0] = (uint8_t)(value / 1000u);
    digits[1] = (uint8_t)(value / 100u % 10u);
    digits[2] = (uint8_t)(value / 10u % 10u);
    digits[3] = (uint8_t)(value % 10u);
}

__noinline void draw_digits(unsigned at, unsigned value)
{
    uint16_t *cell = &text[at];
    uint8_t digits[4];

    split_digits(value, digits);
    cell[0] = ('0' + digits[0]) | 0x2000u;
    cell[1] = ('0' + digits[1]) | 0x2000u;
    cell[2] = ('0' + digits[2]) | 0x2000u;
    cell[3] = ('0' + digits[3]) | 0x2000u;
}

// A move like obj_move(): both new coordinates live in the frame across the probes and are
// stored just before the frame goes away
__noinline void move_object(struct object *o, int16_t vx, int16_t vy)
{
    int16_t nx = o->x + vx;
    int16_t ny;

    if (vx != 0 && blocked(nx, o->y, 0)) {
        nx = o->x;
    }

    ny = o->y + vy;

    if (vy != 0 && blocked(nx, ny, 0)) {
        ny = o->y;
    }

    o->x = nx;
    o->y = ny;
}

struct packed_sprite {
    uint16_t xy;
    uint16_t attr;
    uint16_t high;
};

__noinline void set_guarded_sprite(struct packed_sprite *sprite, int16_t x, int16_t y, uint16_t attr)
{
    if ((uint16_t)(x + 31) < 287 && (uint16_t)(y + 32) < 256) {
        sprite->xy = ((uint16_t)x & 255u) | ((uint16_t)y << 8);
        sprite->attr = attr;
        sprite->high = (((uint16_t)x >> 2) & 64u) | 128u;
    } else {
        sprite->xy = 0xe000u;
        sprite->high = 0;
    }
}

struct bounds_point {
    uint16_t x;
    uint16_t y;
};

static struct bounds_point bounds_points[5];
static struct bounds_point *bounds_end;
static uint16_t point_bounds[4];

__noinline void record_point_bounds(void)
{
    struct bounds_point *point = bounds_points;
    struct bounds_point *end = bounds_end;
    uint16_t min_x, max_x, min_y, max_y;

    if (point == end) {
        return;
    }

    min_x = max_x = point->x;
    min_y = max_y = point->y;

    while (++point != end) {
        uint16_t x = point->x;
        uint16_t y = point->y;

        if (x < min_x) {
            min_x = x;
        }

        if (x > max_x) {
            max_x = x;
        }

        if (y < min_y) {
            min_y = y;
        }

        if (y > max_y) {
            max_y = y;
        }
    }

    point_bounds[0] = min_x;
    point_bounds[1] = min_y;
    point_bounds[2] = max_x - min_x;
    point_bounds[3] = max_y - min_y;
}

static struct packed_sprite packed;

static int check_sprite_guards(void)
{
    set_guarded_sprite(&packed, -31, -32, 0x1234u);

    if (packed.xy != 0xe0e1u || packed.attr != 0x1234u || packed.high != 0xc0u) {
        return 1;
    }

    set_guarded_sprite(&packed, 255, 223, 0x5678u);

    if (packed.xy != 0xdfffu || packed.attr != 0x5678u || packed.high != 0x80u) {
        return 1;
    }

    set_guarded_sprite(&packed, -32, 16, 0xffffu);

    if (packed.xy != 0xe000u || packed.attr != 0x5678u || packed.high != 0) {
        return 1;
    }

    set_guarded_sprite(&packed, 0, -33, 0xffffu);

    if (packed.xy != 0xe000u || packed.attr != 0x5678u || packed.high != 0) {
        return 1;
    }

    set_guarded_sprite(&packed, 15, 224, 0xffffu);
    return packed.xy != 0xe000u || packed.attr != 0x5678u || packed.high != 0;
}

static int check_point_bounds(void)
{
    point_bounds[0] = 30;
    bounds_end = bounds_points;
    record_point_bounds();

    if (point_bounds[0] != 30) {
        return 1;
    }

    bounds_points[0].x = 2;
    bounds_points[0].y = 300;
    bounds_points[1].x = 2;
    bounds_points[1].y = 300;
    bounds_end = bounds_points + 2;
    record_point_bounds();

    if (point_bounds[0] != 2 || point_bounds[1] != 300 || point_bounds[2] != 0 || point_bounds[3] != 0) {
        return 1;
    }

    bounds_points[2].x = 65535u;
    bounds_points[2].y = 25;
    bounds_points[3].x = 0;
    bounds_points[3].y = 65535u;
    bounds_points[4].x = 2;
    bounds_points[4].y = 300;
    bounds_end = bounds_points + 5;
    record_point_bounds();
    return point_bounds[0] != 0 || point_bounds[1] != 25 ||
           point_bounds[2] != 65535u || point_bounds[3] != 65510u;
}

int main(void)
{
    uint8_t marks[4] = {0, 3, 1, 2};
    struct object o = {0};
    struct spawn at = {120, -40};

    pending = 0xfff0u;
    pending_add(0x0f);

    if (pending != 0xffffu) {
        return 1;
    }

    pending = 0xfff0u;
    pending_add(0x10);

    if (pending != 0xffffu) {
        return 2;
    }

    pending = 5;
    pending_add(7);

    if (pending != 12) {
        return 3;
    }

    cells[2] = 9;
    cells[3] = NO_CELL;
    taken[9] = 2;
    release_cell(2);
    release_cell(3);

    if (taken[9] != 1 || taken[31] != 0) {
        return 4;
    }

    sprites[20].pad = 7;
    reset_sprites();

    for (unsigned i = 0; i < 21; ++i) {
        if (sprites[i].tile != 0xe000u || sprites[i].pose != 0) {
            return 5;
        }
    }

    if (sprites[20].pad != 7) {
        return 6;
    }

    o.index = 3;
    place_home(&o, &at);

    if (o.x != 120 || o.y != -40 || o.speed != 6 || o.hp != 1 || home_x[3] != 120 || home_y[3] != -40) {
        return 7;
    }

    spawn_slime(&o, &at);

    if (o.kind != 4 || o.clip != 4 || o.x != 120) {
        return 8;
    }

    if (steps_left(0) != -1) {
        return 9;
    }

    ready = marks;

    if (steps_left(0) != -1 || steps_left(2) != -1 || steps_left(1) != 1 || steps_left(3) != 0) {
        return 10;
    }

    shot_count = 10;
    add_shot(1, 2);
    add_shot(3, 4);
    add_shot(5, 6);

    if (shot_count != 12 || shots[10].x != 1 || shots[11].y != 4) {
        return 11;
    }

    commit();
    dirty_start = 4;
    dirty_end = 9;
    commit();

    if (commits != 2 || upload_on != 1 || upload[0] != 0x5c04u || upload[1] != 8 || upload[2] != 10 ||
        dirty_start != 0x380 || dirty_end != 0) {
        return 12;
    }

    commit();

    if (upload_on != 0) {
        return 13;
    }

    solid[0] = 0;
    row_start[0] = 0;

    if (round_vertical(0x70, 0, 4, 0) != 0x70 || round_vertical(0x100, 0, -4, 0) != 0x102 ||
        round_vertical(0x80, 16, 4, 2) != 0x90) {
        return 14;
    }

    solid[9] = 1;

    if (round_vertical(0x80, 16, 4, 2) != 0x81 || probes != 5) {
        return 15;
    }

    if (keep_args(1, 2, 3, 4) != 5 || probes != 7) {
        return 16;
    }

    solid[9] = 0;
    o.x = 0x80;
    o.y = 0x10;
    move_object(&o, 0x10, 0x20);

    if (o.x != 0x90 || o.y != 0x30) {
        return 18;
    }

    solid[9] = 1;
    o.x = 0x80;
    o.y = 0x10;
    move_object(&o, 0x10, 0);

    if (o.x != 0x80 || o.y != 0x10) {
        return 19;
    }

    draw_digits(0, 4071);

    if (text[0] != 0x2034u || text[1] != 0x2030u || text[2] != 0x2037u || text[3] != 0x2031u) {
        return 17;
    }

    if (check_sprite_guards()) {
        return 20;
    }

    if (check_point_bounds()) {
        return 21;
    }

    return 0;
}
