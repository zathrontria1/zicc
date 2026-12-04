extern void f(unsigned *p, unsigned n, unsigned c);
extern void measure_start(void);
extern void measure_end(void);
unsigned values[128];
volatile unsigned length = 128, count = 6;

int main(void)
{
    unsigned trial, i;

    for (trial = 0; trial < 6; ++trial) {
        count = 6 + (trial & 1);

        for (i = 0; i < 128; ++i) {
            values[i] = 3;
        }

        measure_start();
        f(values, length, count);
        measure_end();

        for (i = 0; i < 128; ++i) {
            if (values[i] != (count == 6 ? 192 : 384)) {
                return 1;
            }
        }
    }

    return 0;
}