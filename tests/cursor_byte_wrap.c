const unsigned char rom[256] = {3, 7};
unsigned char ram[256];
volatile unsigned char start = 254;
volatile unsigned short word_start = 65534U;

static int check(unsigned char index)
{
    unsigned int i;
    unsigned int sum = 0;

    for (i = 0; i < 4; ++i) {
        sum = sum * 4 + rom[index] + ram[index];
        ++index;
    }

    if (sum != 137 || index != 2) {
        return 1;
    }

    for (i = 0; i < 4; ++i) {
        --index;
        sum += ram[index];
    }

    return sum != 156 || index != 254;
}

static int check_word(unsigned short index)
{
    unsigned int i;
    unsigned int sum = 0;

    for (i = 0; i < 4; ++i) {
        if (index < 2) {
            sum = sum * 4 + rom[index];
        }

        ++index;
    }

    return sum != 19 || index != 2;
}

int main(void)
{
    ram[0] = 2;
    ram[1] = 14;
    ram[254] = 1;
    ram[255] = 2;
    return check(start) || check_word(word_start);
}
