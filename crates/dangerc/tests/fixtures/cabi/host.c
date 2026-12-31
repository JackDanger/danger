/* A C host of steps.dg's freestanding object (tests/cabi.rs). With no argument it checks the
   results and exits 0; with `overflow`, `index` or `enum` it makes a call that must trap. */
#include "libsteps.a.h"

#include <stdio.h>
#include <string.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s\n", __LINE__, #c); return 1; } } while (0)

int main(int argc, char **argv) {
    uint64_t xs[steps_W] = {1, 2, 3};
    if (argc > 1 && strcmp(argv[1], "overflow") == 0) return (int)steps_add(UINT64_MAX, 1);
    if (argc > 1 && strcmp(argv[1], "index") == 0) return (int)steps_at(xs, steps_W);
    if (argc > 1 && strcmp(argv[1], "enum") == 0) return (int)steps_next((steps_Mode)7);

    CHECK(steps_W == 3 && steps_FLOOR == -7 && steps_LIMIT == 100);
    CHECK(steps_add(2, 3) == 5);
    CHECK(steps_mix(2, 5) == (62 ^ 5));
    uint64_t scaled[steps_W];
    steps_scale(xs, 10, scaled);
    uint64_t k = steps_doubled ? 20 : 10;
    CHECK(scaled[0] == 1 * k + 0 && scaled[1] == 2 * k + 1 && scaled[2] == 3 * k + 2);
    CHECK(steps_next(steps_Mode_Idle) == steps_Mode_Busy && steps_next(steps_Mode_Busy) == steps_Mode_Done);
    CHECK(steps_at(xs, 2) == 3);
    steps_Mode ms[2] = {steps_Mode_Done, steps_Mode_Busy};
    CHECK(steps_modes(ms) == 21);
    uint8_t bytes[4] = {1, 2, 3, 4}, shifted[4];
    steps_shift(bytes, shifted);
    CHECK(shifted[0] == 2 && shifted[3] == 1);
    CHECK(steps_head_pack(7, 300) == (7 | (300u << 8)) && steps_head_count(steps_head_pack(7, 300)) == 300);

    steps_State s;
    memset(&s, 0, sizeof s);
    s.epoch = 41;
    s.open = false;
    for (int i = 0; i < (int)steps_W; i++) { s.cells[i].mode = (steps_Mode)(i % 3); s.cells[i].hits = (uint32_t)(10 * i); }
    s.sum = -5;
    steps_State t = steps_step(s, -4);
    CHECK(t.epoch == 42 && t.open);
    CHECK(t.cells[0].mode == steps_Mode_Busy && t.cells[1].mode == steps_Mode_Done && t.cells[2].mode == steps_Mode_Done);
    CHECK(t.cells[2].hits == 21);
    CHECK(t.sum == steps_FLOOR);
    t = steps_step(t, 3);
    CHECK(t.sum == -4 && t.epoch == 43 && !t.open);
    printf("ok\n");
    return 0;
}
