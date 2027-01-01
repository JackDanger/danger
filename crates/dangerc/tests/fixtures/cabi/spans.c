/* A C host of spans.dg's freestanding object (tests/cabi.rs): it calls the slice and
   array-reference exports and checks the results and the in-place writes. */
#include "libspans.o.h"

#include <stdio.h>
#include <string.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s\n", __LINE__, #c); return 1; } } while (0)

int main(void) {
    CHECK(spans_W == 4);

    /* A read-only slice passes a pointer and a length. */
    const uint8_t xs[6] = {1, 2, 3, 4, 5, 6};
    CHECK(spans_fold(xs, 6) == 21 && spans_fold(xs, 0) == 0);

    /* A mutable slice: the writes reach the caller's items, the length it was given. */
    uint8_t ys[4] = {250, 251, 252, 4};
    CHECK(spans_bump(ys, 4, 6) == 3);
    CHECK(ys[0] == 0 && ys[1] == 1 && ys[2] == 2 && ys[3] == 10);

    /* A fixed block, rotated in place by a `&mut` array reference. */
    uint8_t block[spans_W] = {9, 8, 7, 6};
    CHECK(spans_turn(block) == 9);
    CHECK(block[0] == 8 && block[1] == 7 && block[2] == 6 && block[3] == 9);

    /* A read-only array reference, of the same items. */
    const uint8_t ro[spans_W] = {5, 0, 0, 0};
    CHECK(spans_lead(ro) == 5);

    printf("ok\n");
    return 0;
}
