/* steps.dg's object in a program with no libc and no C runtime: its own _start, and the four
   memory functions that the object may need (tests/cabi.rs). Exits 0 when every call agrees. */
#include "steps.o.h"

void *memcpy(void *d, const void *s, size_t n) { volatile char *a = d; const volatile char *b = s; while (n--) *a++ = *b++; return d; }
void *memmove(void *d, const void *s, size_t n) {
    volatile char *a = d; const volatile char *b = s;
    if (a < b) { while (n--) *a++ = *b++; } else { a += n; b += n; while (n--) *--a = *--b; }
    return d;
}
void *memset(void *d, int c, size_t n) { volatile char *a = d; while (n--) *a++ = (char)c; return d; }
int memcmp(const void *x, const void *y, size_t n) {
    const volatile unsigned char *a = x, *b = y;
    for (; n; n--, a++, b++) if (*a != *b) return *a < *b ? -1 : 1;
    return 0;
}
int bcmp(const void *x, const void *y, size_t n) { return memcmp(x, y, n); }

static int run(void) {
    uint64_t xs[steps_W] = {1, 2, 3}, scaled[steps_W];
    if (steps_add(40, 2) != 42) return 1;
    steps_scale(xs, 10, scaled);
    if (scaled[2] != 32) return 2;
    steps_State s = {0};
    s.cells[1].mode = steps_Mode_Busy;
    steps_State t = steps_step(s, 9);
    if (t.epoch != 1 || !t.open || t.cells[1].mode != steps_Mode_Done || t.cells[0].mode != steps_Mode_Busy || t.sum != 9) return 3;
    return 0;
}

__attribute__((noreturn)) static void leave(long code) {
#if defined(__aarch64__)
    register long x0 __asm__("x0") = code;
    register long x8 __asm__("x8") = 93;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__x86_64__)
    __asm__ volatile("syscall" : : "a"(60L), "D"(code) : "rcx", "r11", "memory");
#endif
    for (;;) {}
}

#if defined(__x86_64__)
__attribute__((force_align_arg_pointer))
#endif
void _start(void) { leave(run()); }
