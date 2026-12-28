// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// calls IMAGE: runs CallsTest.antt's image in MAP_JIT memory and checks its calls. See run.sh.
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct regs {
  uint64_t x[9], x27, stack[3], sp_top;                                     // 0..104
  uint64_t out_x0, out_x6, sp_after, sp_before, x29_before, x29_after, x23; // 112..160
};
_Static_assert(__builtin_offsetof(struct regs, x23) == 160, "layout");
extern void rattle_enter(void *fn, struct regs *r);

enum { OVERFLOW = 0, CALLEE = 64, STUB = 4096, CALLER = 8192, BIG = 12288 };
static uint8_t *base;
static int failures, cases;

static void check(const char *name, int ok) {
  cases++;
  if (!ok) failures++;
  printf("%s %s\n", ok ? "PASS" : "FAIL", name);
}

// Runs fn and checks what every call must keep.
static void run(const char *name, unsigned at, struct regs *r) {
  r->out_x0 = r->out_x6 = 0xdeadbeef;
  rattle_enter(base + at, r);
  char what[200];
  snprintf(what, sizeof what, "%s: sp, x29 and x23 come back", name);
  check(what, r->sp_after == r->sp_before && r->x29_after == r->x29_before && r->x23 == 0x2323);
}

static uint64_t caller_r0(void) {
  uint64_t a8 = (1ull << 40) + 9;
  return 1000 + 3 * 3 + 4 * 4 + 5 * 5 + 6 * 6 + 7 * 1000 + 8 * 8 + 9 * a8;
}

// The caller's result, and x6, when nothing overflowed.
static int caller_ok(const struct regs *r, const uint64_t *res) {
  uint64_t a8 = (1ull << 40) + 9;
  return res[0] == caller_r0() && res[1] == a8 - 1000 && res[2] == 7 && r->out_x6 == a8;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: calls IMAGE\n"); return 2; }
  FILE *f = fopen(argv[1], "rb");
  if (!f) { perror(argv[1]); return 2; }
  static uint8_t bytes[1 << 20];
  size_t n = fread(bytes, 1, sizeof bytes, f);
  fclose(f);
  size_t map = (n + 16383) & ~(size_t)16383;
  base = mmap(NULL, map, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
  if (base == MAP_FAILED) { perror("mmap MAP_JIT"); return 2; }
  pthread_jit_write_protect_np(0);
  memcpy(base, bytes, n);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(base, n);
  printf("image %zu bytes at %p\n", n, (void *)base);

  // A stack of 64 MiB for the big frame and the overflow cases.
  size_t stack_bytes = 64u << 20;
  uint8_t *stack = mmap(NULL, stack_bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (stack == MAP_FAILED) { perror("mmap stack"); return 2; }
  uint64_t top = (uint64_t)(stack + stack_bytes), low = (uint64_t)stack + 65536;

  // 1. The function of 9 arguments, called from here.
  {
    uint64_t cell = 0x1234, res[3] = {0, 0, 0};
    struct regs r = {.x = {11, (uint64_t)&cell, 22, 33, 44, 55, 0, 0, (uint64_t)res},
                     .x27 = 0, .stack = {66, 77, 88}};
    run("9 arguments", CALLEE, &r);
    uint64_t want = 11 + 3 * 22 + 4 * 33 + 5 * 44 + 6 * 55 + 7 * 66 + 8 * 77 + 9 * 88;
    printf("  r0=%llu r1=%llu r2=0x%llx x6=%llu\n", (unsigned long long)res[0],
           (unsigned long long)res[1], (unsigned long long)res[2], (unsigned long long)r.out_x6);
    check("9 arguments: r0 = a0 + 3a2 + ... + 9a8", res[0] == want);
    check("9 arguments: r1 = a8 - a0 (stack argument 8 minus x0)", res[1] == 88 - 11);
    check("9 arguments: r2 = *a1", res[2] == 0x1234);
    check("9 arguments: x6 = a8", r.out_x6 == 88);
  }
  // 2. A stub goes to Overflow.
  {
    struct regs r = {.x27 = 0};
    run("stub", STUB, &r);
    check("stub: reaches Overflow (x0 = x6 = 0x77)", r.out_x0 == 0x77 && r.out_x6 == 0x77);
  }
  // 3. The caller, on this thread's stack: a call with 9 arguments and a 24-byte result.
  {
    uint64_t res[3] = {1, 1, 1};
    struct regs r = {.x = {0, 0, 0, 0, 0, 0, 0, 0, (uint64_t)res}, .x27 = 0};
    run("caller", CALLER, &r);
    printf("  r0=%llu r1=%llu r2=%llu x6=%llu\n", (unsigned long long)res[0],
           (unsigned long long)res[1], (unsigned long long)res[2], (unsigned long long)r.out_x6);
    check("caller: struct result and x6 through the nested call", caller_ok(&r, res));
  }
  // 4. The caller with a frame of 2^25 bytes, on the big stack.
  {
    uint64_t res[3] = {1, 1, 1};
    struct regs r = {.x = {0, 0, 0, 0, 0, 0, 0, 0, (uint64_t)res}, .x27 = low, .sp_top = top};
    run("big frame", BIG, &r);
    check("big frame: struct result and x6", caller_ok(&r, res));
  }
  // 5. The stack check. At entry sp = top - 32; the caller's frame takes 160 + 16 bytes, so its
  // lowest sp is top - 208, and its callee's is top - 208 - 160. Outcome 0: all passes. 1: the
  // caller overflows, so nothing is written. 2: the callee overflows, so x6 = 0x77 comes back
  // through the caller, which still copies its result.
  {
    struct { const char *name; unsigned at; uint64_t x27; int outcome; } c[] = {
      {"check: caller, x27 = its lowest sp (it passes, its callee overflows)", CALLER, top - 208, 2},
      {"check: caller, x27 = lowest sp + 1 (overflows)", CALLER, top - 207, 1},
      {"check: callee, x27 = its lowest sp (passes)", CALLER, top - 368, 0},
      {"check: callee, x27 = its lowest sp + 1 (overflows in the callee)", CALLER, top - 367, 2},
      {"check: big frame, x27 just above its lowest sp (overflows)", BIG,
       top - 32 - ((1u << 25) + 16) + 1, 1},
      {"check: big frame, x27 = its lowest sp - 160 (callee overflows)", BIG,
       top - 32 - ((1u << 25) + 16) - 159, 2},
    };
    for (unsigned i = 0; i < sizeof c / sizeof c[0]; i++) {
      uint64_t res[3] = {0xaa, 0xaa, 0xaa};
      struct regs r = {.x = {0, 0, 0, 0, 0, 0, 0, 0, (uint64_t)res}, .x27 = c[i].x27, .sp_top = top};
      run(c[i].name, c[i].at, &r);
      int ok = c[i].outcome == 0   ? caller_ok(&r, res)
               : c[i].outcome == 1 ? r.out_x0 == 0x77 && r.out_x6 == 0x77 && res[0] == 0xaa &&
                                         res[1] == 0xaa && res[2] == 0xaa
                                   : r.out_x6 == 0x77 && res[0] != 0xaa;
      check(c[i].name, ok);
    }
  }
  printf("%d of %d checks passed\n", cases - failures, cases);
  return failures != 0;
}
