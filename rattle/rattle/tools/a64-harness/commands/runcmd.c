// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// Runs A64 command and stream code from backend-a64 natively, in MAP_JIT memory, and checks it
// against memmove/memcpy/memset. A WORDS file holds one 32-bit word per line (hex). `ret` is
// appended. The code is called as an AAPCS64 function of (x0, x1, x2, x3, x4, x5, x6): the
// seventh argument is in x6, so all the registers the streams read are set by the call.
//
//   runcmd move  EITHER_WAY   sweep move_bytes: every count 0..MAX, every overlap both ways
//   runcmd fill  FILLING      sweep fill_bytes: every count 0..MAX, at 16 alignments
//   runcmd up    ALL_UP       sweep all_up (copy > 64 and the like): counts 0..MAX, apart
//   runcmd down  ALL_DOWN     sweep all_down with x0/x1 past the end, apart
//   runcmd dump  WORDS [xN=V]...   run once on the arena (see below) and print it in hex
//
// The arena is 4096 bytes at the fixed address ARENA, filled with byte i = (i*37+11) & 255
// before the run, so that code with absolute addresses (number words) can be tested and its effect
// computed by the caller.

#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define ARENA ((uintptr_t)0x300000000ull)
#define ARENA_BYTES 4096
#define MAX 100

typedef void (*code_fn)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static code_fn load(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(2); }
  static uint32_t words[65536];
  size_t n = 0;
  unsigned long w;
  while (n < 65535 && fscanf(f, "%lx", &w) == 1) words[n++] = (uint32_t)w;
  fclose(f);
  words[n++] = 0xd65f03c0;  // ret
  size_t bytes = (n * 4 + 16383) & ~(size_t)16383;
  void *mem = mmap(NULL, bytes, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT,
                   -1, 0);
  if (mem == MAP_FAILED) { perror("mmap MAP_JIT"); exit(2); }
  pthread_jit_write_protect_np(0);
  memcpy(mem, words, n * 4);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(mem, n * 4);
  return (code_fn)mem;
}

static uint64_t seed = 0x9E3779B97F4A7C15ull;
static uint8_t rnd(void) {
  seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
  return (uint8_t)(seed >> 24);
}

static void randomize(uint8_t *p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = rnd(); }

static int failures = 0, cases = 0;

static void check(const uint8_t *got, const uint8_t *want, size_t n, const char *what, long a,
                  long b, long c) {
  cases++;
  if (memcmp(got, want, n) == 0) return;
  failures++;
  if (failures <= 10) {
    size_t i = 0;
    while (got[i] == want[i]) i++;
    fprintf(stderr, "FAIL %s (%ld, %ld, %ld): first difference at byte %zu: got %02x, want %02x\n",
            what, a, b, c, i, got[i], want[i]);
  }
}

// 512-byte buffers; the interesting bytes start at 128, so writes outside the range are caught.
#define BUF 512
#define MID 128

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: runcmd move|fill|up|down|dump WORDS ...\n"); return 2; }
  const char *mode = argv[1];
  code_fn code = load(argv[2]);
  static uint8_t buf[BUF], want[BUF];

  if (!strcmp(mode, "move")) {
    for (long n = 0; n <= MAX; n++)
      for (long d = -(n + 17); d <= n + 17; d++)
        for (long a = 0; a < 2; a++) {  // two source alignments
          long from = MID + a, to = from + d;
          randomize(buf, BUF);
          memcpy(want, buf, BUF);
          memmove(want + to, want + from, (size_t)n);
          code((uint64_t)(buf + to), (uint64_t)(buf + from), (uint64_t)n, 0, 0, 0, rnd());
          check(buf, want, BUF, "move_bytes", n, d, a);
        }
  } else if (!strcmp(mode, "fill")) {
    for (long n = 0; n <= MAX; n++)
      for (long a = 0; a < 16; a++) {
        uint64_t v = 0;
        for (int k = 0; k < 8; k++) v = v << 8 | rnd();  // only the low byte may count
        randomize(buf, BUF);
        memcpy(want, buf, BUF);
        memset(want + MID + a, (int)(v & 0xff), (size_t)n);
        code((uint64_t)(buf + MID + a), 0, (uint64_t)n, 0, 0, 0, v);
        check(buf, want, BUF, "fill_bytes", n, a, (long)(v & 0xff));
      }
  } else if (!strcmp(mode, "up") || !strcmp(mode, "down")) {
    int down = !strcmp(mode, "down");
    for (long n = 0; n <= 3 * MAX; n++)
      for (long a = 0; a < 8; a++) {
        static uint8_t src[4 * MAX + 64], dst[4 * MAX + 64], dwant[4 * MAX + 64];
        randomize(src, sizeof src);
        randomize(dst, sizeof dst);
        memcpy(dwant, dst, sizeof dst);
        memcpy(dwant + 16 + a, src + 24, (size_t)n);
        uint64_t to = (uint64_t)(dst + 16 + a), from = (uint64_t)(src + 24);
        if (down) { to += (uint64_t)n; from += (uint64_t)n; }
        code(to, from, (uint64_t)n, 0, 0, 0, rnd());
        check(dst, dwant, sizeof dst, down ? "all_down" : "all_up", n, a, 0);
      }
  } else if (!strcmp(mode, "dump")) {
    uint8_t *arena = mmap((void *)ARENA, ARENA_BYTES, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    if (arena != (uint8_t *)ARENA) { perror("mmap arena"); return 2; }
    for (int i = 0; i < ARENA_BYTES; i++) arena[i] = (uint8_t)(i * 37 + 11);
    uint64_t x[7] = {0};
    for (int i = 3; i < argc; i++) {
      int r; unsigned long long v;
      if (sscanf(argv[i], "x%d=%lli", &r, &v) != 2 || r < 0 || r > 6) {
        fprintf(stderr, "bad register argument %s\n", argv[i]);
        return 2;
      }
      x[r] = v;
    }
    code(x[0], x[1], x[2], x[3], x[4], x[5], x[6]);
    for (int i = 0; i < ARENA_BYTES; i++) printf("%02x%s", arena[i], i % 32 == 31 ? "\n" : "");
    return 0;
  } else {
    fprintf(stderr, "unknown mode %s\n", mode);
    return 2;
  }
  printf("%s: %d cases, %d failures\n", mode, cases, failures);
  return failures != 0;
}
