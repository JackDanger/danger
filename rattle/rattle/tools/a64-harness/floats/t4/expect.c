// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// The exit code that t4/main.rt must give, computed the same way in C (Rust's saturating `as`).
#include <math.h>
#include <stdint.h>
#include <stdio.h>

static double mix(double a, double b) { return a * b + 0.5 - b / 4.0; }
static double quot(volatile double a, volatile double b) { return a / b; }
static uint64_t to_u64(double a) { return isnan(a) || a <= 0 ? 0 : a >= 18446744073709551616.0 ? UINT64_MAX : (uint64_t)a; }
static uint8_t to_u8(double a) { return isnan(a) || a <= 0 ? 0 : a >= 256.0 ? 255 : (uint8_t)a; }

int main(void) {
  double z = mix(1.5, 2.25), nan = quot(0.0, 0.0), inf = quot(1.0, 0.0);
  uint64_t bits = 0;
  if (z == 3.3125) bits |= 1;
  if (z < 4.0) bits |= 2;
  if (!(nan < 1.0)) bits |= 4;
  if (!(nan <= nan)) bits |= 8;
  if (nan != nan) bits |= 16;
  if (!(nan == nan)) bits |= 32;
  if (z < inf) bits |= 64;
  if (quot(-1.0, inf) == 0.0) bits |= 128;
  uint64_t c = to_u64(z * 16.0);
  uint8_t s = to_u8(quot(510.0, 2.0));
  printf("%d\n", (int)((bits * 3 + c + s) % 256));
  return 0;
}
