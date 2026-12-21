// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

typedef struct { uint8_t bytes[2200000000]; } Large;

// `after` lies above `it` on the stack.
uint64_t ends(int a, int b, int c, int d, int e, int f, Large it, uint64_t after) {
  return it.bytes[0] + it.bytes[sizeof it - 1] + after;
}

Large with_ends(uint8_t first, uint8_t last) {
  static Large it;
  it.bytes[0] = first;
  it.bytes[sizeof it - 1] = last;
  return it;
}
