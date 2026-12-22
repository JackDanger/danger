// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Results of 17 to 57 bytes, which Rattle gives back in registers up to 56.

#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// `call` has the result written just below a byte that has to stay.
#define CASE(size)                                                                              \
  typedef struct { uint8_t bytes[size]; } Bytes##size;                                          \
  typedef Bytes##size Make##size(uint8_t, int, int, int, int, int, uint64_t);                   \
                                                                                                \
  Bytes##size make_##size(uint8_t first, int a, int b, int c, int d, int e, uint64_t step) {    \
    Bytes##size it;                                                                             \
    for (int index = 0; index < size; index++) it.bytes[index] = first + index * step + e;      \
    return it;                                                                                  \
  }                                                                                             \
                                                                                                \
  _Bool call_##size(Make##size *make) {                                                         \
    struct { Bytes##size it; volatile uint8_t after; } place = {.after = 99};                   \
    place.it = make(3, 0, 0, 0, 0, 1, 5);                                                       \
    Bytes##size wanted = make_##size(3, 0, 0, 0, 0, 1, 5);                                      \
    return memcmp(&place.it, &wanted, size) == 0 && place.after == 99;                          \
  }                                                                                             \
                                                                                                \
  static void *run_##size(void *make) { return (void *)(uintptr_t)call_##size(make); }          \
  _Bool call_on_new_thread_##size(Make##size *make) { return on_new_thread(run_##size, make); }

// A call on a thread that C started borrows a stack, and gives it back on the way out.
static _Bool on_new_thread(void *run(void *), void *argument) {
  pthread_t thread;
  void *result;
  if (pthread_create(&thread, 0, run, argument) || pthread_join(thread, &result)) abort();
  return result != 0;
}

CASE(17)
CASE(21)
CASE(24)
CASE(33)
CASE(40)
CASE(49)
CASE(56)
CASE(57)

typedef struct { double a; float b, c; int64_t d; double e; } Mixed;

Mixed mixed(double by) { return (Mixed){by, 2 * by, 3 * by, -4, 5 * by}; }

double sum_mixed(Mixed make(double)) {
  Mixed it = make(1.5);
  return it.a + it.b + it.c + it.d + it.e;
}

Mixed exported(double by);

double sum_exported(void) { return sum_mixed(exported); }
