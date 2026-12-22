// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <signal.h>
#include <sys/time.h>

static volatile sig_atomic_t ticks;

static void on_tick(int number) {
  volatile char filler[4096];
  for (unsigned i = 0; i < sizeof filler; i++) filler[i] = (char)number;
  ticks++;
}

void start_timer(void) {
  struct sigaction action = {.sa_handler = on_tick};
  struct itimerval each_millisecond = {{0, 1000}, {0, 1000}};
  sigaction(SIGALRM, &action, 0);
  setitimer(ITIMER_REAL, &each_millisecond, 0);
}

int tick_count(void) { return ticks; }
