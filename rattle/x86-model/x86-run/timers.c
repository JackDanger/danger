// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Keeps the guest's timers as timers of the runner.
#define _GNU_SOURCE
#include "timers.h"
#include "confine.h"
#include <errno.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

// Linux numbers the timers of a process in order.
static struct timer {
  int signal, thread, overrun;
} *timers;
static unsigned count;
static int withdrawn = -1;

// Every timer sends the runner a signal that is harmless to it.
static long create(int clock, const struct sigevent *given, int *answer) {
  struct timer asked = {SIGALRM, 0, 0};
  struct sigevent event = given ? *given : (struct sigevent){0};
  unsigned id;
  if (answer == NULL) return -EFAULT;
  if (clock == CLOCK_REALTIME_ALARM || clock == CLOCK_BOOTTIME_ALARM) return -EPERM;
  if (event.sigev_signo > 0 && event.sigev_signo <= 64) {
    asked.signal = event.sigev_signo;
    if (event.sigev_notify == SIGEV_THREAD_ID) asked.thread = event._sigev_un._tid;
    if (asked.thread > 0) event.sigev_notify = SIGEV_SIGNAL;
    event.sigev_signo = SIGSTKFLT;
  }
  if (clock < 0) clock |= ~7;  // it names a process or thread, taken to be the caller
  if (syscall(SYS_timer_create, clock, given ? &event : NULL, &id) != 0) return -errno;
  if (count <= id) timers = realloc(timers, (count = id + 1) * sizeof *timers);
  must(timers != NULL, "realloc");
  timers[*answer = id] = asked;
  return 0;
}

int keep_time(long number, const long *a, long *result) {
  switch (number) {
  case BECOME:
    for (unsigned id = 0; id < count; id++) syscall(SYS_timer_delete, id), timers[id].signal = 0;
    return 0;
  case SYS_timer_create:
    *result = create(a[0], (struct sigevent *)a[1], (int *)a[2]);
    return 1;
  case SYS_timer_getoverrun:
    *result = perform(number, a) < 0 ? -EINVAL : timers[a[0]].overrun;
    return 1;
  case SYS_timer_settime:
  case SYS_timer_delete:
    if ((*result = perform(number, a)) == 0) timers[withdrawn = a[0]].overrun = 0;
    return 1;
  case SYS_timer_gettime:
  case SYS_alarm:
  case SYS_getitimer:
  case SYS_setitimer:
    *result = perform(number, a);
    return 1;
  default: return 0;
  }
}

int describe_timer(siginfo_t *found) {
  if ((unsigned)found->si_timerid >= count) return 0;
  found->si_signo = timers[found->si_timerid].signal;
  ((long *)found)[15] = timers[found->si_timerid].thread;
  return found->si_signo != 0;  // not for the next program
}

int withdrawn_timer(siginfo_t *found) {
  if (withdrawn < 0) return 0;
  *found = (siginfo_t){.si_code = SI_TIMER};
  found->si_timerid = withdrawn;
  withdrawn = -1;
  return 1;
}

void note_overrun(unsigned timer, int overrun) {
  if (timer < count) timers[timer].overrun = overrun;
}
