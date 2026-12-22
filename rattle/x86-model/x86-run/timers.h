// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The guest's timers belong to the runner.
#include <signal.h>

// Makes the call if it is about timers. An error is negative.
int keep_time(long number, const long *args, long *result);

// Turns the signal of a timer into the one the guest asked for. The last word of the 128 bytes
// is the number of the guest's thread, or zero.
int describe_timer(siginfo_t *found);

// A signal numbered zero for the timer that was just set or deleted, if any.
int withdrawn_timer(siginfo_t *found);

// The guest took a signal with this count.
void note_overrun(unsigned timer, int count);
