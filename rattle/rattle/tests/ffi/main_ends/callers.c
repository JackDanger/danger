// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <unistd.h>

static void *outlive(void *unused) {
    usleep(200000);
    return 0;
}

// The first thread ends, and the process lives until the other one does.
void end_this_thread(void) {
    pthread_t thread;
    pthread_create(&thread, 0, outlive, 0);
    pthread_exit(0);
}
