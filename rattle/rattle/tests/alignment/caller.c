// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <stdint.h>

uint64_t call_on_new_thread(void *(*callback)(void *), void *argument) {
    pthread_t thread;
    void *result;
    if (pthread_create(&thread, NULL, callback, argument) || pthread_join(thread, &result)) return 1;
    return (uint64_t)result;
}
