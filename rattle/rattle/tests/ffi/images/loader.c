// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Loads a shared object, and lets go of it while a thread that called it is still alive.

#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>

static void *library;

static void *call_and_close(void *unused) {
    uint64_t (*sum_of_squares)(uint64_t) = dlsym(library, "sum_of_squares");
    uintptr_t is_wrong = !sum_of_squares || sum_of_squares(10) != 385;
    dlclose(library);
    return (void *)is_wrong;
}

int main(int count, char **words) {
    pthread_t thread;
    void *is_wrong;
    library = dlopen(words[1], RTLD_NOW);
    if (!library || pthread_create(&thread, 0, call_and_close, 0)) return 1;
    return pthread_join(thread, &is_wrong) || is_wrong ? 2 : 0;
}
