// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>

size_t name_length(size_t index);
uint64_t triangle(uint64_t count);
uint64_t root_on_a_thread(uint64_t value);
size_t argument_count(void);

static size_t early_length;

__attribute__((constructor)) static void before_main(void) { early_length = name_length(2); }

static void *count_mistakes(void *unused) {
    uintptr_t mistakes = 0;
    for (uint64_t count = 0; count < 500; count++) mistakes += triangle(count) != count * (count + 1) / 2;
    return (void *)mistakes;
}

int main(void) {
    if (early_length != 5 || root_on_a_thread(49) != 10 || argument_count() != 0) return 1;
    if (signal(SIGPIPE, SIG_DFL) != SIG_DFL) return 2;

    pthread_t threads[8];
    for (int index = 0; index < 8; index++) {
        if (pthread_create(&threads[index], NULL, count_mistakes, NULL)) return 3;
    }
    for (int index = 0; index < 8; index++) {
        void *mistakes;
        if (pthread_join(threads[index], &mistakes) || mistakes) return 4;
    }
    return 0;
}
