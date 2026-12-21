// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

struct Wide {
    uint64_t a;
    double b;
    uint64_t c;
};

struct Wide reversed(struct Wide it) { return (struct Wide){it.c, it.b, it.a}; }

uint64_t address_of(const void *it) { return (uint64_t)it; }

static pthread_t adder;
static atomic_bool is_done;
static atomic_ulong added;

static void *add(void *count) {
    for (; !is_done; added++) {
        atomic_fetch_add((atomic_ulong *)count, 1);
    }
    return 0;
}

void start_adding(atomic_ulong *count) {
    pthread_create(&adder, 0, add, count);
    while (!added) {
    }
}

uint64_t stop_adding(void) {
    is_done = 1;
    pthread_join(adder, 0);
    return added;
}
