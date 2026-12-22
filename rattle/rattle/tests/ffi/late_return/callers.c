// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Suspends a call on a coroutine, and resumes it only as its thread ends.

#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>

typedef uint64_t (*Callback)(void);

static ucontext_t scheduler, coroutine;
static char stack[32768];
static Callback body;
static uint64_t result, dropped;
static sem_t finished;

uint64_t add_to_dropped(uint64_t amount) { return dropped += amount; }

void suspend(void) { swapcontext(&coroutine, &scheduler); }

static void run(void) { result = body(); }

static void resume(void *unused) {
    swapcontext(&scheduler, &coroutine);
    sem_post(&finished);
}

void start_here(Callback callback) {
    pthread_key_t key;
    if (pthread_key_create(&key, resume) || pthread_setspecific(key, &finished)) abort();

    body = callback;
    getcontext(&coroutine);
    coroutine.uc_stack = (stack_t){.ss_sp = stack, .ss_size = sizeof stack};
    coroutine.uc_link = &scheduler;
    makecontext(&coroutine, run, 0);
    swapcontext(&scheduler, &coroutine);
}

static void *start(void *callback) {
    start_here(callback);
    return NULL;
}

void start_on_new_thread(Callback callback) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, start, callback) || pthread_join(thread, NULL)) abort();
}

uint64_t wait_for_result(void) {
    while (sem_wait(&finished)) {}
    return result;
}

__attribute__((constructor)) static void before_main(void) { sem_init(&finished, 0, 0); }
