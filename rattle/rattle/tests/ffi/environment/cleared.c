// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#define _GNU_SOURCE
#include <stdbool.h>
#include <stdlib.h>

// This may leave no list at all.
__attribute__((constructor)) static void before_main(void) { clearenv(); }

bool adds(void) { return false; }
