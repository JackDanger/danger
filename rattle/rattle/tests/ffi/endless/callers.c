// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

int descend(void);

// Its frame is large, so that it is C which passes the stack's limit.
int descend_in_c(void) {
    volatile char frame[20000];
    frame[0] = 1;
    return descend() + frame[0];
}
