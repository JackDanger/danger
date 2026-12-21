// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A thread local can't use a plain static, and any other static needs a value.

static SHARED: u8 = 0;

#[thread_local(uses(SHARED))]
static USER: u8 = 0;

#[thread_local]
#[thread_local(uses(USER))]
static TWICE: u8 = 0;

static NO_VALUE: u8;
