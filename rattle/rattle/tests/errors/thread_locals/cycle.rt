// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two thread locals can't each be dropped before the other.

#[thread_local(uses(SECOND))]
static FIRST: u8 = 0;

#[thread_local(uses(FIRST))]
static SECOND: u8 = 0;
