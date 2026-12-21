// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[thread_local = "no"]
static COUNT: u8 = 0;

#[thread_local(after(COUNT))]
static OTHER: u8 = 0;
