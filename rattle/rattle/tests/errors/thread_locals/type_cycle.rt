// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A type can't use itself, even through a thread local.

#[uses(Itself)]
struct Itself;

#[uses(LOCAL)]
struct User;

#[thread_local(uses(User))]
static LOCAL: u8;
