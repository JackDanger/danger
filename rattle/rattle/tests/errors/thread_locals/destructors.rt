// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `ThreadLocal` may hold any type that has `Drop`. Those named `BAD` are refused.

use std::thread_local::ThreadLocal;
struct Linear;

#[thread_local]
static BOXED: ThreadLocal<Box<u8>>;

#[thread_local]
static BAD_LINEAR: ThreadLocal<Linear>;

#[thread_local]
static BAD_NESTED: (u8, ThreadLocal<Box<u8>>);
