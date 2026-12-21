// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::Local;

#[thread_local]
static COUNT: u32;

#[thread_local(uses(COUNT))]
static POOL: Local<u8>;

mod memory {
    #[thread_local]
    pub static POOL: core::Local<u8>;
}

#[thread_local(uses(POOL, core::POOL, memory::POOL, POOL))]
static BUFFER: Local<u8>;

#[uses(POOL)]
pub struct Pooled;

#[thread_local(uses(Pooled))]
static CACHE: Local<u8>;
