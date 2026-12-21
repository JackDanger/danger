// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00000 00001 00000 00002 00000 00004 00000 00004 00001 00002 00003 00001 00005 returns 0

mod base; use base::*;
use os::thread_local::{ThreadLocal, stage};

unsafe extern "Rattle" { type Above; }

#[uses(SECOND)]
struct Key;
const KEY: Key = Key;
mod KEY {}

#[thread_local] static FIRST: ThreadLocal<u8>;
#[thread_local(uses(FIRST))] static SECOND: ThreadLocal<u8>;
#[thread_local(uses(Key, FIRST))] static BY_TYPE: ThreadLocal<u8>;
#[thread_local(uses(self::KEY))] static BY_CONSTANT: ThreadLocal<u8>;
#[thread_local(uses(std::alloc::Global))] static ALLOCATES: ThreadLocal<u8>;
#[thread_local(uses(ALLOCATES, Above))] static LAST: ThreadLocal<u8>;

thread_local! { static COUNT: u32 = 5; }

fn halves(stage: u64) { say((stage >> 32) as u32); say((stage & 255) as u32) }

fn main() -> u8 {
    halves(stage(&raw const FIRST)); halves(stage(&raw const SECOND));
    halves(stage(&raw const BY_TYPE)); halves(stage(&raw const BY_CONSTANT));
    halves(stage(&raw const ALLOCATES)); halves(stage(&raw const LAST));
    COUNT.with(|it| say(*it));
    0
}
