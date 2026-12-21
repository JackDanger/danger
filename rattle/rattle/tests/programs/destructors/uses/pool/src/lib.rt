// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread counts the blocks that it gives back, and reports that when it ends.

#![total]

use std::mem::forget;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread_local::{self, ThreadLocal};

#[derive(Clone)]
pub struct Log(pub &'static AtomicU32);

impl Copy for Log {}

pub struct Pool(u32, Log);

impl Drop for Pool {
    fn drop(&mut self) {
        let Pool(count, Log(reported)) = *self;
        reported.store(count, Ordering::Relaxed);
    }
}

#[thread_local]
pub static POOL: ThreadLocal<Pool>;

pub fn give_back(log: Log) {
    let count = match replace_pool(None) {
        Some(Pool(count, _)) => count,
        None => 0,
    };
    forget(replace_pool(Some(Pool(count % 100 + 1, log))));
}

fn replace_pool(value: Option<Pool>) -> Option<Pool> {
    unsafe { thread_local::replace(&raw const POOL, value, thread_local::destroy::<Pool>, thread_local::stage(&raw const POOL)) }
}
