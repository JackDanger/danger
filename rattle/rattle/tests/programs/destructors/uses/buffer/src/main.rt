// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A destructor that uses another crate's thread local: directly, through a generic drop, and from a box that
//! it allocates. The proof is that each use finds it alive, and the status is 0 if all three were counted.

#![total]

use pool::{Log, POOL};
use std::alloc::Global;
use std::mem::forget;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::thread_local::{self, ThreadLocal};

struct Block(Log);

impl Drop for Block {
    fn drop(&mut self) {
        pool::give_back(self.0);
    }
}

struct Buffer(Log);

impl Drop for Buffer {
    fn drop(&mut self) {
        let log = self.0;
        pool::give_back(log);
        drop(Block(log));
        drop(Box::new(Block(log)));
    }
}

#[thread_local(uses(POOL, Global))]
static BUFFER: ThreadLocal<Buffer>;

fn replace_buffer(value: Option<Buffer>) -> Option<Buffer> {
    unsafe { thread_local::replace(&raw const BUFFER, value, thread_local::destroy::<Buffer>, thread_local::stage(&raw const BUFFER)) }
}

fn fill(log: Log) {
    forget(replace_buffer(Some(Buffer(log))));
}

trait Lender {
    fn repay(&self);
}

impl Lender for Log {
    #[partial]
    fn repay(&self) {
        pool::give_back(*self);
    }
}

/// A call through a `dyn` is partial, so it is never inside a destructor.
#[partial]
fn through_a_dyn(log: Log) {
    let lender: &dyn Lender = &log;
    lender.repay();
}

fn check(log: Log) -> u8
    total_if { 2 < this-call.lock_limit }
{
    thread::join(move || fill(log), || {});
    if log.0.load(Ordering::Relaxed) == 3 { 0 } else { 1 }
}

fn main() -> u8 {
    check(Log(Box::leak(Box::new(AtomicU32::new(0)))))
}
