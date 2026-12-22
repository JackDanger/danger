// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In 272 MiB of address space, the kept blocks are unmapped before a request or a spawn fails.

use std::sync::promise::{Brand, Branded, Promise, with_brand};
use std::sync::Condvar;

const MIB: usize = 1048576;

fn keep_210_mib() {
    let mut blocks = Vec::new();
    for size in [60 * MIB, 30 * MIB, 15 * MIB] {
        blocks.push(Vec::<u8>::with_capacity(size));
        blocks.push(Vec::<u8>::with_capacity(size));
    }
}

struct HandOver;

impl Branded<()> for HandOver {
    fn run<B: 'static>(self, brand: Brand<B>) {
        let HandOver = self;
        let (promise, mut waiter, mut flag) = Box::leak(Box::new(Condvar::new())).promise(brand);
        promise.spawn(move |promise: Promise<'static, B>| promise.notify_all(&mut flag));
        waiter.sleep();
    }
}

fn main() -> u8 {
    keep_210_mib();
    drop(Vec::<u8>::with_capacity(200 * MIB));

    keep_210_mib();
    let mut small = Vec::new();
    for _ in 0..5000 {
        small.push(Vec::<u8>::with_capacity(8192));
    }
    drop(small);

    // A promise's thread has the default stack of 16 MiB, and this leaves less than that free.
    let held = Vec::<u8>::with_capacity(25 * MIB);
    keep_210_mib();
    with_brand(HandOver);
    drop(held);

    keep_210_mib();
    std::thread::spawn_with_stack(50 * MIB, || ()).join();
    0
}
