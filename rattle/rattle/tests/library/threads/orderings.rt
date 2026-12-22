// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::sync::atomic::Ordering::{self, AcqRel, Acquire, Relaxed, Release, SeqCst};
use core::sync::atomic::{AtomicBool, AtomicU32, compiler_fence, fence};

pub fn stores(flag: &AtomicBool, count: &AtomicU32) {
    flag.store(false, AcqRel);
    AtomicU32::store(count, 1, Ordering::Acquire);
}

pub fn loads(flag: &AtomicBool) {
    flag.load(Release);
    let _ = flag.compare_exchange(true, false, Release, Release);
    let _ = flag.compare_exchange_weak(true, false, AcqRel, AcqRel);
    let _ = flag.fetch_update(AcqRel, Release, |old| Some(!old));
}

pub fn fences() {
    fence(Relaxed);
    compiler_fence(Relaxed);
}

fn store(_: u8, _: u8, _: Ordering) {}

pub fn accepted(flag: &AtomicBool, failure: Ordering) {
    flag.store(flag.load(Acquire), Release);
    flag.store(flag.load(Relaxed), SeqCst);
    flag.swap(true, AcqRel);
    let _ = flag.compare_exchange(true, false, Release, failure);
    fence(AcqRel);
    store(0, 0, AcqRel);
}
