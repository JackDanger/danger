// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant may copy another constant's cell. Of a static with a cell, it may read only an empty part.

use core::sync::atomic::{AtomicU32, Ordering};

const THREE: AtomicU32 = AtomicU32::new(3);
const FOUR_TIMES: [AtomicU32; 4] = [THREE; 4];

#[derive(Drop)]
struct Lock(AtomicU32);

impl Lock {
    const OPEN: Lock = Lock(AtomicU32::new(1));
}

const fn with_count() -> (Lock, AtomicU32) {
    (Lock::OPEN, THREE)
}

const COUNTED: (Lock, AtomicU32) = with_count();

static SHARED: ((), [AtomicU32; 4]) = ((), FOUR_TIMES);
const NO_BYTES: ((), u32) = (SHARED.0, 5);

pub fn check() -> bool {
    SHARED.1[0].store(9, Ordering::Release);

    FOUR_TIMES[0].load(Ordering::Acquire) == 3
        && COUNTED.0.0.load(Ordering::Acquire) == 1
        && COUNTED.1.load(Ordering::Acquire) == 3
        && NO_BYTES.1 == 5
}
