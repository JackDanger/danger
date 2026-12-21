// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that hold a cell, and that only statics use or that keep their value.

use std::sync::Mutex;
use std::sync::atomic::AtomicU32;

const LOCKED: Mutex<u8> = Mutex::new(9);

const TABLE: [Mutex<u8>; 4] = [LOCKED; 4];

static SHARED: [Mutex<u8>; 4] = TABLE;

const ZERO: AtomicU32 = AtomicU32::new(0);

pub const PAIR: (AtomicU32, AtomicU32) = (ZERO, ZERO);

pub const FOUR: [AtomicU32; 4] = [ZERO; 4];

const BYTES: Mutex<[u8; 64]> = Mutex::new([0; 64]);

const fn three() -> Mutex<u8> {
    Mutex::new(3)
}

const THREE: Mutex<u8> = three();

const BOTH: (Mutex<u8>, Mutex<u8>) = (THREE, Mutex::new(0));

static OTHERS: (Mutex<u8>, Mutex<u8>) = BOTH;

#[total]
fn fresh() -> ((AtomicU32, AtomicU32), [AtomicU32; 4]) {
    (PAIR, FOUR)
}

#[partial]
fn main() -> u8 {
    let _fresh = (fresh(), BYTES);
    *SHARED[0].lock() | *OTHERS.1.lock()
}
