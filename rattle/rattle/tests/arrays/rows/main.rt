// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that repeat a value with fields.

#![dialect(Rust)]

use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Clone, Copy, Debug)]
struct Padded {
    small: u8,
    large: u64,
}

#[derive(Clone, Copy, Debug)]
enum Slot {
    Free,
    Taken(u16),
}

static PAIRS: [(u8, u8); 100_000] = [(1, 2); 100_000];
static PADDED: [Padded; 3] = [Padded { small: 7, large: 1 << 40 }; 3];
static SLOTS: [Slot; 3] = [Slot::Taken(0); 3];
static FREE: [Slot; 2] = [Slot::Free; 2];
static NESTED: [[(u16, bool); 2]; 2] = [[(515, true); 2]; 2];
static NAMES: [(&str, u8); 2] = [("it", 3); 2];
static SPARSE: [([u8; 100_000], u8); 2] = [([0; 100_000], 9); 2];
static NONE: [(u8, u8); 0] = [(1, 2); 0];
static COUNTS: [(AtomicU32, u8); 2] = [const { (AtomicU32::new(5), 6) }; 2];

fn main() {
    println!("{:?} {:?}", PAIRS[0], PAIRS[99_999]);
    println!("{PADDED:?}");
    println!("{SLOTS:?} {FREE:?}");
    println!("{NESTED:?} {NAMES:?} {NONE:?}");
    println!("{} {} {}", SPARSE[0].1, SPARSE[1].0[99_999], SPARSE[1].1);

    COUNTS[1].0.store(8, Ordering::Relaxed);
    println!("{COUNTS:?}");
}
