// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a verdict's second link has to keep. The status names the first check that fails.

use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering::{AcqRel, Acquire};

#[derive(Clone, Copy)]
#[repr(C)]
struct Wide {
    a: u64,
    b: f64,
    c: u64,
}

#[repr(align(4096))]
struct Aligned(u8);

unsafe extern "C" {
    safe fn reversed(it: Wide) -> Wide;
    safe fn address_of(it: &u8) -> u64;
    safe fn start_adding(count: &'static AtomicU64);
    safe fn stop_adding() -> u64;
    safe fn htons(x: u16) -> u16;

    #[link_name = "htons"]
    safe fn swap_bytes(x: u16) -> u16;
}

#[rust_path = "std::primitive"]
unsafe extern "Rust" {
    #[rust_name = "u8::reverse_bits"]
    safe fn reverse_bits(x: u8) -> u8;
}

trait Gauge: Sync {
    fn read(&self) -> u8;
}

struct Dial<T>(T);

impl<T: Sync> Gauge for Dial<T> {
    fn read(&self) -> u8 {
        7
    }
}

static ALIGNED: Aligned = Aligned(1);
static COUNT: AtomicU64 = AtomicU64::new(0);
static DIAL: Dial<u8> = Dial(0);
static GAUGE: &dyn Gauge = &DIAL;

/// Only C starts a thread.
fn loses_no_addition() -> bool {
    start_adding(&COUNT);
    for _ in 0..1_000_000u32 {
        COUNT.fetch_add(1, AcqRel);
    }
    let added = stop_adding();
    COUNT.load(Acquire).wrapping_sub(added) == 1_000_000
}

fn main() -> u8 {
    let pointer: fn(u8) -> u8 = reverse_bits;
    let wide = reversed(Wide { a: 1, b: 2.0, c: 3 });
    if wide.a != 3 || wide.b != 2.0 || wide.c != 1 {
        1
    } else if swap_bytes(htons(1)) != 1 {
        2
    } else if pointer(1) != 128 {
        3
    } else if address_of(&ALIGNED.0) % 4096 != 0 {
        4
    } else if GAUGE.read() != 7 {
        5
    } else if !loses_no_addition() {
        6
    } else {
        0
    }
}
