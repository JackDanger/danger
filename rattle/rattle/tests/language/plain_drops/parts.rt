// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of `core`'s types say that their drop does nothing, and that each other value is dropped once.

#![dialect(Rust)]

use std::cell::{Cell, OnceCell, RefCell};
use std::mem::{ManuallyDrop, needs_drop};
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

const IN_A_CONSTANT: [bool; 2] = [needs_drop::<[Cell<u8>; 2]>(), needs_drop::<(u8, [Loud; 1])>()];

/// Drops three values that `make` gives, in generic code.
fn count<T>(name: &str, make: impl Fn() -> T) {
    let before = DROPS.load(Ordering::Relaxed);
    let mut all = vec![make(), make(), make()];
    all.truncate(1);
    drop(all);
    let drops = DROPS.load(Ordering::Relaxed) - before;
    println!("{name}: {} {drops}", needs_drop::<T>());
}

/// The same for each form that generic code builds of them.
fn count_forms<T>(name: &str, make: impl Fn() -> T) {
    count(name, &make);
    count("one", || (make(),));
    count("two", || (1u8, make()));
    count("three", || (make(), 1u8, make()));
    count("five", || (1u8, 2u8, 3u8, 4u8, make()));
    count("array", || [make(), make()]);
    count("nested", || ([(make(), 1u8)], [[make()]]));
    count("cell", || Cell::new(make()));
    count("ref_cell", || RefCell::new(make()));
    count("once_cell", || OnceCell::from(make()));
    count("manually", || ManuallyDrop::new(make()));
}

fn main() {
    count_forms("number", || 1u8);
    count_forms("loud", || Loud);
    println!("{IN_A_CONSTANT:?}");
}
