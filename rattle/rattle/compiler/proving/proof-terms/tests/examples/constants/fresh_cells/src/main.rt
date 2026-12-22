// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that hold a cell. Each use is a new value.

#![dialect(Rust)]

use std::cell::{Cell, RefCell};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU8, Ordering};

pub const ZERO: Cell<u8> = Cell::new(0);

pub const SOME: Option<AtomicU8> = Some(AtomicU8::new(7));

const LOCKED: Mutex<u8> = Mutex::new(5);

static SHARED: [Mutex<u8>; 2] = [LOCKED; 2];

struct Slot {
    hits: Cell<u8>,
    name: RefCell<Option<String>>,
}

impl Slot {
    const EMPTY: Slot = Slot {
        hits: ZERO,
        name: RefCell::new(None),
    };
}

const ONE: AtomicU8 = AtomicU8::new(1);

const NONE: Option<Cell<u8>> = None;

/// These two keep their values, so code that has to end can use them.
#[total]
fn kept() -> (AtomicU8, [Option<Cell<u8>>; 2]) {
    (ONE, [NONE; 2])
}

fn main() -> u8 {
    let _kept = kept();
    let (first, second) = (ZERO, ZERO);
    first.set(20);

    let slot = Slot::EMPTY;
    slot.hits.set(2);
    *slot.name.borrow_mut() = Some("one".to_string());
    let named = slot.name.borrow().as_ref().map_or(0, |it| it.len() as u8);

    let own = LOCKED;
    *own.lock().unwrap() = 0;
    let locked = *SHARED[1].lock().unwrap() + *LOCKED.lock().unwrap() + *own.lock().unwrap();

    let seven = SOME.map_or(0, |it| it.load(Ordering::Relaxed));
    first.get() + second.get() + slot.hits.get() + named + locked + seven + Slot::EMPTY.hits.get()
}
