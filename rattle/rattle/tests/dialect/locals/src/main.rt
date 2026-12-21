// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals that are borrowed in place, with no `proofs/`.

#![dialect(Rust)]

use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::thread;

thread_local! {
    static STEP: u32 = 2;
    static DEPTH: Cell<u32> = Cell::new(STEP.with(|step| *step));
    static OWNERS: RefCell<Vec<Arc<u32>>> = RefCell::new(Vec::new());
}

/// An inner borrow changes what an outer one sees.
fn nest() -> u32 {
    DEPTH.with(|outer| {
        DEPTH.with(|inner| inner.set(inner.get() + 8));
        outer.get()
    })
}

fn main() -> u8 {
    let shared = Arc::new(14u32);
    let sent = shared.clone();
    let other = thread::spawn(move || {
        OWNERS.with_borrow_mut(|owners| owners.push(sent));
        nest()
    });
    let Ok(theirs) = other.join() else {
        return 1;
    };

    // The other thread has dropped its owner.
    let Some(last) = Arc::into_inner(shared) else {
        return 1;
    };
    nest();
    (theirs + nest() + last) as u8
}
