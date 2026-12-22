// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread keeps an `Rc` in a thread local, and changes its cell through a clone.

use access::thread_local;
use std::alloc::Global;
use std::cell::Cell;
use std::rc::Rc;
use std::thread;

thread_local! {
    #[uses(Global)]
    static LATEST: Option<Rc<Cell<u8>>> = None;
}

fn round_trip(number: u8) -> u8 {
    let mine = Rc::new(Cell::new(0));
    LATEST.replace(Some(mine.clone()));
    mine.set(number);

    let Some(kept) = LATEST.replace(Some(mine)) else {
        return 0;
    };
    kept.get()
}

fn main() -> u8 {
    let (there, here) = thread::join(|| round_trip(40), || round_trip(2));
    if there == 40 && here == 2 { 42 } else { 1 }
}
