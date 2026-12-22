// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local whose drop does nothing keeps its value while the others are dropped.

#![dialect(Rust)]

use std::cell::{Cell, RefCell};
use std::thread;

struct Reader(&'static str);

impl Drop for Reader {
    fn drop(&mut self) {
        COUNT.set(COUNT.get() + 1);
        let pair = PAIR.with_borrow(|pair| *pair);
        println!("{} {} {} {:?}", self.0, FIXED.with(|it| *it), COUNT.get(), pair);
    }
}

thread_local! {
    static FIRST: Reader = Reader("first");
    static FIXED: u32 = 7;
    static COUNT: Cell<u32> = Cell::new(0);
    static PAIR: RefCell<(u8, u8)> = RefCell::new((0, 0));
    static LAST: Reader = Reader("last");
}

fn main() {
    let before = thread::spawn(|| {
        FIRST.with(|_| {});
        COUNT.set(10);
        PAIR.set((1, 2));
        FIXED.with(|_| {});
    });
    before.join().unwrap();

    let after = thread::spawn(|| {
        COUNT.set(20);
        PAIR.set((3, 4));
        FIXED.with(|_| {});
        LAST.with(|_| {});
    });
    after.join().unwrap();
}
