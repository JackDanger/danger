// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::{Cell, RefCell};

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };

    /// What has been visited.
    pub static NAMES: RefCell<Vec<String>> = {
        println!("starting at depth {}", DEPTH.get());
        RefCell::new(Vec::new())
    };
}

thread_local!(static NEVER: Cell<u8> = panic!());

// The macro hides none of these.
struct LocalKey(u8);

const SLOT: usize = 2;

thread_local!(static NAMED: [LocalKey; SLOT] = [LocalKey(3), LocalKey(SLOT as u8)]);

const START: u32 = 1;

mod inner {
    const START: u32 = 2;

    thread_local!(pub static STARTS: (u32, u32) = (super::START, self::START));
}

struct Last;

impl Drop for Last {
    fn drop(&mut self) {
        println!("left {}", NAMES.with_borrow(|names| names.len()));
    }
}

thread_local! {
    #[uses(NAMES)]
    /// It is dropped before the names, whichever was used first.
    static LAST: Last = const { Last };
}

fn visit(left: u32) {
    DEPTH.with(|depth| {
        depth.set(depth.get() + 1);
        NAMES.with_borrow_mut(|names| names.push(format!("{left} at {}", DEPTH.get())));
        if left > 0 {
            visit(left - 1);
        }
        println!("{}", depth.get());
    });
}

fn main() {
    visit(2);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            LAST.with(|_| ());
            visit(0);
        });
    });
    println!("{} {:?}", NAMES.with_borrow(|names| names.len()), NAMES.take());

    NEVER.set(4);
    println!("{} {}", NEVER.replace(5), NEVER.get());
    assert_eq!(NAMED.with(|named| named[0].0 + named[1].0), 5);
    inner::STARTS.with(|starts| println!("{starts:?}"));
}
