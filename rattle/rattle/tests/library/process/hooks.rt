// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::Cell;
use std::panic::{self, AssertUnwindSafe, Location};

#[derive(Debug)]
struct Noisy;

impl Drop for Noisy {
    fn drop(&mut self) {
        drop(panic::take_hook());
        println!("dropped");
    }
}

#[track_caller]
fn line() -> u32 {
    Location::caller().line()
}

fn main() {
    println!("{:?}", panic::catch_unwind(|| 1 + 2).ok());

    let count = Cell::new(0);
    let result = panic::catch_unwind(AssertUnwindSafe(|| count.set(count.get() + 1)));
    println!("{} {}", result.is_ok(), count.get());

    let mut wrapped = AssertUnwindSafe(vec![1]);
    wrapped.push(2);
    println!("{wrapped:?} {}", wrapped.len());

    let noisy = Noisy;
    panic::set_hook(Box::new(move |_| println!("unused {noisy:?}")));
    panic::set_hook(Box::new(|_| println!("taken by the drop")));
    panic::set_hook(Box::new(|_| println!("replaced")));
    let (first, first_line) = (panic::take_hook(), line());
    let never_dropped = Noisy;
    panic::set_hook(Box::new(move |info| {
        let _held = &never_dropped;
        first(info);
        let place = info
            .location()
            .map(|it| (it.line() - first_line, it.column()));
        println!("{:?} {place:?}", info.payload_as_str());
        println!("{:?}", info.payload().downcast_ref::<String>());
    }));
    let _ = panic::catch_unwind(|| panic!("code {}", std::hint::black_box(7)));
}
