// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where `stringify!` puts a space, and a constant that a format names twice.

#![dialect(Rust)]

use std::cell::Cell;
use std::fmt;

macro_rules! written {
    ($name:ident, $value:expr, $visibility:vis x) => {
        [
            stringify!({a} { b } [c]{d} (e)f),
            stringify!(call(x) $other),
            stringify!({$name} $value(x) $value! . $value),
            stringify!($visibility x),
        ]
    };
}

struct Counter(Cell<u8>);

impl fmt::Display for Counter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.set(self.0.get() + 1);
        write!(f, "{}", self.0.get())
    }
}

impl Drop for Counter {
    fn drop(&mut self) {
        println!("dropped at {}", self.0.get());
    }
}

const COUNTER: Counter = Counter(Cell::new(0));

fn main() {
    println!("{:?}", written!(a, -a, x));
    println!("{}", stringify!(x . 0 . 1 , , + ; . + {a } { a}));

    let width = 3;
    println!("{COUNTER} {COUNTER}");
    println!("{}", format!("{COUNTER}{width:width$}{COUNTER}"));
}
