// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Arguments, Write};

struct Point(i32, i32);

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::write(f, format_args!("({}, {})", self.0, self.1))
    }
}

fn forward(out: &mut dyn Write, arguments: Arguments<'_>) -> fmt::Result {
    fmt::write(out, arguments)
}

fn main() {
    let mut text = String::from("a");
    println!("{:?}", forward(&mut text, format_args!("-{}", Point(1, -2))));
    println!("{text} [{:>9}]", Point(3, 4));
}
