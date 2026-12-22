// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a generic function's `impl Trait` promises comes before a blanket impl.

#![dialect(Rust)]

use std::fmt::Display;

trait Named {
    fn name(&self) -> &'static str;
}

impl<T> Named for T {
    fn name(&self) -> &'static str {
        "any"
    }
}

fn named<T>(value: T) -> impl Named {
    value
}

fn shown<T: Display>(value: T) -> impl ToString + Display {
    value
}

fn main() {
    let hidden: &dyn Named = &named(1);
    println!("{} {}", named("a").name(), hidden.name());
    println!("{}", shown(2.5).to_string());
}
