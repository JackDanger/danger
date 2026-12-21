// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic function's `impl Any` has the id of its real type.

#![dialect(Rust)]

use std::any::Any;

fn paired<T: Any>(value: T) -> impl Any {
    (value, 1u8)
}

fn main() {
    let nested: Box<dyn Any> = Box::new(paired(paired('a')));
    println!("{}", nested.is::<((char, u8), u8)>());
    println!("{}", nested.is::<((u32, u8), u8)>());
}
