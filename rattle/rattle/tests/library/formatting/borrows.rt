// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Arguments` borrows its values.

#![dialect(Rust)]

use std::fmt::Arguments;

fn escapes() -> Arguments<'static> {
    let number = 1;
    format_args!("{number}")
}

fn is_changed() {
    let mut number = 1;
    let arguments = format_args!("{number}");
    number = 2;
    println!("{arguments}");
}

fn is_moved() {
    let text = String::new();
    let arguments = format_args!("{}", text);
    drop(text);
    println!("{arguments}");
}
