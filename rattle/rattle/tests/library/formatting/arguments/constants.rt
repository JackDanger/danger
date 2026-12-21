// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{Arguments, Write};

fn nothing() -> Arguments<'static> {
    format_args!("none")
}

fn either(is_first: bool) -> Arguments<'static> {
    if is_first {
        format_args!("first {{}}")
    } else {
        format_args!("")
    }
}

struct Note {
    text: Arguments<'static>,
}

fn main() {
    let note = Note { text: nothing() };
    println!("{} {:?} {:?}", note.text, note.text, note.text.as_str());
    println!("[{}] [{}] {:?}", either(true), either(false), either(false).as_str());

    let kept = format_args!(concat!("ke", "pt"));
    let mut text = kept.to_string();
    text.write_fmt(kept).unwrap();
    text.write_fmt(nothing()).unwrap();
    if format_args!("x").as_str() == Some("x") {
        println!("{text}");
    }
}
