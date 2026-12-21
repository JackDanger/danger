// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A tuple struct's or a tuple variant's fields go by their numbers in braces.

struct Pair(u8, String);

enum Shape {
    Dot,
    Line(u32, u32),
}

fn length(shape: &Shape) -> u32 {
    match shape {
        Shape::Dot {} => 0,
        Shape::Line { 1: 0, .. } => 1,
        Shape::Line { 1: end, 0: start } => end - start,
    }
}

fn noted(name: &str, value: u32) -> u32 {
    println!("{name}");
    value
}

fn main() {
    let Pair { 1: text, 0: number } = Pair {
        1: String::from("one"),
        0: 1,
    };
    println!("{number} {text}");

    let line = Shape::Line {
        1: noted("end", 9),
        0: noted("start", 2),
    };
    println!("{} {} {}", length(&line), length(&Shape::Line(4, 0)), length(&Shape::Dot));

    let base = Pair(7, String::from("base"));
    let Pair {
        0: changed,
        1: ref kept,
    } = Pair { 0: 8, ..base };
    println!("{changed} {kept}");
}
