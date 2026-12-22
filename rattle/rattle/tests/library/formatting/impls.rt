// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Write};

#[derive(Debug)]
struct Unit;

#[derive(Debug)]
struct Pair<'a, T: Copy = u8>(T, &'a str);

#[derive(Debug)]
enum Shape {
    Empty,
    Circle(u32),
    Line { from: (i32, i32), steps: Vec<u8> },
}

impl fmt::Display for Shape {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Shape::Empty => f.pad("empty"),
            Shape::Circle(radius) => write!(f, "circle of {radius}"),
            Shape::Line { .. } => {
                println!("an impl may print too");
                writeln!(f, "line")
            }
        }
    }
}

fn describe<T: fmt::Display>(value: &T) -> String {
    format!("<{value:>7}>")
}

fn derived(line: &Shape) {
    println!("{:?} {:?} {:?}", Unit, Pair(1u8, "a"), (Shape::Empty,));
    println!("{line:?}\n{:#?}", Some(line));
}

fn written() -> Result<String, fmt::Error> {
    let mut text = describe(&Shape::Empty);
    write!(text, " {}", Shape::Circle(2).to_string())?;
    Ok(text)
}

fn main() {
    let mut steps = Vec::new();
    steps.push(3);
    let line = Shape::Line { from: (1, -2), steps };
    print!("{line}");
    derived(&line);
    println!("{:?}", written());

    assert!(matches!(line, Shape::Line { .. }));
    assert_eq!(1 + 1, 2, "it is {}", "wrong");
}
