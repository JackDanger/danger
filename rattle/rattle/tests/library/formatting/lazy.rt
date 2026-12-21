// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `format_args!` shows its values when it is written, and not when it is made.

#![dialect(Rust)]

use std::cell::RefCell;
use std::fmt::{self, Arguments, Display, Formatter, Write};

struct Loud(u8);

impl Display for Loud {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        println!("showing {}", self.0);
        write!(f, "<{}>", self.0)
    }
}

struct Current<'a>(&'a RefCell<u8>);

impl Display for Current<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:>3}", *self.0.try_borrow().unwrap())?;
        f.pad("!")
    }
}

struct Pair<'a, A, B>(A, &'a [B]);

impl<A: Display, B: fmt::Debug> Display for Pair<'_, A, B> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} {:?}", self.0, self.1)?;
        for (index, item) in self.1.iter().enumerate() {
            write!(f, " {}={item:?}", index + 1)?;
        }
        match self.1.first() {
            Some(first) => writeln!(f, " {:?}", Some(first)),
            None => write!(f, " {}", String::from("none")),
        }
    }
}

/// It refuses a piece that doesn't fit.
struct Bounded {
    text: String,
    room: usize,
}

impl Write for Bounded {
    fn write_str(&mut self, piece: &str) -> fmt::Result {
        if self.text.len() + piece.len() > self.room {
            return Err(fmt::Error);
        }
        self.text.push_str(piece);
        Ok(())
    }
}

fn log(times: u8, message: Arguments<'_>) {
    println!("{times} times");
    for _ in 0..times {
        let text = message.to_string();
        println!("{text}");
    }
}

fn log_after_change(cell: &RefCell<u8>, message: Arguments<'_>) {
    *cell.try_borrow_mut().unwrap() += 1;
    println!("{}", fmt::format(message));
}

fn main() {
    log(0, format_args!("a{}b", Loud(1)));
    log(2, format_args!("a{}b{:#x}", Loud(2), 255));

    let cell = RefCell::new(7);
    log_after_change(&cell, format_args!("{:-<4}|", Current(&cell)));

    print!("{}", Pair("a", &[Some("b"), None]));

    let mut text = String::from("a");
    write!(text, "{}", text.len()).unwrap();
    let sink: &mut dyn Write = &mut text;
    writeln!(sink, "{:>4}", 1.5).unwrap();
    print!("{text}");

    let mut out = Bounded { text: String::new(), room: 6 };
    let (number, word) = (123, "too long");
    let result = out.write_fmt(format_args!("a{number}b{word}{}", Loud(3)));
    println!("{result:?} {}", out.text);
}
