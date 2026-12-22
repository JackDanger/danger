// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Arguments, Write};

/// Shows where its pieces end.
struct Pieces(String);

impl Write for Pieces {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.push_str(text);
        self.0.push('|');
        Ok(())
    }
}

struct Full;

impl Write for Full {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

fn literal(arguments: Arguments<'_>) -> Option<&'static str> {
    arguments.as_str()
}

fn main() {
    let mut text = String::from("a");
    let number = 7;
    println!("{:?}", fmt::write(&mut text, format_args!("b{number}c{:>3}", "d")));
    let mut pieces = Pieces(String::new());
    println!("{:?}", fmt::write(&mut pieces, format_args!("x{number}y{number}")));
    println!("{text} {} {:?}", pieces.0, fmt::write(&mut Full, format_args!("z")));

    let list = [1, 2];
    let shown = fmt::from_fn(|f| f.debug_list().entries(list.iter()).finish());
    let padded = fmt::from_fn(|f| f.pad("pad"));
    println!("{shown} {shown:?} [{padded:>5}] [{padded:<5?}] [{padded:.1}]");
    println!("{shown:#?} {}", padded.to_string());

    println!("{:?} {:?}", format_args!("plain").as_str(), format_args!("{number}").as_str());
    println!("{:?} {:?}", literal(format_args!("{{}}")), literal(format_args!("n{number}")));
    println!("{:?}", format_args!("").as_str());
}
