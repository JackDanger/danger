// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Display, Formatter, Write};
use std::io::Write as _;

/// It prints each piece, and takes only so many bytes.
struct Narrow(usize);

impl Write for Narrow {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        println!("piece {text:?}");
        self.0 = self.0.checked_sub(text.len()).ok_or(fmt::Error)?;
        Ok(())
    }
}

struct Loud;

impl Display for Loud {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        println!("shown");
        f.write_str("loud")
    }
}

fn main() {
    let (number, word) = (-12, "word");
    for room in [100, 9, 2] {
        println!("{:?}", write!(Narrow(room), "a{number}b{word:>6}{}c", Loud));
    }
    println!("{:?}", write!(Narrow(0), ""));

    let mut bytes = [0u8; 6];
    let mut rest: &mut [u8] = &mut bytes;
    println!("{:?}", write!(rest, "{number} {word}{}", Loud).map_err(|error| error.kind()));
    println!("{bytes:?}");
}
