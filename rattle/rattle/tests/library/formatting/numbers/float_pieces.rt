// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Write};

/// Shows where its pieces end, and fails once it has had enough of them.
struct Pieces {
    text: String,
    room: usize,
}

impl Write for Pieces {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.room == 0 {
            return Err(fmt::Error);
        }
        self.room -= 1;
        self.text.push_str(text);
        self.text.push('|');
        Ok(())
    }
}

fn main() {
    for value in [
        0.0,
        -0.0,
        1.0,
        -2.5,
        0.001,
        1e70,
        -1e-70,
        123.456,
        f64::NAN,
        f64::NEG_INFINITY,
    ] {
        let mut all = Pieces {
            text: String::new(),
            room: usize::MAX,
        };
        let outcome = write!(all, "{value} {}", value as f32);
        println!("{outcome:?} {}", all.text);

        let mut two = Pieces {
            text: String::new(),
            room: 2,
        };
        let outcome = write!(two, "{value}");
        println!("{outcome:?} {}", two.text);
    }
}
