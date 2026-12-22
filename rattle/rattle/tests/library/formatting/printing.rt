// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Debug, Display, Formatter, Write};
use std::io::{self, Write as _};
use std::thread;
use std::time::Duration;

struct Loud;

impl Display for Loud {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        print!("<{}{:?}>", 1, "inner");
        f.write_str("loud")
    }
}

/// It gives another thread time to print.
struct Slow;

impl Debug for Slow {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        thread::sleep(Duration::from_millis(10));
        f.write_str("slow")
    }
}

struct Lines(u8);

impl Debug for Lines {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        if self.0 == 0 { writeln!(f, "end") } else { write!(f, "{}\n{:?}after", self.0, Lines(self.0 - 1)) }
    }
}

struct Fails;

impl Display for Fails {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.write_str("part")?;
        Err(fmt::Error)
    }
}

fn print_slowly() {
    println!("a{:?}b{:?}c", Slow, Slow);
    writeln!(io::stdout(), "a{:?}b{:?}c", Slow, Slow).unwrap();
}

fn main() {
    println!("a{}b{}c", 1, Loud);
    writeln!(io::stdout().lock(), "a{}b{}c", 2, Loud).unwrap();
    println!("{:->120}{}{:+<130?}{:#x}", "a", "a longer piece", 3, 255);

    let other = thread::spawn(|| print_slowly());
    print_slowly();
    let _ = other.join();

    println!("{:#?}", Some((Lines(2), 4)));

    let mut text = String::from("kept ");
    println!("{:?} {text}", write!(text, "a{:?}b{}c{}", Lines(0), Fails, Loud));
}
