// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::{self, Write};
use std::thread;
use std::time::Duration;

struct Last;

impl Drop for Last {
    fn drop(&mut self) {
        print!("no line break");
    }
}

/// Writes to the same descriptor, past the buffer.
fn bypass(text: &str) {
    io::write(1, text.as_bytes());
}

fn main() {
    let _last = Last;

    print!("a");
    bypass("b");
    println!();

    print!("c\nd");
    bypass("e");
    io::stdout().flush().unwrap();
    bypass("f\n");

    let mut outer = io::stdout().lock();
    let inner = io::stdout().lock();
    let other = thread::spawn(|| println!("the other thread"));
    thread::sleep(Duration::from_millis(20));
    write!(outer, "the holder ").unwrap();
    drop(outer);
    thread::sleep(Duration::from_millis(20));
    println!("goes first");
    drop(inner);
    other.join();
}
