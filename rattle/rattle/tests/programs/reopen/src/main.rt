// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread drops one file while `main` opens a second, which may get the same descriptor.
//! `main` prints while that one is open, and returns without waiting for the thread.

#![never_panics]

use std::fs::File;
use std::fs::logged::Logged;
use std::io;
use std::thread;

fn run() -> io::Result<()>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.AllExpected io.log }
{
    let first = File::create("a")?;
    thread::spawn_detached(move || drop(first));

    let mut second = File::create("b")?;
    second.write(&[120])?;
    io::write(1, &[10])?;
    Ok(())
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.AllExpected io.log }
{
    match run() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
