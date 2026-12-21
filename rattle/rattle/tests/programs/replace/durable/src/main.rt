// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replaces the file `out` with 4,096 zeros, which it syncs first. It reads a clock while that file is open.

use std::fs::logged::Logged;
use std::fs::{File, OpenOptions};
use std::io;
use std::time::Instant;

fn replace() -> io::Result<()>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.AllExpected io.log }
{
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    let mut file = options.open("new")?;
    let _started = Instant::now();
    Logged::set_len(&mut file, 4096)?;
    Logged::sync_all(&mut file)?;
    let _closed = file.close()?;
    File::rename("new", "out")
}

fn main() -> u8
    always io { specs.Kept specs.AllExpected io.log }
{
    match replace() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
