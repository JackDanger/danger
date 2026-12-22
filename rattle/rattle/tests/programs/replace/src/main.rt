// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replaces the file `out` in one step, by writing the file `new` and renaming it.

#![never_panics]

use std::fs::File;
use std::fs::logged::Logged;
use std::io;

fn replace() -> io::Result<u8>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.AllExpected io.log }
{
    let mut file = File::create("new")?;
    let written = file.write(&[120])?;
    if written == 0 {
        File::remove("new")?;
        return Ok(1);
    }
    let _closed = file.close()?;
    File::rename("new", "out")?;
    Ok(0)
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.AllExpected io.log }
{
    match replace() {
        Ok(status) => status,
        Err(_) => 1,
    }
}
