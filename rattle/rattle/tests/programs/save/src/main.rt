// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies its input to the file `out`. It gives up after an error or a short write.

#![never_panics]

use std::fs::File;
use std::fs::logged::Logged;
use std::io::{self, StdinSession};

fn copy(from: &mut StdinSession, to: &mut File) -> io::Result<bool>
    requires claim { specs.IsClaim StdinSession-ghosts.allows × specs.IsClaim File-ghosts.allows }
    requires ends { specs.AreEnds from.old to.old.session }
{
    let mut buffer = [0; 4096];
    loop {
        let count = from.read(&mut buffer)?;
        if count == 0 {
            return Ok(true);
        }
        let written = to.write(buffer.split_at(count).0)?;
        if written < count {
            return Ok(false);
        }
    }
}

fn save() -> io::Result<bool>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.Saving io.log }
{
    let mut from = io::stdin_session();
    let mut to = File::create("out")?;
    copy(&mut from, &mut to)
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.Saving io.log }
{
    match save() {
        Ok(true) => 0,
        _ => 1,
    }
}
