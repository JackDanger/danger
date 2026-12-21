// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Empties the file `out`, as a copy first would. It exits with 2 instead if that is also the file `in`.

#![never_panics]

use std::fs::{File, Metadata};
use std::io;
use std::os::unix::fs::MetadataExt;

fn is_same_file(one: &Metadata, other: &Metadata) -> bool
    ensures { specs.IsSameFile one.now other.now → result ≡ true }
{
    if one.dev() != other.dev() {
        return false;
    }

    one.ino() == other.ino()
}

fn empty_target() -> io::Result<u8>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.AllExpected io.log }
{
    let from = File::metadata_of("in")?;
    let to = File::metadata_of("out")?;
    let same = is_same_file(&from, &to);
    if same {
        return Ok(2);
    }

    let _file = File::create("out")?;
    Ok(0)
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.AllExpected io.log }
{
    match empty_target() {
        Ok(status) => status,
        Err(_) => 1,
    }
}
