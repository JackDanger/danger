// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes the directory `made`, lists it and removes it, under a claim. Its status is how many entries it saw.

use std::fs::File;
use std::fs::logged::{Logged, Names};
use std::io;

fn count(entries: &[u8]) -> u8 {
    let mut count = 0u8;
    for _name in Names::new(entries) {
        count = count.saturating_add(1);
    }
    count
}

fn visit() -> io::Result<u8>
    always io { specs.Kept specs.AllExpected io.log }
{
    File::create_dir("made")?;
    let mut directory = File::open("made")?;
    let mut entries = [0; 256];
    let size = Logged::read_entries(&mut directory, &mut entries)?;
    directory.close()?;
    File::remove_dir("made")?;
    Ok(count(entries.get(..size).unwrap_or(&[])))
}

fn main() -> u8
    always io { specs.Kept specs.AllExpected io.log }
{
    match visit() {
        Ok(count) => count,
        Err(_) => 255,
    }
}
