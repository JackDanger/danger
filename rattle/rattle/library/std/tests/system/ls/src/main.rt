// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists a directory. No answer from Linux can make `count` panic.

use std::fs::{self, ReadDir};
use std::io::{self, Write};

const LISTED: &str = "library/std/tests/system/ls/listed";

#[unconfined]
fn list() -> io::Result<()> {
    for entry in fs::read_dir(LISTED)? {
        io::stdout().write_all(entry?.file_name().as_bytes())?;
        io::stdout().write_all("\n".as_bytes())?;
    }
    Ok(())
}

#[never_panics]
#[unconfined]
fn count(mut entries: ReadDir) -> usize {
    let mut count: usize = 0;
    while let Some(Ok(_)) = entries.next() {
        count = count.saturating_add(1);
    }
    count
}

#[unconfined]
fn main() -> u8 {
    let Ok(entries) = fs::read_dir(LISTED) else {
        return 1;
    };
    if count(entries) == 1 && list().is_ok() { 0 } else { 1 }
}
