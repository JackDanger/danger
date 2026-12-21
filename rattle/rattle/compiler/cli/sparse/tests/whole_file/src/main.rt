// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a file as the compiler writes an executable: under another name, with a hole, and then it renames it.

#![targets("x86_64-linux")]
#![never_panics]

use object::{Rope, Run};
use std::fs::File;
use std::io;

fn contents() -> Rope
    ensures { result ≡ specs.contents }
{
    let mut rope = Rope::new();
    rope.push_run(Run::new(vec![7], 5000));
    rope.push(vec![9]);
    rope
}

fn replace() -> io::Result<u8>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.AllExpected io.log }
{
    let mut file = File::create("new")?;
    sparse_file::write_rope(&mut file, &contents())?;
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
