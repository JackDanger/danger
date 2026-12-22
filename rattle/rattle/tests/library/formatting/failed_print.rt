// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The panic's text goes where the output went.

#![dialect(Rust)]

use std::io;
use std::os::fd::AsRawFd;
use std::os::linux;

fn main() -> io::Result<()> {
    let (reader, writer) = io::pipe()?;
    drop(reader);
    unsafe { linux::dup2(1, 2) };
    unsafe { linux::dup2(writer.as_raw_fd() as u32, 1) };
    println!("lost");
    Ok(())
}
