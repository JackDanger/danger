// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::File;
use std::io::{self, Write};
use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};

fn main() -> io::Result<()> {
    let mut first = File::from(io::stdout().as_fd().try_clone_to_owned()?);
    let mut second = first.try_clone()?;
    writeln!(first, "distinct: {}", second.as_raw_fd() > 2)?;

    let freed = first.as_raw_fd();
    drop(first);
    writeln!(second, "the clone stays open")?;

    let descriptor = second.into_raw_fd();
    let mut third = unsafe { File::from_raw_fd(descriptor) };
    writeln!(third, "so does a raw descriptor")?;

    let owned = OwnedFd::from(third);
    println!("kept: {}", owned.as_raw_fd() == descriptor);
    println!("the first was closed: {}", owned.try_clone()?.as_raw_fd() == freed);
    Ok(())
}
