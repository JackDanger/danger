// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::{env, fs, io};

fn removed_while_listed() -> io::Result<()> {
    fs::create_dir("gone")?;
    let mut entries = fs::read_dir("gone")?;
    fs::remove_dir("gone")?;
    println!("{:?}", entries.next());
    Ok(())
}

fn replaced_while_listed() -> io::Result<()> {
    fs::create_dir("logs")?;
    fs::write("logs/today", "1")?;
    let entry = fs::read_dir("logs")?.next().unwrap()?;

    fs::rename("logs", "old")?;
    fs::create_dir("logs")?;
    fs::write("logs/today", "22222")?;
    println!("{entry:?} {}", entry.metadata()?.len());
    Ok(())
}

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    removed_while_listed()?;
    replaced_while_listed()
}
