// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Answers that don't fit the first buffer.

use std::os::unix::fs::symlink;
use std::{env, fs, io};

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    for size in [1, 255, 256, 257, 1023] {
        let target = "t".repeat(size);
        symlink(&target, "link")?;
        println!("{size} {}", fs::read_link("link")?.to_str() == Some(target.as_str()));
        fs::remove_file("link")?;
    }

    let (name, mut expected) = ("d".repeat(100), env::current_dir()?);
    for _ in 0..4 {
        fs::create_dir(&name)?;
        env::set_current_dir(&name)?;
        expected.push(&name);
        println!("{}", env::current_dir()? == expected);
    }

    for index in 0..300 {
        fs::write(format!("file_{index}"), "")?;
    }
    println!("{}", fs::read_dir(".")?.count());
    Ok(())
}
