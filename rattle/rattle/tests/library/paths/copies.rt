// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::env;
use std::fs::{self, File};
use std::io::{self, Read};
use std::os::unix::fs::{PermissionsExt, symlink};

fn pattern(length: usize) -> Vec<u8> {
    (0..length).map(|index| (index * 31 % 251) as u8).collect()
}

/// Between regular files, over a longer file, and through a link.
fn regular() -> io::Result<()> {
    for length in [0, 1, 4095, 4096, 8193, 3 << 20] {
        let bytes = pattern(length);
        fs::write("source", &bytes)?;
        fs::write("target", pattern(10000))?;
        println!("{} {}", fs::copy("source", "target")?, fs::read("target")? == bytes);
    }

    fs::set_permissions("source", fs::Permissions::from_mode(0o640))?;
    symlink("source", "link")?;
    let count = fs::copy("link", "fresh")?;
    println!("{count} {}", fs::metadata("fresh")?.permissions() == fs::metadata("source")?.permissions());

    File::create("sparse")?.set_len(1 << 20)?;
    println!("{} {}", fs::copy("sparse", "target")?, fs::read("target")?.iter().all(|byte| *byte == 0));
    println!("{}", fs::copy("target", "target")?);
    Ok(())
}

/// The kernel copies only between regular files, so these bytes are read and written.
fn into_a_device() -> io::Result<()> {
    fs::write("source", pattern(20000))?;
    println!("{}", fs::copy("source", "/dev/null")?);

    let mut kept = Vec::new();
    File::open("source")?.read_to_end(&mut kept)?;
    println!("{}", kept == pattern(20000));
    Ok(())
}

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    regular()?;
    into_a_device()
}
