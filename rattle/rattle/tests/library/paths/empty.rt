// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::fs::FileExt;

fn show(answer: io::Result<usize>) {
    match answer {
        Ok(count) => println!("{}", count),
        Err(error) => println!("{:?}", error.raw_os_error()),
    }
}

fn main() -> io::Result<()> {
    std::env::set_current_dir(std::env::args().nth(1).unwrap())?;
    fs::write("file", "text")?;

    let mut reader = File::open("file")?;
    show(reader.read(&mut []));
    show(reader.write(&[]));
    show(reader.read_at(&mut [], 1));
    show(reader.write_at(&[], 1));

    let mut writer = File::create("file")?;
    show(writer.read(&mut []));
    show(writer.write(&[]));
    show(writer.read_at(&mut [], 1));
    show(writer.write_at(&[], 1));
    Ok(())
}
