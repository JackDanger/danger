// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One stream writes a file, seeks in it and reads it.

#![dialect(Rust)]

use std::env;
use std::fs::OpenOptions;
use std::fs::logged::Accessor;
use std::io::{self, Read, Seek, SeekFrom, Write};

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .open("file")?;
    let mut stream = Accessor::new(file);
    stream.write_all(b"abcde")?;
    print!("{} ", stream.stream_position()?);

    let mut text = String::new();
    print!("{} ", stream.seek(SeekFrom::End(-2))?);
    stream.read_to_string(&mut text)?;
    print!("{text} {} ", stream.seek(SeekFrom::Start(1))?);

    let mut two = [0; 2];
    stream.read_exact(&mut two)?;
    stream.seek_relative(1)?;
    print!("{} {} ", str::from_utf8(&two).unwrap(), stream.stream_position()?);

    text.clear();
    stream.rewind()?;
    stream.read_to_string(&mut text)?;
    println!("{text}");
    println!("{:?}", stream.seek(SeekFrom::Current(-6)).unwrap_err().raw_os_error());
    Ok(())
}
