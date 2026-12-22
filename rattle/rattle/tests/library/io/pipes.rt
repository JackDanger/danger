// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::fd::{AsRawFd, OwnedFd};
use std::thread;

fn main() -> io::Result<()> {
    let (mut reader, mut writer) = io::pipe()?;
    let text = format!("{reader:?}");
    println!("{}", text == format!("PipeReader(FileDesc(OwnedFd {{ fd: {} }}))", reader.as_raw_fd()));

    writer.write_all(b"one ")?;
    let copy = writer.try_clone()?;
    drop(writer);
    (&copy).write_all(b"two")?;
    drop(copy);
    let mut all = String::new();
    println!("{} {all}", reader.read_to_string(&mut all)?);
    println!("{}", (&reader).read(&mut [0; 4])?);

    // This is more than a pipe holds.
    let (reader, mut writer) = io::pipe()?;
    let sender = thread::spawn(move || {
        for index in 0..50000 {
            writeln!(writer, "line {index}").unwrap();
        }
    });
    let (mut count, mut last) = (0, String::new());
    for line in BufReader::new(reader).lines() {
        last = line?;
        count += 1;
    }
    let _ = sender.join();
    println!("{count} {last}");

    let (reader, mut writer) = io::pipe()?;
    drop(OwnedFd::from(reader));
    println!("{:?}", writer.write(b"lost").map_err(|error| error.kind()));
    writer.flush()
}
