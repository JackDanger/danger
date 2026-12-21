// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::{self, File};
use std::io::{self, Read, Seek, SeekFrom};

fn counting(size: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    for index in 0..size {
        bytes.push((index % 251) as u8);
    }
    bytes
}

fn main() -> io::Result<()> {
    std::env::set_current_dir(std::env::args().nth(1).unwrap())?;
    for size in [0, 1, 33, 100_000] {
        let bytes = counting(size);
        fs::write("file", &bytes)?;
        println!("{}: {}", size, fs::read("file")? == bytes);

        // A vector of just the right size doesn't grow.
        let mut file = File::open("file")?;
        let mut exact = Vec::with_capacity(size);
        println!("{} {}", file.read_to_end(&mut exact)?, exact.capacity() == size);

        let mut rest = vec![9];
        file.seek(SeekFrom::Start(1))?;
        println!("{} {:?} {:?}", file.read_to_end(&mut rest)?, rest.first(), rest.last());
    }

    let mut kept = vec![9];
    println!("{} {:?}", File::open(".")?.read_to_end(&mut kept).is_err(), kept);
    Ok(())
}
