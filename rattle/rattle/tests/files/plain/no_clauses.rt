// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};

#[unconfined]
fn read_two(file: &mut File) -> io::Result<usize> {
    let mut two = [0; 2];
    file.read(&mut two)
}

#[unconfined]
fn run() -> io::Result<()> {
    let mut out = BufWriter::new(File::create("lines")?);
    writeln!(out, "a\nb")?;
    drop(out);

    for line in BufReader::new(File::open("lines")?).lines() {
        println!("{}", line?);
    }

    let mut file = File::open("lines")?;
    let (mut none, mut one) = ([0; 0], [0; 1]);
    println!("{}", file.metadata()?.len());
    println!("{}", file.read(&mut none)?);
    println!("{}", file.read(&mut one)?);
    println!("{}", read_two(&mut file)?);
    println!("{}", File::create("lines")?.write(&one)?);
    Ok(())
}

#[unconfined]
fn main() -> u8 {
    match run() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
