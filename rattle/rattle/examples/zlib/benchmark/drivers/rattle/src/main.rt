// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The driver for this example's own codec. `../../README.md` says what a driver does.
//! It may abort when memory runs out.

use codec::{deflate, inflate};
use std::env;
use std::fs::File;
use std::io::{self, Read, Write};
use std::time::Instant;

const ROOM: usize = 1 << 26;

fn code(task: &str, level: u8, input: &[u8], output: &mut [u8]) -> usize {
    assert!(zip::compress_bound(input.len()) <= output.len());
    match task {
        "compress-zlib" => zip::compress(input, level, output),
        "decompress-zlib" => zip::decompress(input, output).unwrap(),
        "compress-raw" => deflate(input, level, output),
        _ => inflate(input, output).unwrap().0,
    }
}

#[unconfined]
fn main() {
    let mut arguments = env::args().skip(1);
    let task = arguments.next().unwrap();
    let level: u8 = arguments.next().unwrap().parse().unwrap();

    // Only a fresh process, which has one file, leaves the output's pages for the call to touch.
    let mut input = Vec::with_capacity(ROOM);
    let mut output = Vec::zeroed(ROOM);
    if env::args().nth(5).is_some() {
        output.fill(1);
    }

    // `time-batch.js` puts files to warm up on first, and repeats the whole process.
    while let (Some(_size), Some(path)) = (arguments.next(), arguments.next()) {
        input.clear();
        File::open(&path).unwrap().read_to_end(&mut input).unwrap();
        let start = Instant::now();
        let written = code(&task, level, &input, &mut output);
        let time = start.elapsed();
        io::stdout()
            .write_all(output.get(..written).unwrap())
            .unwrap();
        eprintln!("{} {written}", time.as_nanos());
    }
}
