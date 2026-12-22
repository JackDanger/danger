// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads an expression, and writes an executable. This crate is proved safe, and has no contracts.

mod parse;

use exprc::compile;
use parse::parse;
use std::io::{self, Errno};

const INPUT: u32 = 0;
const OUTPUT: u32 = 1;
const MESSAGES: u32 = 2;

const COMPILED: u8 = 0;
const BAD_SYNTAX: u8 = 1;
const IO_FAILED: u8 = 2;

#[unconfined]
fn main() -> u8 {
    let Ok(text) = read_input() else {
        return IO_FAILED;
    };
    let Some(expr) = parse(&text) else {
        let _ = write_all(MESSAGES, b"usage: echo 1 2 add 7 mul neg | cli > program\n");
        let _ = write_all(
            MESSAGES,
            b"It takes signed 64-bit integers and neg, not, add, sub, mul, and, or, xor.\n",
        );
        return BAD_SYNTAX;
    };
    match write_all(OUTPUT, &compile(expr)) {
        Ok(()) => COMPILED,
        Err(_) => IO_FAILED,
    }
}

#[unconfined]
fn read_input() -> Result<Vec<u8>, Errno> {
    let mut text = Vec::new();
    let mut buffer = [0; 4096];
    loop {
        let count = io::read(INPUT, &mut buffer)?;
        if count == 0 {
            return Ok(text);
        }
        text.extend_from_slice(&buffer[..count]);
    }
}

/// A write may take only some of the bytes.
#[unconfined]
fn write_all(file: u32, mut bytes: &[u8]) -> Result<(), Errno> {
    while bytes.len() > 0 {
        let written = io::write(file, bytes)?;
        bytes = &bytes[written..];
    }
    Ok(())
}
