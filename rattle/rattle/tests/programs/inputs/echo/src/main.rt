// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints each of its arguments on a line.

#![never_panics]

use std::env::{self, Args};
use std::io;

const OUTPUT: u32 = 1;

fn lines(mut arguments: Args) -> Vec<u8>
    ensures { result ≡ specs.lines arguments }
{
    let mut text = Vec::new();
    while let Some(argument) = arguments.next_bytes() {
        text.extend_from_slice(argument);
        text.push(b'\n');
    }
    text
}

/// A write may take only some of the bytes.
fn print(text: &[u8]) -> u8
    requires io { [] ≡ io.old }
    always io { specs.Own (specs.Printing text.now) io.log }
    ensures io { specs.Exits text.now result io.new }
{
    let mut bytes = text;
    while bytes.len() > 0 {
        match io::write(OUTPUT, bytes) {
            Ok(written) => bytes = bytes.split_at(written).1,
            Err(_) => return 1,
        }
    }
    0
}

#[never_panics]
fn main() -> u8
    always io { specs.Own (specs.Printing (specs.echoed this-call.inputs.arguments)) io.log }
    ensures io { specs.Exits (specs.echoed this-call.inputs.arguments) result (specs.all_calls io.log) }
{
    let mut arguments = env::args();
    let _path = arguments.next_bytes();
    let text = lines(arguments);
    print(text.as_slice())
}
