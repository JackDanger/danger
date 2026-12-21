// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a scene from standard input, and writes its picture to standard output.
//!
//! Only the contract of `main` has to be read, with the `specs/` that it names.

#![never_panics]

mod files;

use crate::files::{Bytes, ppm};
use std::io;

ghost { from Rattle.claim.specs use Exits, Failed, Moved, Reading, Runs };
ghost { from Rattle.std.specs.System.Io use Own, all_calls };

const INPUT: u32 = 0;
const OUTPUT: u32 = 1;

#[never_panics]
fn main<level l>() -> u8
where
    l >= 1,
    logic l
    always io { Own Runs io.log }
    ensures io { Exits result (all_calls io.log) }
{
    let Some(input) = read_all() else { return 1 };
    let scene = Bytes { rest: &input }.scene();
    let output = ppm(&scene, &fast::render(&scene));
    let mut rest = output.as_slice();
    while !rest.is_empty() {
        let Ok(count) = io::write(OUTPUT, rest) else {
            return 1
        };
        rest = &rest[count..];
    }
    0
}

fn read_all() -> Option<Vec<u8>>
    requires io { [] ≡ io.old }
    always io { Own Reading io.log }
    ensures io { elim result [ Some input ↦ Moved io.new input [] | None ↦ Failed io.new ] }
{
    let (mut input, mut buffer) = (Vec::new(), [0; 4096]);
    loop {
        let Ok(count) = io::read(INPUT, &mut buffer) else {
            return None
        };
        input.extend_from_slice(&buffer[..count]);
        if count == 0 {
            return Some(input);
        }
    }
}
