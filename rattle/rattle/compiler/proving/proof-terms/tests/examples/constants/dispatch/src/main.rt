// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers in a static, a promoted value and a computed constant.

#![dialect(Rust)]

type Command = fn(&str) -> u8;

const COMMANDS: &[(&str, Command)] = &[("measure", measure), ("count", count)];

static FALLBACKS: [Option<Command>; 2] = [None, Some(measure)];

const FIRST: (Command, &str) = (first(), "");

const fn first() -> Command {
    measure
}

fn measure(name: &str) -> u8 {
    name.len() as u8
}

/// It reads the table that it is in.
fn count(_name: &str) -> u8 {
    COMMANDS.len() as u8
}

fn main() -> u8 {
    let mut total = (FIRST.0)(FIRST.1);
    for (name, command) in COMMANDS {
        total += command(name);
    }
    match FALLBACKS[1] {
        Some(command) => total + command("x"),
        None => total,
    }
}
