// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints the first line of its input, which it reads through a buffer.

use std::fs::logged::{Printer, Scanner};
use std::io::{self, BufRead, BufReader, Write};

fn head() -> io::Result<()>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.Plain io.log }
    ensures io { result ≡ Ok tt → specs.Ended this-call.ends }
{
    let mut input = BufReader::new(Scanner::new(io::stdin_session()));
    let mut output = Printer::new(io::stdout_session());
    let mut line = Vec::new();
    input.read_until(b'\n', &mut line)?;
    output.write_all(&line)?;
    input.into_inner().into_inner().end();
    output.into_inner().end();
    Ok(())
}

fn main() -> u8
    always io { specs.Kept specs.Plain io.log }
    ensures io { result ≡ 0 → specs.PrintedFirstLine io.log }
{
    match head() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
