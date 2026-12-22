// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its variants use the modules of `std` that have no proofs, and so get no verdict.

#![dialect(Rust)]

use std::io::{self, Write};
use std::process::ExitCode;

fn main() -> io::Result<ExitCode> {
    let text = "hello\n";
    io::stdout().write_all(text.as_bytes())?;
    Ok(ExitCode::SUCCESS)
}
