// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::process::{self, ExitCode};

struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped");
    }
}

fn main() -> ExitCode {
    let _loud = Loud;
    println!("{} {}", ExitCode::from(1) == ExitCode::FAILURE, ExitCode::default() == ExitCode::SUCCESS);

    let status: u8 = "none".parse().unwrap_or_else(|error| {
        println!("{error}");
        process::exit(-249)
    });
    ExitCode::from(status)
}
