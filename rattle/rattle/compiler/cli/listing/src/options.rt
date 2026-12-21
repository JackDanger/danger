// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The options of `mir`, which are `verified`'s.

pub const USAGE: &str =
    "usage: listing mir [--library-crates NAME,...] [--threads COUNT] NAME=ROOT[,DEPENDENCY]... < SOURCES > MIR";

#[derive(Drop)]
pub struct Options {
    pub threads: usize,
    pub library_crates: &'static str,
    pub crates: Vec<&'static str>,
}

impl Options {
    pub fn parse(mut words: std::env::Args) -> Option<Self> {
        let _program = words.next_bytes();
        let _step = words.next_bytes();
        let mut options = Options {
            threads: 1,
            library_crates: "",
            crates: Vec::new(),
        };
        while let Some(word) = words.next_bytes() {
            match std::str::from_utf8(word).ok()? {
                "--library-crates" => options.library_crates = std::str::from_utf8(
                    words.next_bytes()?,
                ).ok()?,
                "--threads" => options.threads = std::str::from_utf8(words.next_bytes()?)
                    .ok()?
                    .parse()
                    .ok()?,
                other => options.crates.push(other),
            }
        }
        if options.threads > 0 {
            Some(options)
        } else {
            None
        }
    }
}
