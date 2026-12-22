// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its limit on addresses is too low if each reader maps its own pages.

#![dialect(Rust)]

use std::io::BufReader;

fn main() {
    let mut readers = Vec::new();
    for _ in 0..8000 {
        readers.push(BufReader::new(std::io::empty()));
    }
    assert!(readers[7999].capacity() == 8192);
}
