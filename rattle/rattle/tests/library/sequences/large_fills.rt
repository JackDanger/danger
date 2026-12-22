// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A fill takes no more stack than a few of its elements do.

const BYTES: usize = 65536;

fn main() {
    let mut all = vec![[1u8; BYTES]; 16];
    all.fill([2; BYTES]);
    all.resize(40, [3; BYTES]);
    std::process::exit(i32::from(all[15][0] * 10 + all[39][BYTES - 1]));
}
