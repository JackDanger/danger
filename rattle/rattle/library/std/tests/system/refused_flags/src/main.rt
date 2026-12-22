// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The logic allows no open with these flags.

#![dialect(Rust)]

use std::fs::OpenOptions;
use std::os::unix::fs::OpenOptionsExt;

const O_ASYNC: i32 = 0o20000;
const O_DIRECT: i32 = 0o40000;

fn main() {
    for flags in [0, O_ASYNC, O_DIRECT, -1] {
        let opened = OpenOptions::new()
            .read(true)
            .custom_flags(flags)
            .open("/dev/null");
        println!("{:?}", opened.err().map(|error| error.kind()));
    }
}
