// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::Error;

fn main() {
    for code in [41, 58, 200, 4095, -1, i32::MAX, i32::MIN, 2] {
        let error = Error::from_raw_os_error(code);
        println!("{error}");
        println!("{error:?}");
        println!("[{error:>50}] [{error:50?}] [{error:#x?}]");
        println!("{:?} {}", error.raw_os_error(), error.to_string().len());
    }
}
