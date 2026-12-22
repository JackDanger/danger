// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Debug, Formatter};

/// Says when it is shown, since the test sees only standard output.
struct Loud;

impl Debug for Loud {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        println!("the error is shown");
        f.write_str("Loud")
    }
}

fn main() {
    println!("{} {}", Option::expect(Some(1), "none"), "2".parse::<u8>().expect("no number"));
    println!("{}", "x".parse::<u8>().expect_err("a number"));
    Err::<(), Loud>(Loud).expect("this panics");
}
