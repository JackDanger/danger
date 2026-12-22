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
    let numbers: Vec<u8> = ["1", "2"].iter().map(|it| it.parse()).map(Result::unwrap).collect();
    println!("{numbers:?}");
    println!("{}", "x".parse::<u8>().unwrap_err());
    Err::<(), Loud>(Loud).unwrap();
}
