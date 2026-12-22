// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The panic's text goes to the output.

#![dialect(Rust)]

use std::fmt::{self, Display, Formatter};
use std::os::linux;

struct Failing;

impl Display for Failing {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result {
        Err(fmt::Error)
    }
}

fn main() {
    unsafe { linux::dup2(1, 2) };
    Failing.to_string();
}
