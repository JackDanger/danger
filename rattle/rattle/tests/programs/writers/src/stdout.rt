// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file as a resource.

use crate::write::Write;
use core::marker::Owns;
use std::io::{self, Errno};

/// It owns the program's log of system calls, and its value is what those wrote to file 1.
pub struct Stdout {}

unsafe impl Owns for Stdout {
    ghost Value = { specs.Taken };
    ghost decode = { specs.decode_taken };
    ghost definition = { specs.stdout_definition };
}

impl Write for Stdout {
    ghost written = { λ it. it };
    ghost Allows = { λ bytes. specs.IsStartOf bytes specs.greetings };

    fn write(&mut self, bytes: &[u8]) -> Result<usize, Errno> {
        io::write(1, bytes)
    }
}
