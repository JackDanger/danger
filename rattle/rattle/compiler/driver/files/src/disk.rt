// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::Files;
use std::fs;
use std::io::{self, ErrorKind};

/// The operating system's files. A proof knows nothing about what they hold.
#[derive(Clone, Copy)]
pub struct Disk;

impl Files for Disk {
    ghost files = { λ _ _. None };

    ghost is_complete = { λ _. ⊥ };

    #[partial]
    #[unconfined]
    fn read(&self, path: &str) -> io::Result<Vec<u8>> {
        fs::read(path).map_err(simplify)
    }
}

/// A directory where a file is wanted, or the reverse, counts as not found.
fn simplify(error: io::Error) -> io::Error {
    match error.kind() {
        ErrorKind::IsADirectory | ErrorKind::NotADirectory => ErrorKind::NotFound.into(),
        _ => error,
    }
}
