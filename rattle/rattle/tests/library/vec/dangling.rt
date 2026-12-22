// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! An iterator or a reader may outlast its borrow, if dropping it reads nothing there.

use std::io::{BufReader, Cursor};

fn main() -> u8 {
    let mut bytes = [1u8];
    let _rest = vec![&bytes].into_iter();
    let _reader = BufReader::new(Cursor::new(&bytes[..]));
    bytes[0] = 0;
    bytes[0]
}
