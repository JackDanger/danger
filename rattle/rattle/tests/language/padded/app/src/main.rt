// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's `repr(C)` struct lies in its written order. This exits with 0 if so.

use records::{Record, record};

fn main() -> u8 {
    let mut it = record();
    it.second = it.first + 2;

    let bytes = unsafe { *(&raw const it as *const [u8; 5]) };
    for index in 0..5 {
        if bytes[index] != index as u8 {
            return 1;
        }
    }
    let Record { first, second, .. } = it;
    (first != 1 || second != 3) as u8
}
