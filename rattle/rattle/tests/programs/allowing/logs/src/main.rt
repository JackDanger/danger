// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A limit on `main` is part of the verdict. Apart from the runtime's, this program's only system calls are
//! writes to standard error, and it neither panics nor aborts for lack of heap.

use std::io;

#[unconfined]
fn main() -> u8
    spec { λ run. limited_to (λ _. call_on "write" 2) this-clauses run }
{
    let line = [b'o', b'k', b'\n'];
    match io::write(2, &line) {
        Ok(_) => 0,
        Err(_) => 1,
    }
}
