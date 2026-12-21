// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's derive reads its helper attributes.

use describe::Coded;

#[derive(Clone, Coded, Copy)]
#[base = 8]
enum Fault {
    /// Full.
    #[code(1)]
    Full,
    #[code(2)]
    Closed,
}

#[derive(Coded, Drop)]
struct Other(#[code] u8);

fn main() {
    assert!(Fault::Full.code() == 9 && Fault::Closed.code() == 10);
    assert!(Fault::Full.doc() == " Full." && Fault::Closed.doc().is_empty());
    assert!(Other(3).code() == 3);
}
