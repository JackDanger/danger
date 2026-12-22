// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A name lets both impls fit one type, and one function would get both.

#![dialect(Rust)]

use keyed::{Quarry, couple, toll, weigh};

impl Quarry for Option<char> as Pit {
    type Stone = char;
}

fn main() {
    let ticket = weigh::<Pit>([None, Some('s')]);
    let receipt = toll::<Pit>('g');
    couple(ticket, receipt);
}
