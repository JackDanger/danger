// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Inference can't choose another crate's private type, even if only that type fits.

#![dialect(Rust)]

use second::Stains;
use std::collections::LinkedList;

fn wipe<Mark>(marks: LinkedList<Mark>) -> usize
where
    LinkedList<Mark>: Stains<u32>,
{
    marks.len()
}

fn main() {
    wipe(LinkedList::new());
}
