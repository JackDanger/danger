// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Cow`'s reference decides its owner.

#![dialect(Rust)]

use std::borrow::Cow;

fn main() -> u8 {
    let number = Cow::Borrowed(&1u32);
    matches!(number, Cow::Owned(_)) as u8
}
