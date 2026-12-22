// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Another crate's private field could be anything.

#[repr(C)]
struct Entry(held::Id);

extern "C" fn take(entry: Entry) -> Entry {
    entry
}

fn main() {}
