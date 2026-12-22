// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `&str` may stand in for `T`, and this would print the address of that reference.

#![dialect(Rust)]

fn address<T: ?Sized>(value: &T) -> String {
    format!("{:p}", value)
}

// This is fine.

fn sized_address<T>(value: &T) -> String {
    format!("{:p}", value)
}
