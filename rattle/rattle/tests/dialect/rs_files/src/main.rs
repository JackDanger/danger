// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `.rs` root may print, and a `.rt` file below it may have a contract.

mod native;

fn main() {
    println!("{} {}", native::ported::low_byte(300), native::same(7));
}
