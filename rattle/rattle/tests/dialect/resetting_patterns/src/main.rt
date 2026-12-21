// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&`, `mut` and `ref` end a pattern's borrowing. The status is 0 if each binds as it should.

#![dialect(Rust)]

fn main() -> u8 {
    let mut triple = (1u8, &2u8, 3u8);

    let (first, &second, ref third) = &triple;
    let sum: u8 = *first + second + *third;

    let (mut copy, _, ref mut last) = &mut triple;
    copy += 10;
    *last += 1;

    (sum != 6 || copy != 11 || triple.0 != 1 || triple.2 != 4) as u8
}
