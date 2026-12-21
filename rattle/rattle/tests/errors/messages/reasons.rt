// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each message says what is wrong.

#[derive(Drop)]
struct Marked<const LEVEL: i8, const IS_ON: bool, const MARK: char>;

fn constants() -> u8 {
    Marked::<-1, true, 'a'>
}

fn alternatives(pair: (u8, u8)) {
    let ((mut _kept, 5) | (_, _kept)) = pair;
}

fn escape() -> &'static str {
    "\q"
}

fn large() -> u128 {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000
}

fn main() {}
