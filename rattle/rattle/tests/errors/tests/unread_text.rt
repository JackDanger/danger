// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// No pass reads an item that is only for tests. By its braces alone, each of these would end early.

#[cfg(test)]
const FIRST: u8 = { fn a() { prove! { -- }} 1 };

#[cfg(test)]
fn second(bytes: [u8; { fn b() { prove! { -- }} 1 }]) {}

#[cfg(test)]
unsafe extern "C" { fn third() { prove! { -- }} }

#[cfg(test)]
mod tests {
    unsafe extern "C" { macro_rules! fourth { ` } }

    #[test]
    fn fifth() { type Inner = [u8; { fn c() { prove! { -- }} 1 }]; }
}
