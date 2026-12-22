// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 35

fn test() -> u8 {
let mut a = [4u8, 5, 6, 7]; let s: &mut [u8] = &mut a; if let [first, middle @ .., last] = s { *first = 1; middle[1] = 20; *last += middle.len() as u8; } a[0] + a[1] + a[2] + a[3]
}
fn main() -> u8 { test() }
