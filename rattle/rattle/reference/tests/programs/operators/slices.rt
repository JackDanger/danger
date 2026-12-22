// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 167

fn f(s: &[u8]) -> u8 { match s { [] => 1, [x] => *x, [a, 7] => *a + 100, [a, .., 9] => *a + 50, [_, rest @ ..] => f(rest) + 2 } }
fn test() -> u8 { f(&[]) + f(&[3]) + f(&[1, 7]) + f(&[2, 0, 0, 9]) + f(&[1, 2, 3, 4]) }
fn main() -> u8 { test() }
