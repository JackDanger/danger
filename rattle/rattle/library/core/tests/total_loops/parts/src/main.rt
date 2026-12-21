// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that count a text's parts, or take one of its lines, with no proof by hand.
#![total]

fn line(text: &str, index: usize) -> Option<&str> {
    text.lines().nth(index)
}

fn parts(text: &str) -> [usize; 4] {
    [
        text.split(',').count(),
        text.matches("ab").count(),
        text.rsplitn(2, ',').count(),
        text.split_whitespace().count(),
    ]
}

#[partial]
fn main() -> u8 {
    let is_right = line("a\nb\r\n", 1) == Some("b")
        && line("a\nb\r\n", 2) == None
        && parts("ab, c,ab") == [3, 2, 2, 2];
    if is_right { 0 } else { 1 }
}
