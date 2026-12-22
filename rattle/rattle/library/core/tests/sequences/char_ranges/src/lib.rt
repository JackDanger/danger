// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a range of characters promises.
#![total]

pub fn second_place() -> usize
    ensures { result ≡ 0xe000 }
{
    let mut range = '\u{d7ff}'..'\u{e001}';
    range.next();
    range.start as usize
}

pub fn is_empty(first: char, last: char) -> bool
    ensures { last ≤ first → result ≡ true }
{
    (first..last).next().is_none()
}
