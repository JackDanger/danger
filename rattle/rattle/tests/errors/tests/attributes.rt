// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![cfg(test)]

struct Counter {
    #[cfg(test)]
    calls: u8,
}

enum Source {
    #[cfg(test)]
    Fake,
}

impl Counter {
    #[test]
    fn method() {}
}

fn outer() {
    #[test]
    fn inner() {}
}

#[cfg(test)]
#![never_panics]
fn hides_a_mark() {}
