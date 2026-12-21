// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures whose headers have another closure's type.

// The function's implied bound is on the first closure's type, though its contract doesn't ask for it.
pub fn advance<'a>(list: &[&'a u8]) {
    let mut stream = list.iter().map(|it| **it);
    let mut step = || {
        Some(&mut stream).map(|rest| {
            rest.next();
            rest
        });
    };
    step();
}

fn once<F: FnOnce() -> usize + Unconditional + Drop>(work: F) -> usize {
    work()
}

// The second closure's drop passes on a bound whose lifetime may have ended.
pub fn count_later<'a, I: Iterator<Item = &'a u8> + Drop>(items: I) -> usize {
    let same = items.map(|it| it);
    once(|| same.count())
}
