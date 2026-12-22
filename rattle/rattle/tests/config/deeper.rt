// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Both threads need more than the default stack.

mod recursion;

use recursion::descend;
use std::thread;

fn main() -> u8 {
    let (first, second) = thread::join(|| descend(600_000), || descend(600_000));
    first + second
}
