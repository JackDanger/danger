// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One thread asks for more than the default stack, and one for one page.

mod recursion;

use recursion::descend;
use std::thread;

fn main() -> u8 {
    let deep = thread::spawn_with_stack(128 << 20, || descend(600_000));
    let shallow = thread::spawn_with_stack(4096, || descend(1));
    deep.join() + shallow.join()
}
