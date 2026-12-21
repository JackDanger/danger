// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The default stack would do, but the thread asks for less.

mod recursion;

use recursion::descend;
use std::thread;

fn main() -> u8 {
    thread::spawn_with_stack(512 << 10, || descend(40_000)).join()
}
