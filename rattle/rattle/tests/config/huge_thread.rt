// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linux refuses this stack.

mod recursion;

use recursion::descend;
use std::thread;

fn main() -> u8 {
    thread::spawn_with_stack(0xffff_ffff_ffff_ffff, || descend(1)).join()
}
