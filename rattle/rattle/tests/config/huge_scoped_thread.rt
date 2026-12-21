// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linux refuses this stack.

use std::thread;

fn main() -> u8 {
    thread::scope(|scope| {
        scope.spawn_with_stack(0xffff_ffff_ffff_ffff, || {});
        0
    })
}
