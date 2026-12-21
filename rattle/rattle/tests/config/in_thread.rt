// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod recursion;

use std::thread;

fn main() -> u8 {
    thread::spawn(|| recursion::descend(40_000)).join()
}
