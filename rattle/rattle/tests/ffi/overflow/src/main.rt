// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C that overflows a thread's stack hits the guard. This goes only a little past the end.

fn main() -> u8 {
    std::thread::spawn(|| probes::use_stack(2100)).join();
    0
}
