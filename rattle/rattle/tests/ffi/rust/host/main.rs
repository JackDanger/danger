// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "C" {
    safe fn triangle(count: u64) -> u64;

    safe fn root_on_a_thread(value: u64) -> u64;
}

fn main() {
    assert_eq!(root_on_a_thread(49), 10);
    assert_eq!(std::thread::spawn(|| triangle(100)).join().unwrap(), 5050);
}
