// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same checks, on a thread that C starts.

mod checks;

unsafe extern "C" {
    safe fn call_on_new_thread(callback: extern "C" fn(u64) -> u64, argument: u64) -> u64;
}

extern "C" fn check(widest: u64) -> u64 {
    checks::run(widest as usize) as u64
}

fn main() -> u8 {
    match std::env::args().nth(1).map(|it| it.parse::<u64>()) {
        Some(Ok(widest)) => call_on_new_thread(check, widest) as u8,
        _ => 1,
    }
}
