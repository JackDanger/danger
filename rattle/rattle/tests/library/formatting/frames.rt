// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A print takes little of its caller's frame, even with the baseline generator.

#![dialect(Rust)]

macro_rules! four_times {
    ($it:expr) => {{ $it; $it; $it; $it; }};
}

fn descend(depth: u64, shown: u64) {
    if depth == shown {
        four_times!(four_times!(println!("{} {depth}", shown)));
    }
    if depth > 0 {
        descend(depth - 1, shown);
    }
}

fn main() {
    descend(1000, core::hint::black_box(2000));
}
