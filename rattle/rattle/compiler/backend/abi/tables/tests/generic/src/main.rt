// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs generic code. The exit status says which module failed.

mod layouts;
mod race;
mod thunks;

fn main() -> u8 {
    if !layouts::pass() {
        return 1;
    }
    if !thunks::pass() {
        return 2;
    }
    if !race::pass() {
        return 3;
    }
    0
}
