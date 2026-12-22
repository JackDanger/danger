// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

union Owning {
    text: String,
    number: u32,
}

fn main() {
    let owning = Owning { number: 1 };
    let _ = unsafe { owning.number };
}
