// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[rust_path = "a"]
extern "Rust" {
    type Unvouched;
    type Claimed;
}

impl Drop for Unvouched {
    fn drop(&mut self);
}

unsafe impl Drop for Claimed {
    ghost dropped = { λ _. ⊥ };

    fn drop(&mut self);
}
