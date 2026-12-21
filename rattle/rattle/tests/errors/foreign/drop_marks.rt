// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[rust_path = "a"]
extern "Rust" {
    type Marked;
}

unsafe impl Drop for Marked {
    #[inline]
    fn drop(&mut self);
}
