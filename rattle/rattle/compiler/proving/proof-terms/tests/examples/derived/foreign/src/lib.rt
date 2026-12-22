// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A foreign type's drop ends if its crate assumes so.

#[rust_path = "std::string"]
extern "Rust" {
    pub type String: Send;
}

unsafe impl Drop for String {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { ⊤ };
}

pub struct Named(String, u8);

impl Drop for Named {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { ⊤ };
}

pub fn finish(_text: String, _named: Named)
    total_if { ⊤ }
    panics_only_if { ⊤ }
{
}
