// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dropping an `Option` or a `Result` asks only about what it holds.

#![total]

pub struct Fuse {
    pub is_lit: bool,
}

impl Drop for Fuse {
    fn drop(&mut self)
        total_if { self.is_lit ≡ false }
        panics_only_if { self.is_lit ≡ true }
    {
        if self.is_lit {
            panic!();
        }
    }
}

pub fn holds_no_fuse(byte: u8) {
    let _result: Result<u8, Fuse> = Ok(byte);
    let _option: Option<Fuse> = None;
    let _both: Option<Result<u8, Fuse>> = Some(Ok(byte));
}

pub fn holds_a_safe_one() {
    let _result: Result<u8, Fuse> = Err(Fuse { is_lit: false });
}

pub fn needs_no_goal<T: Drop>(_it: Result<Option<T>, u8>) {}

pub async fn nor_in_a_future<T: Drop>(_it: Option<T>, _boxed: Box<T>) {}
