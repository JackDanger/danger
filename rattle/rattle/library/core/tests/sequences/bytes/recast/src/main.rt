// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proved callers of the functions that read bytes as a type.

use core::mem;

#[total]
fn signed(value: u32) -> i32
    requires { value < 2147483648 }
{
    unsafe { mem::transmute(value) }
}

#[total]
fn signed_copy(value: &u32) -> i32 {
    unsafe { mem::transmute_copy(value) }
}

#[total]
fn nothing() -> u64
    ensures { result ≡ 0 }
{
    unsafe { mem::zeroed() }
}

fn main() -> u8 {
    if signed(7) == 7 && signed_copy(&u32::MAX) == -1 && nothing() == 0 {
        42
    } else {
        1
    }
}
