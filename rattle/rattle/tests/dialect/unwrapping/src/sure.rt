// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An unconfined crate's `unwrap` and `expect` print, and are still proved to return.

#[total]
#[never_panics]
pub fn one() -> u8
    ensures { result ≡ 1 }
{
    Ok::<u8, u8>(1).unwrap()
}

#[total]
#[never_panics]
pub fn two() -> u8
    ensures { result ≡ 2 }
{
    Some(Err::<u8, u8>(2).unwrap_err()).expect("a number")
}
