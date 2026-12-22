// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proved code knows a C string literal's bytes.

#![total]

use std::ffi::CStr;

const NAME: &CStr = c"ab";
static EMPTY: &CStr = c"";

pub fn literal() -> &'static CStr
    ensures { result.now ≡ [ 97, 98, 0 ] }
{
    c"ab"
}

pub fn constant() -> &'static CStr
    ensures { result.now ≡ [ 97, 98, 0 ] }
{
    NAME
}

pub fn in_a_static() -> bool {
    EMPTY.is_empty()
}

pub trait Named {
    const NAME: &'static CStr;
}

impl Named for u8 {
    const NAME: &'static CStr = c"ab";
}

pub fn in_an_impl<T: Named>() -> bool {
    T::NAME.is_empty()
}
