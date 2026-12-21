// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `into_raw` gives is what `from_raw` needs.

#![total]

use std::ffi::CString;

pub fn round_trip(text: CString) -> CString
    ensures { result ≡ text }
{
    unsafe { CString::from_raw(text.into_raw()) }
}
