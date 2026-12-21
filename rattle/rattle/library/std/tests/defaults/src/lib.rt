// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what `default` gives.

use core::time::Duration;
use std::ffi::CString;
use std::io::Cursor;
use std::path::PathBuf;

#[partial]
pub fn nothing() -> (u64, u64, usize, bool)
    ensures { result ≡ (0, 0, 1, false) }
{
    let text = CString::default();
    (
        Duration::default().as_secs(),
        Cursor::<Vec<u8>>::default().position(),
        text.as_bytes_with_nul().len(),
        PathBuf::default().pop(),
    )
}
