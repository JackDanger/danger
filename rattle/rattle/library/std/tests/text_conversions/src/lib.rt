// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What text and paths are made from.

use std::borrow::CowStr;
use std::ffi::{CString, OsString};
use std::path::PathBuf;

fn path_of(text: &str) -> OsString
    ensures { result ≡ text.now }
{
    PathBuf::from(String::from(text)).into_os_string()
}

fn parsed(text: &str) -> bool
    ensures { result ≡ true }
{
    text.parse::<PathBuf>().is_ok() && text.parse::<OsString>().is_ok()
}

fn without_zero(text: CString) -> Vec<u8>
    ensures { result ++ [ 0 ] ≡ text }
{
    Vec::from(text)
}

#[partial]
fn added<'a>(start: CowStr<'a>, more: &'a str) -> usize
    ensures { more.now ≡ [ 97 ] → 0 < result }
{
    (start + more).len()
}

fn extended(text: &mut String, more: &str)
    ensures { text.new ≡ text.old ++ more.now }
{
    Extend::extend_one(text, more);
}
