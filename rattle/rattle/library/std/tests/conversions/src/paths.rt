// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What text and paths are made from.

use std::borrow::CowStr;
use std::ffi::{CString, OsString};
use std::path::{Path, PathBuf};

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

fn replaced(path: &mut PathBuf)
    ensures { path.new.bytes ≡ [ 47 ] }
{
    Extend::extend_one(path, "/");
}

fn first_ancestor(text: &str) -> usize
    ensures { result ≡ length text.now }
{
    let Some(path) = Path::new(text).ancestors().next() else { return 0 };
    path.as_os_str().len()
}

fn has_root(text: &str) -> bool
    requires { length text.now < 100 }
{
    let path = Path::new(text);
    path.iter().any(|part| part.len() == 1) && path.ancestors().any(|above| above.has_root())
}
