// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a path's methods promise.
#![total]

use std::path::{Path, PathBuf};

pub fn joined_len() -> usize
    ensures { result ≡ 3 }
{
    Path::new("a").join("b").as_path().as_os_str().as_bytes().len()
}

pub fn replaced(base: &str) -> usize
    ensures { result ≡ 2 }
{
    let mut path = Path::new(base).to_path_buf();
    path.push("/x");
    path.as_path().as_os_str().as_bytes().len()
}

pub fn root_has_no_name() -> bool
    ensures { result ≡ true }
{
    Path::new("/").file_name().is_none()
}

pub fn empty_stays() -> bool
    ensures { result ≡ false }
{
    PathBuf::new().pop()
}

#[partial]
pub fn equal_paths_start_alike(one: &Path, other: &Path) -> bool
    ensures { result ≡ true }
{
    if one == other {
        return one.starts_with(other);
    }
    true
}
