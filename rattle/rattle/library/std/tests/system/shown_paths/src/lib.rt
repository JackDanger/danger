// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total code can show a path, or other text that may not be UTF-8.

#![total]
#![never_panics]

use std::env::VarError;
use std::ffi::{CString, OsString};
use std::fmt::{self, Formatter};
use std::path::{Path, PathBuf};

#[derive(Debug)]
pub enum Failure {
    Missing(PathBuf),
    Stray { argument: OsString },
    Foreign(CString),
    Unset(VarError),
}

pub fn show(path: &Path, f: &mut Formatter<'_>) -> fmt::Result {
    write!(f, "{} {path:?}", path.display())
}

pub fn repaired(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}
