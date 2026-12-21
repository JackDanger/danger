// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of `env` that ask the file system.

use crate::ffi::RefOsStr;
use crate::fs::system::{PATH_BYTES, USUAL_PATH_BYTES, start_of, to_string, to_unit};
use crate::fs::{AsPath, read_link};
use crate::io::{self, Error};
use crate::os::fd::checked;
use crate::os::linux;
use crate::path::PathBuf;

const NOT_FOUND: i32 = 2;
const TOO_LONG: isize = 34;

#[partial]
#[never_panics]
#[unconfined]
pub fn current_dir() -> io::Result<PathBuf> {
    let mut usual = [0; USUAL_PATH_BYTES as usize];
    let answer = linux::getcwd(&mut usual);
    if answer != -TOO_LONG {
        return absolute(&usual, answer);
    }
    let mut longest = [0; PATH_BYTES as usize];
    let answer = linux::getcwd(&mut longest);
    absolute(&longest, answer)
}

fn absolute(buffer: &[u8], answer: isize) -> io::Result<PathBuf> {
    let bytes = start_of(buffer, checked(answer)?.saturating_sub(1));

    // Linux gives a relative path for a directory that is outside the root.
    let path = PathBuf::from(RefOsStr::from_bytes(bytes));
    if path.as_path().is_absolute() { Ok(path) } else { Err(Error::from_raw_os_error(NOT_FOUND)) }
}

#[partial]
#[never_panics]
#[unconfined]
pub fn set_current_dir<P: AsPath + Drop>(path: P) -> io::Result<()> {
    let path = to_string(path)?;
    to_unit(linux::chdir(path.as_slice()))
}

#[partial]
#[never_panics]
#[unconfined]
pub fn current_exe() -> io::Result<PathBuf> {
    read_link("/proc/self/exe")
}
