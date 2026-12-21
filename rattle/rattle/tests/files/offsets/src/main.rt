// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a file out of order, in the directory that its last argument names. It claims only that it never panics.
//! Each check gives its own status.

#![never_panics]

use std::fs::File;
use std::fs::logged::Logged;
use std::os::unix::fs::FileExt;
use std::{env, io};

const BAD_DESCRIPTOR: i32 = 9;
const INVALID_ARGUMENT: i32 = 22;

#[unconfined]
fn fails_with(code: i32, file: &File, offset: u64) -> bool {
    match file.write_all_at(&[1], offset) {
        Ok(()) => false,
        Err(error) => matches!(error.raw_os_error(), Some(found) if found == code),
    }
}

#[unconfined]
fn check(path: &str) -> io::Result<u8> {
    let mut file = File::create(path)?;
    let (one, other) = (&file, &file);
    one.write_all_at(&[4], 4)?;
    other.write_all_at(&[2, 3], 1)?;
    one.write_all_at(&[], u64::MAX)?;
    if !fails_with(INVALID_ARGUMENT, &file, u64::MAX) {
        return Ok(2);
    }

    // The position is still at the start.
    file.write(&[1])?;
    file.close()?;

    let mut file = File::open(path)?;
    if !fails_with(BAD_DESCRIPTOR, &file, 0) {
        return Ok(3);
    }
    let mut bytes = [9; 6];
    let count = file.read(&mut bytes)?;
    match (count, bytes) {
        (5, [1, 2, 3, 0, 4, _]) => Ok(7),
        _ => Ok(4),
    }
}

#[unconfined]
#[never_panics]
fn main() -> u8 {
    let Ok(mut arguments) = env::try_args() else {
        return 1;
    };
    let Some(mut path) = arguments.next_back() else {
        return 1;
    };
    path.push_str("/out");

    match check(path.as_str()) {
        Ok(status) => status,
        Err(_) => 1,
    }
}
