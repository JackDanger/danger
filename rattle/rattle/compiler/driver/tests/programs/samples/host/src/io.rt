// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads and writes. An error is the negative result of the call.

#[system_call = "read"]
unsafe fn raw_read(file: u32, buffer: *mut u8, size: usize) -> isize;

#[system_call = "write"]
unsafe fn raw_write(file: u32, bytes: *const u8, size: usize) -> isize;

pub fn read(file: u32, buffer: &mut [u8]) -> Result<usize, isize> {
    let size = buffer.len();
    count_of(unsafe { raw_read(file, buffer.as_mut_ptr(), size) })
}

pub fn write(file: u32, bytes: &[u8]) -> Result<usize, isize> {
    count_of(unsafe { raw_write(file, bytes.as_ptr(), bytes.len()) })
}

fn count_of(result: isize) -> Result<usize, isize> {
    if result < 0 {
        Err(result)
    } else {
        Ok(result as usize)
    }
}
