// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A C string that is read from a pointer.

use std::ffi::{CStr, CString};

fn main() {
    for len in [0, 1, 7, 8, 9, 100] {
        let text = CString::new(vec![0xe9u8; len]).unwrap();
        let found = unsafe { CStr::from_ptr(text.as_ptr()) };
        println!("{} {}", found.count_bytes(), found == text.as_c_str());
    }

    let bytes = b"first\0second\0";
    let (first, second) = unsafe { (CStr::from_ptr(bytes.as_ptr().cast()), CStr::from_ptr(bytes[6..].as_ptr().cast())) };
    println!("{first:?} {second:?} {:?}", unsafe { CStr::from_bytes_with_nul_unchecked(&bytes[6..]) });
}
