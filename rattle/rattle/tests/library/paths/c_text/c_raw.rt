// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A C string that is handed out as a pointer, and taken back.

use std::ffi::{CStr, CString};

fn main() {
    for (len, spare) in [(0, 0), (1, 0), (7, 1), (8, 100), (100, 5000), (5000, 1), (300_000, 300_000)] {
        let mut bytes = Vec::with_capacity(len + 1 + spare);
        bytes.resize(len, b'a');
        let raw = CString::new(bytes).unwrap().into_raw();
        let text = unsafe {
            if len > 0 {
                *raw = b'b' as _;
            }
            let seen = CStr::from_ptr(raw).count_bytes();
            (seen, CString::from_raw(raw))
        };
        println!("{} {} {:?}", text.0, text.1.as_bytes().len(), text.1.as_bytes().first());
    }
    println!("{:?}", unsafe { CString::from_vec_with_nul_unchecked(b"ok\0".to_vec()) });
}
