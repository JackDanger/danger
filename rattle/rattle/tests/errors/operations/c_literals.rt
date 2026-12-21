// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::ffi::CStr;

fn inner_zero() -> &'static CStr {
    c"a\0b"
}

fn zero_by_code_point() -> &'static CStr {
    c"\u{0}"
}

fn in_a_pattern(text: &CStr) -> bool {
    match text {
        c"a" => true,
        _ => false,
    }
}

fn is_no_text() -> &'static str {
    c"a"
}

fn main() {}
