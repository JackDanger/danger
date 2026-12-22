// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! C string literals.

use std::ffi::{CStr, CString};

const NAME: &CStr = c"name";
static GREETING: &CStr = c"hello";

macro_rules! both {
    ($text:literal) => {
        ($text, c"in a rule")
    };
}

fn longer<'a>(one: &'a CStr, other: &'a CStr) -> &'a CStr {
    if one.count_bytes() > other.count_bytes() { one } else { other }
}

fn main() {
    println!("{:?} {:?} {:?}", c"", NAME, GREETING);
    println!("{:?}", c"\x80\xff\u{e9}é\n\"\\".to_bytes_with_nul());
    println!("{:?} {:?}", cr"\x00\", cr#"a"b"#);
    println!("{:?}", c"two \
                       lines");
    println!("{:?}", both!(c"an argument"));

    let owned = CString::new("owned").unwrap();
    println!("{:?} {}", longer(&owned, c"a"), owned.as_c_str() == c"owned");
    let (c, cr) = ("c", 'r');
    println!("{c}{cr}");
}
