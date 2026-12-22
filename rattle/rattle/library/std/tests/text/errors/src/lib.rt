// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing one of the library's errors ends, and doesn't panic.

#![total]
#![never_panics]

use std::cell::BorrowError;
use std::ffi::NulError;
use std::io;
use std::num::{ParseFloatError, ParseIntError, TryFromIntError};
use std::str::Utf8Error;
use std::string::FromUtf8Error;

macro_rules! shown {
    ($($name:ident: $type:ty,)*) => {$(
        pub fn $name(error: &$type) -> String {
            error.to_string()
        }
    )*};
}

shown! {
    borrowed: BorrowError,
    with_nul: NulError,
    of_io: io::Error,
    of_kind: io::ErrorKind,
    no_float: ParseFloatError,
    no_integer: ParseIntError,
    out_of_range: TryFromIntError,
    not_text: Utf8Error,
    not_a_string: FromUtf8Error,
}
