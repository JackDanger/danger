// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A C string keeps its bytes as it passes between a vector, a `CString` and a `Cow`.

#![total]
#![never_panics]

use std::ffi::{CStr, CString, CowCStr};

pub fn gets_the_vector_back(bytes: Vec<u8>) -> Vec<u8>
    ensures { result ≡ bytes }
{
    match CString::from_vec_with_nul(bytes) {
        Ok(text) => text.into_bytes_with_nul(),
        Err(error) => error.into_bytes(),
    }
}

pub fn accepts_a_last_zero(bytes: Vec<u8>) -> bool
    requires { bytes ≡ [ 7, 0 ] }
    ensures { result ≡ true }
{
    CString::from_vec_with_nul(bytes).is_ok()
}

pub fn refuses_an_earlier_zero(bytes: Vec<u8>) -> usize
    requires { bytes ≡ [ 0, 7, 0 ] }
    ensures { result ≡ 3 }
{
    match CString::from_vec_with_nul(bytes) {
        Ok(_) => 0,
        Err(error) => error.as_bytes().len(),
    }
}

pub fn through_a_borrowed_cow(text: &CStr) -> CString
    ensures { result ≡ text.now }
{
    CowCStr::from(text).into_owned()
}

pub fn through_a_lent_owner(text: &CString) -> CString
    ensures { result ≡ text.now }
{
    CString::from(CowCStr::from(text))
}

pub fn through_an_owned_cow(text: CString) -> CString
    ensures { result ≡ text }
{
    CString::from(CowCStr::from(text))
}
