// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Where a C string ends, at each length and place, and what `CString::new` takes.

use std::ffi::{CStr, CString, FromBytesWithNulError};

fn through_a_bound<T: Into<Vec<u8>>>(text: T) -> Option<CString> {
    CString::new(text).ok()
}

struct Name(u8);

impl From<Name> for Vec<u8> {
    fn from(name: Name) -> Vec<u8> {
        vec![name.0; 2]
    }
}

fn main() {
    let mut wrong = 0;
    for len in 0..=70 {
        let mut bytes = vec![0x80u8; len];
        let made = CString::new(&bytes[..]).unwrap();
        wrong += (made.as_bytes() != bytes || made.as_bytes_with_nul().len() != len + 1) as u32;
        wrong += (CString::new(bytes.clone()).unwrap() != made || made.clone().into_bytes() != bytes) as u32;
        wrong += (made.count_bytes() != len || made.is_empty() != (len == 0)) as u32;
        wrong += CStr::from_bytes_until_nul(&bytes).is_ok() as u32;
        wrong += (CStr::from_bytes_with_nul(&bytes) != Err(FromBytesWithNulError::NotNulTerminated)) as u32;

        for place in 0..len {
            bytes[place] = 0;
            bytes[len - 1] = 0;
            let (borrowed, owned) = (CString::new(&bytes[..]).unwrap_err(), CString::new(bytes.clone()).unwrap_err());
            wrong += (borrowed.nul_position() != place || borrowed != owned || owned.into_vec() != bytes) as u32;
            wrong += (CStr::from_bytes_until_nul(&bytes).unwrap().to_bytes_with_nul() != &bytes[..=place]) as u32;
            wrong += match CStr::from_bytes_with_nul(&bytes) {
                Ok(text) => place + 1 != len || text.to_bytes() != &bytes[..place],
                Err(error) => error != FromBytesWithNulError::InteriorNul { position: place } || place + 1 == len,
            } as u32;
            bytes[place] = 0x80;
            bytes[len - 1] = 0x80;
        }
    }
    println!("{wrong} wrong");

    println!("{:?} {:?} {:?}", CString::new("text"), CString::new(String::from("owned")), CString::new(vec![1, 2]));
    println!("{:?} {:?} {:?}", CString::new(b"array"), CString::new([65, 66]), CString::new(Name(67)));
    println!("{:?} {:?} {:?}", through_a_bound("text"), through_a_bound(vec![0]), through_a_bound(Name(68)));
    let all: Result<Vec<CString>, _> = ["a", "b"].into_iter().map(CString::new).collect();
    println!("{all:?} {:?} {:?}", CString::new::<&str>(""), CString::default());
}
