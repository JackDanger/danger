// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait with constants. Nothing here uses its impl.

pub trait Integer {
    const DIGITS: u8;
    const BASE: u8 = 10;

    fn digits(&self) -> u8;
}

impl Integer for u8 {
    const DIGITS: u8 = 3;

    fn digits(&self) -> u8 {
        Self::DIGITS
    }
}

pub fn digits_of<T: Integer>(number: &T) -> u8 {
    number.digits()
}
