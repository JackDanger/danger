// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computing the constant lays out a type that nests 256 deep, which is more than the default limit.

use core::mem::size_of;

type Four<T> = [[[[T; 1]; 1]; 1]; 1];

type Sixteen<T> = Four<Four<Four<Four<T>>>>;

type SixtyFour<T> = Sixteen<Sixteen<Sixteen<Sixteen<T>>>>;

const SIZE: usize = size_of::<SixtyFour<SixtyFour<SixtyFour<SixtyFour<u8>>>>>();

pub fn size() -> usize {
    SIZE
}
