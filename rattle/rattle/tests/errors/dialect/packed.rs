// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[repr(packed)]
enum Packed {
    A,
}

#[repr(packed, align(4))]
struct Both(u8);

#[repr(packed(3))]
struct Odd(u8);
