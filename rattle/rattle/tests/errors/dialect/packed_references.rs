// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[repr(packed)]
struct Header {
    kind: u8,
    length: u32,
}

#[repr(C, packed(2))]
struct Two {
    small: u16,
    large: u64,
}

fn main() {
    let header = Header { kind: 1, length: 2 };
    let kind = &header.kind;
    let length = &header.length;
    let two = Two { small: 3, large: 4 };
    let small = &two.small;
    let large = &two.large;
    let copied = header.length;
    let raw = &raw const header.length;
    let _ = (kind, length, small, large, copied, raw);
}
