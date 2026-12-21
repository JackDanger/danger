// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[rustc_legacy_const_generics(1)]
fn shifted<const BITS: u32>(value: u32) -> u32 {
    value << BITS
}

const THREE: u32 = 3;

fn main() {
    let bits = 3;
    shifted(1, bits);
    shifted(1, THREE + bits);
    shifted(1, THREE);
    shifted::<3>(1);
}
