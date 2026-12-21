// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::arch::x86_64::*;

#[target_feature(enable = "avx2")]
fn wide() -> u32 {
    1
}

#[target_feature(enable = "fxsr,sse,sse2")]
fn baseline() -> u32 {
    2
}

fn main() {
    wide();
    let pointer: fn() -> u32 = wide;
    pointer();
    baseline();
    let x = _mm_srli_si128::<4>(_mm_set1_epi32(1));
    let _ = _mm_slli_si128(x, 8);
    let _ = _mm256_permute4x64_epi64::<0x1b>(_mm256_set1_epi32(1));
}
