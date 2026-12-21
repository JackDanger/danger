// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 22

#![dialect(Rust)]

fn main() -> u8 {
    let (wide, nan) = (0x0123_4567_89ab_cdef_0011_2233_4455_6677u128, f64::from_bits(0x7ff8 << 48));
    let (half, third) = (0.5f32, 1.0f64 / 3.0);
    let mut bytes = *b"abcdef";
    bytes.copy_within(0..4, 2);
    let answers = [
        wide << 4 == 0x1234_5678_9abc_def0_0112_2334_4556_6770,
        wide << 68 == 0x0112_2334_4556_6770 << 64,
        wide >> 4 == 0x0012_3456_789a_bcde_f001_1223_3445_5667,
        wide >> 68 == 0x0012_3456_789a_bcde,
        wide / (1 << 100) == 0x12_3456,
        wide / 1000 * 1000 + wide % 1000 == wide,
        -7i128 / 2 == -3,
        -1i8 < 1 && 255u8 > 1,
        0u32.trailing_zeros() == 32 && 8u64.trailing_zeros() == 3,
        0u16.leading_zeros() == 16 && 8u64.leading_zeros() == 60,
        half + half == 1.0 && half - 2.0 == -1.5,
        third * 3.0 == 1.0,
        nan != nan,
        !(nan == nan),
        half != 0.25 && !(half != half),
        0.0 == -0.0f64,
        half as f64 == 0.5,
        (third as f32).to_bits() == 0x3eaa_aaab,
        &bytes == b"ababcd",
        "abc" < "abd",
        "b" > "abc",
        [7u8; 100][99] == 7,
    ];
    answers.iter().filter(|it| **it).count() as u8
}
