// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(sum: u128, value: u128) -> u128 {
    sum.wrapping_mul(0x1_0000_0000_0000_0000_0000_013b) ^ value
}

// Each method on the bits of 128-bit integers, at every single bit, run of bits and amount.
fn main() {
    let mut values = vec![0, u128::MAX, 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210];
    for place in 0..128 {
        values.extend([1u128 << place, u128::MAX << place, u128::MAX >> place, !(1u128 << place)]);
    }

    let mut sums = [0u128; 12];
    for &value in &values {
        let signed = value as i128;
        let counts = [value.count_ones(), value.leading_zeros(), value.trailing_zeros()];
        let others = [signed.count_zeros(), signed.leading_ones(), signed.trailing_ones()];
        for (sum, count) in sums.iter_mut().zip(counts.into_iter().chain(others)) {
            *sum = mix(*sum, count as u128);
        }
        sums[6] = mix(sums[6], value.swap_bytes());
        sums[7] = mix(sums[7], value.reverse_bits());
        sums[8] = mix(sums[8], u128::from_be_bytes(value.to_le_bytes()));
        sums[9] = mix(sums[9], i128::from_le_bytes(signed.to_be_bytes()) as u128);
        for amount in [0, 1, 63, 64, 65, 127, 128, 129, 200, u32::MAX] {
            sums[10] = mix(sums[10], value.rotate_left(amount));
            sums[11] = mix(sums[11], signed.rotate_right(amount) as u128);
        }
    }
    for sum in sums {
        println!("{sum:032x}");
    }
}
