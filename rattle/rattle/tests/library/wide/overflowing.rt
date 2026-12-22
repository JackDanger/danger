// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(sum: u128, value: u128, flag: bool) -> u128 {
    sum.wrapping_mul(0x1_0000_0000_0000_0000_0000_013b) ^ value ^ (flag as u128) << 77
}

// Each pair of numbers near a power of two that matters to the halves or to the sign.
fn main() {
    let mut values = Vec::new();
    for place in [0, 1, 32, 63, 64, 65, 96, 126, 127] {
        let power = 1u128 << place;
        values.extend([power - 1, power, power + 1, power.wrapping_neg(), !power]);
    }

    let mut sums = [0u128; 12];
    for &a in &values {
        for &b in &values {
            let (c, d) = (a as i128, b as i128);
            let unsigned = [
                a.overflowing_add(b),
                a.overflowing_sub(b),
                a.overflowing_mul(b),
            ];
            let signed = [
                c.overflowing_add(d),
                c.overflowing_sub(d),
                c.overflowing_mul(d),
            ];
            let checked = [c.checked_add(d), c.checked_sub(d), c.checked_mul(d)];
            let saturated = [
                c.saturating_add(d),
                c.saturating_sub(d),
                c.saturating_mul(d),
            ];
            for i in 0..3 {
                sums[i] = mix(sums[i], unsigned[i].0, unsigned[i].1);
                sums[3 + i] = mix(sums[3 + i], signed[i].0 as u128, signed[i].1);
                sums[6 + i] = mix(sums[6 + i], saturated[i] as u128, checked[i].is_some());
            }
            sums[9] = mix(sums[9], a.saturating_add(b), a.checked_add(b).is_some());
            sums[10] = mix(sums[10], a.saturating_sub(b), a.checked_sub(b).is_some());
            sums[11] = mix(sums[11], a.saturating_mul(b), a.checked_mul(b).is_some());
        }
    }
    for sum in sums {
        println!("{sum:032x}");
    }
}
