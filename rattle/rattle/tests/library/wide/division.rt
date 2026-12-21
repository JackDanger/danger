// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

/// Zero, one word, two words, and the edges of each digit.
fn samples() -> Vec<u128> {
    let mut all = vec![0, 1, 2, 3, 10, u128::MAX, u128::MAX / 3, 0x8000_0000_FFFF_FFFF];
    for shift in [31, 32, 33, 63, 64, 65, 95, 96, 126, 127] {
        let power = 1u128 << shift;
        all.extend([power - 1, power, power + 1, power | power >> 1]);
    }
    let mut state = 0x1234_5678_9ABC_DEF0_0FED_CBA9_8765_4321u128;
    for shift in 0..40 {
        state = state.wrapping_mul(0x2360_ED05_1FC6_5DA4_4385_DF64_9FCC_F645).wrapping_add(1);
        all.push(state >> (3 * shift));
    }
    all
}

fn mixed(total: u128, more: u128) -> u128 {
    total.rotate_left(7).wrapping_mul(31).wrapping_add(more)
}

fn main() {
    let all = black_box(samples());
    let (mut quotients, mut remainders) = (0, 0);
    let (mut signed_quotients, mut signed_remainders) = (0, 0);
    for &x in &all {
        for &y in all.iter().filter(|&&y| y != 0) {
            quotients = mixed(quotients, x / y);
            remainders = mixed(remainders, x % y);
            let (x, y) = (x as i128, y as i128);
            signed_quotients = mixed(signed_quotients, x.wrapping_div(y) as u128);
            signed_remainders = mixed(signed_remainders, x.wrapping_rem(y) as u128);
        }
    }
    println!("{quotients}\n{remainders}\n{signed_quotients}\n{signed_remainders}");
    println!("{} {}", black_box(i128::MIN) / 7, black_box(i128::MIN) % -7);
    println!("{} {}", black_box(u128::MAX) / 10, black_box(u128::MAX) % 10);
}
