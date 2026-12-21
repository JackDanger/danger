// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A kernel in AVX2, which the executable runs in place of its reference.

#[total]
asm fn add_scaled(to: &mut [u32], from: &[u32], scale: u32)
    requires { length to.old ≡ length from.now }
    ensures { specs.IsScaledSum to.old from.now scale to.new }
    for "x86-64-v3" { specs.in_avx2 }
{
    let len = to.len();
    let mut index = 0;
    while index < len {
        to[index] = to[index].wrapping_add(scale.wrapping_mul(from[index]));
        index += 1;
    }
}

/// Eight elements go through a vector, and three through the loop after it.
#[total]
fn sums() -> [u32; 11]
    ensures { specs.at result 10 ≡ 25 }
{
    let mut to = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    add_scaled(&mut to, &[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 3);
    to
}

#[unconfined]
fn main() {
    println!("{:?}", sums());
}
