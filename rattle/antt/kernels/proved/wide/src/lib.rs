// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trusted: arithmetic past one word, by num-bigint. Its model is `wide.arith` in the proof.
#![forbid(unsafe_code)]
use num_bigint::BigUint;

/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
#[inline(never)]
pub fn successor(n: u8) -> u8 {
    n + 1
}

fn number(limbs: &[u64]) -> BigUint {
    BigUint::new(
        (0..2 * limbs.len())
            .map(|k| (limbs[k / 2] >> (k % 2 * 32)) as u32)
            .collect(),
    )
}

/// The numbers are limbs, the lowest first; the answer's last limb is not zero.
#[inline(never)]
pub fn arith(op: u8, a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b, zero) = (number(a), number(b), BigUint::ZERO);
    let count = u32::try_from(&b);
    let twos = b.trailing_zeros().filter(|k| k + 1 == b.bits());
    let n = match (op, twos) {
        (1, _) => a + b,
        (2, Some(k)) => a << k,
        (2, _) => a * b,
        (3, _) if a < b => zero,
        (3, _) => a - b,
        (4, Some(k)) => a >> k,
        (4, _) if b == zero => zero,
        (4, _) => a / b,
        (5, Some(_)) => a & (b - 1u8),
        (5, _) if b == zero => a,
        (5, _) => a % b,
        (6, _) => (u8::from(a >= b) + u8::from(a > b)).into(),
        (7, _) if a.bits() <= 1 && b != zero => a,
        (7, _) if a == 2u8.into() => BigUint::from(1u8) << count.unwrap(),
        (7, _) => a.pow(count.unwrap()),
        (8, _) => a.min(b),
        (9, _) => a.max(b),
        (10, _) => a & b,
        (11, _) => a | b,
        (12, _) => a ^ b,
        (13, _) if a == zero => zero,
        (13, _) => a << count.unwrap(),
        (14, _) if b >= a.bits().into() => zero,
        (14, _) => a >> count.unwrap(),
        (15, _) => a.bits().saturating_sub(1).into(),
        _ => zero,
    };
    n.to_u64_digits()
}
