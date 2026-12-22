// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation against `num-bigint`, at numbers around the edges of the two forms and at random ones.

use super::Int;
use num_bigint::{BigInt, Sign};

fn wide(n: &Int) -> BigInt {
    let sign = if n.is_neg() { Sign::Minus } else { Sign::Plus };
    BigInt::from_bytes_le(sign, &n.to_le_bytes())
}

fn ours(n: &BigInt) -> Int {
    Int::from_le_bytes(n.sign() == Sign::Minus, &n.magnitude().to_bytes_le())
}

/// Powers of 2 with their neighbors, numbers whose limbs are all ones or all zeros, and random ones of up to six limbs; each with both signs.
fn samples() -> Vec<BigInt> {
    let mut seed = 1u64;
    let mut next = || {
        seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        seed ^ seed >> 29
    };
    let mut all = Vec::from_iter((0..4).map(BigInt::from));
    for k in [7, 31, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192, 256] {
        all.extend([-1, 0, 1].map(|by| (BigInt::from(1) << k) + by));
    }
    for limbs in (1..=6).cycle().take(36) {
        let mut limb = || [0, u64::MAX, 1 << 63, next(), next()][next() as usize % 5];
        all.push((0..limbs).fold(BigInt::ZERO, |n, _| (n << 64) + limb()));
    }
    all.extend(all.clone().into_iter().map(|n| -n));
    all
}

fn floor(a: &BigInt, d: &BigInt) -> BigInt {
    let (q, r) = (a / d, a % d);
    match r.sign() != Sign::NoSign && r.sign() != d.sign() {
        true => q - 1,
        false => q,
    }
}

#[test]
fn one_number() {
    for n in samples() {
        let it = ours(&n);
        assert_eq!((wide(&it), it.to_string()), (n.clone(), n.to_string()));
        assert_eq!(it.to_i128(), i128::try_from(&n).ok());
        assert_eq!(u64::from(it.bits()), n.bits());
        assert_ne!(it.to_le_bytes().last(), Some(&0));
        assert_eq!((-&it, -it.clone()), (ours(&-&n), ours(&-&n)));
        assert_eq!(wide(&it.abs()), n.magnitude().clone().into());
        let signs = [it.is_neg(), it.is_zero(), it.is_pos()];
        let sign = [Sign::Minus, Sign::NoSign, Sign::Plus].map(|s| s == n.sign());
        assert_eq!(signs, sign);
        assert_eq!(it.signum(), i32::from(sign[2]) - i32::from(sign[0]));
        assert_eq!(it.is_one(), n == BigInt::from(1));
        for k in [0, 1, 63, 64, 65, 127, 128, 200, 500] {
            assert_eq!(wide(&it.shr(k)), (n.magnitude() >> k).into(), "{n} {k}");
        }
    }
    (0..300).for_each(|k| assert_eq!(Int::pow2(k), ours(&(BigInt::from(1) << k))));
}

/// Results are compared as data, so each has to be in the one form that its size allows.
#[test]
fn two_numbers() {
    let all = samples();
    for (a, b) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
        let (x, y) = (ours(a), ours(b));
        assert_eq!(x.cmp(&y), a.cmp(b), "{a} {b}");
        assert_eq!(&x + &y, ours(&(a + b)), "{a} + {b}");
        assert_eq!(&x - &y, ours(&(a - b)), "{a} - {b}");
        assert_eq!(&x * &y, ours(&(a * b)), "{a} * {b}");
        let (mut g, mut h) = (a.magnitude().clone(), b.magnitude().clone());
        while h.bits() > 0 {
            (g, h) = (h.clone(), g % h);
        }
        assert_eq!(x.gcd(&y), ours(&g.into()), "gcd {a} {b}");
        if y.is_zero() {
            continue;
        }
        let size = BigInt::from(b.magnitude().clone());
        assert_eq!(x.div_floor(&y), ours(&floor(a, b)), "{a} / {b}");
        assert_eq!(x.div_ceil(&y), ours(&-floor(&-a, b)), "{a} / {b}");
        assert_eq!(x.rem_euclid(&y), ours(&(a - floor(a, &size) * &size)));
        assert_eq!((&x * &y).div_exact(&y), x, "{a} * {b} / {b}");
        let nearest = wide(&x.div_round(&y.abs()));
        assert!((a - nearest * &size).magnitude() * 2u8 <= *size.magnitude());
    }
}

#[test]
fn common_divisors_of_long_numbers() {
    let all = samples();
    for (k, g) in all.iter().enumerate().filter(|it| it.1.bits() > 0) {
        // (neighbors in Fibonacci's sequence have no common divisor, and take Euclid's algorithm longest)
        let (mut a, mut b) = (BigInt::from(1), BigInt::from(1));
        (0..200 + 7 * k).for_each(|_| (a, b) = (&a + &b, a.clone()));
        assert_eq!(ours(&(&a * g)).gcd(&ours(&(&b * g))), ours(g).abs());
    }
}
