// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reduction of a lattice's basis by Lenstra, Lenstra and Lovász, with the lengths in floating point as by Schnorr and Euchner.
//!
//! The basis itself is exact, so rounding can only make the result less reduced. Sums, products and quotients of `f64` are
//! rounded alike on every machine.

use super::tableau::{Go, Work};
use crate::int::Int;

/// How often a vector is shortened again before it is taken as it is.
const ROUNDS: u32 = 40;

fn power(e: i64) -> f64 {
    f64::from_bits(((1023 + e.clamp(-1000, 1000)) as u64) << 52)
}

/// About `a / widths`, as numbers near 1 at most and a power of 2 by which all are to be multiplied.
fn scaled(a: &[Int], widths: &[Int]) -> (Vec<f64>, i64) {
    let top = |n: &Int| {
        let cut = n.bits().saturating_sub(62);
        (
            n.shr(cut).to_i128().expect("62 bits") as f64,
            i64::from(cut),
        )
    };
    let all = a.iter().zip(widths);
    let size = |(a, w): (&Int, &Int)| i64::from(a.bits()) - i64::from(w.bits());
    let most = all.clone().filter(|it| !it.0.is_zero()).map(size).max();
    let most = most.expect("a vector of a basis");
    let ratio = |(a, w)| {
        let ((m, e), (n, f)) = (top(a), top(w));
        m / n * power(e - f - most) * f64::from(a.signum())
    };
    (all.map(ratio).collect(), most)
}

/// A whole number near `x·2^e`, and the same over `2^e`.
fn nearest(x: f64, e: i64) -> (Int, f64) {
    let cut = ((x.to_bits() >> 52 & 0x7ff) as i64 - 1023 + e - 60).max(0);
    let top = (x * power(e - cut)).round();
    (
        &Int::from(top as i128) * &Int::pow2(cut as u32),
        top * power(cut - e),
    )
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |sum, (a, b)| sum + a * b)
}

fn add(all: &mut [Vec<Int>], to: usize, q: &Int, from: usize, work: &mut Work) -> Go {
    for j in 0..all[to].len() {
        if !all[from][j].is_zero() {
            all[to][j] = &all[to][j] + &work.times(q, &all[from][j])?;
        }
    }
    work.pay(all[to].len() as u64)
}

/// Reduces the independent vectors `basis`, whose places count in units of `widths`, within `share` of the work. `by` has the
/// coordinates for the basis, as forms, and is changed with it.
pub fn reduce(
    basis: &mut [Vec<Int>],
    by: &mut [Vec<Int>],
    widths: &[Int],
    share: u64,
    work: &mut Work,
) -> Go {
    let (m, until) = (basis.len(), work.left.saturating_sub(share));
    work.pay((m * (m + 8 * widths.len())) as u64)?;
    let mut near = Vec::from_iter(basis.iter().map(|it| scaled(it, widths)));
    // (of the scaled vector k: its parts along the earlier orthogonal vectors, and the square of what is left)
    let (mut mu, mut rest) = (vec![vec![0.0; m]; m], vec![0.0; m]);
    let (mut k, mut r) = (0, vec![0.0; m]);
    while k < m && work.left > until {
        for round in 0.. {
            work.pay(((k + 1) * (widths.len() + k / 2)) as u64 / 2 + 8)?;
            for j in 0..k {
                r[j] = dot(&near[k].0, &near[j].0) - dot(&mu[j][..j], &r[..j]);
                mu[k][j] = r[j] / rest[j];
            }
            let mut moved = false;
            for j in (0..k).rev().filter(|_| round < ROUNDS) {
                let e = near[k].1 - near[j].1;
                if mu[k][j].abs() * power(e) > 0.51 {
                    let (q, whole) = nearest(mu[k][j], e);
                    add(basis, k, &-&q, j, work)?;
                    add(by, j, &q, k, work)?;
                    (0..j).for_each(|i| mu[k][i] -= whole * mu[j][i]);
                    moved = true;
                }
            }
            if !moved {
                break;
            }
            work.pay(8 * widths.len() as u64)?;
            near[k] = scaled(&basis[k], widths);
        }
        let whole = dot(&near[k].0, &near[k].0);
        rest[k] = (whole - dot(&mu[k][..k], &r[..k])).max(whole * power(-100));
        let swaps = k > 0 && {
            let (e, mu) = (
                power((near[k].1 - near[k - 1].1).clamp(-300, 300)),
                mu[k][k - 1],
            );
            (rest[k] + mu * mu * rest[k - 1]) * e * e < 0.9 * rest[k - 1]
        };
        if swaps {
            basis.swap(k - 1, k);
            by.swap(k - 1, k);
            near.swap(k - 1, k);
            k -= 1;
        } else {
            k += 1;
        }
    }
    Ok(())
}
