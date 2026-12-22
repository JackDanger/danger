// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No program can name a vector that MIR has no layout for.

use core::mem::size_of;
use core::simd::{Simd, SimdElement, SupportedLaneCount};

#[derive(Clone, Copy)]
struct Pair(u8, u8);

impl SimdElement for Pair {}

impl SupportedLaneCount for Pair {}

fn of_pairs(_: &Simd<(u8, u8), 4>) {}

struct Unbounded<const N: usize>(Simd<u8, N>);

trait Widen {
    type Wide;
}

impl<const N: usize> Widen for [u8; N] {
    type Wide = Simd<u8, N>;
}

type Bytes<const N: usize> = Simd<u8, N>;

fn through_an_alias() -> usize {
    size_of::<Option<Bytes<5>>>()
}

fn at_any_count<const N: usize>() -> usize {
    size_of::<Simd<u8, N>>()
}

fn from_nothing() -> Simd<u8, 4> {
    Simd {}
}

trait Mentions<V> {}

impl<V> Mentions<V> for u8 {}

fn in_a_result<const N: usize>() -> impl Mentions<Simd<u8, N>> {
    0u8
}

fn as_a_lane() -> impl SimdElement {
    0u8
}
