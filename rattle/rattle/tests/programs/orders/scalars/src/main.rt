// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A named order of a scalar decides each pair of elements, also where they are `==`.

use std::cmp::Ordering;
use std::lang::rust::{LooseEq, LooseOrd, LoosePartialOrd};

impl LoosePartialOrd for f64 as Total {
    fn partial_cmp(&self, other: &f64) -> Option<Ordering> {
        Some(self.total_cmp(other))
    }
}

impl LooseEq for f64 as Total {}

impl LooseOrd for f64 as Total {
    fn cmp(&self, other: &f64) -> Ordering {
        self.total_cmp(other)
    }
}

/// Only its `cmp` differs from the default, where two sevens don't tie.
impl LooseOrd for u8 as Strict {
    fn cmp(&self, other: &u8) -> Ordering {
        if *self == 7 && *other == 7 {
            Ordering::Less
        } else {
            Ord::cmp(self, other)
        }
    }
}

fn order<T: LooseOrd>(left: &[T], right: &[T]) -> Ordering {
    LooseOrd::cmp(&left, &right)
}

fn partial_order<T: LoosePartialOrd>(left: &[T], right: &[T]) -> Option<Ordering> {
    LoosePartialOrd::partial_cmp(&left, &right)
}

fn main() {
    for len in 1..200 {
        for at in 0..len {
            let (zeros, mut others, mut bytes) = ([0.0f64; 200], [0.0f64; 200], [1u8; 200]);
            others[at] = -0.0;
            bytes[at] = 7;
            let (zeros, others, bytes) = (&zeros[..len], &others[..len], &bytes[..len]);
            assert!(order::<Total>(others, zeros).is_lt() && order::<Strict>(bytes, bytes).is_lt());
            assert!(partial_order::<Total>(zeros, others).is_some_and(Ordering::is_gt));
            assert!(partial_order::<f64>(zeros, others).is_some_and(Ordering::is_eq));
        }
    }
}
