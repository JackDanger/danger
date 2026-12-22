// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::BTreeSet;

fn main() {
    let large: BTreeSet<u32> = (0..500).map(|it| it * 2).collect();
    for keys in [vec![], vec![4, 998], vec![3, 4, 1001], vec![1, 7]] {
        let small: BTreeSet<u32> = keys.into_iter().collect();
        for (one, other) in [(&small, &large), (&large, &small)] {
            let both: Vec<_> = one.intersection(other).collect();
            let only: Vec<_> = one.difference(other).take(4).collect();
            println!("{both:?} {only:?} {} {}", one.is_subset(other), one.is_disjoint(other));
        }
    }
}
