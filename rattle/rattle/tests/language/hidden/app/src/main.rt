// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod branches;
mod chain;

use shapes::{Shape, Source, assert_sides, boxed, child_count, first_large, halve, round_trip, sides_below, with_parent};

/// Each `N` gives another size.
#[derive(Clone, Drop)]
struct Polygon<const N: usize> {
    sides: Box<u64>,
    padding: [u64; N],
}

fn polygon<const N: usize>(sides: u64) -> Polygon<N> {
    Polygon { sides: Box::new(sides), padding: [7; N] }
}

impl<const N: usize> Shape for Polygon<N> {
    fn sides(&self) -> u64 {
        *self.sides
    }

    fn children(&self) -> Vec<Self> {
        vec![polygon(1), self.clone()]
    }

    fn parent(&self) -> Option<Self> {
        if N > 0 { Some(polygon(self.padding[N - 1])) } else { None }
    }

    fn join(&self, other: &Self) -> Self {
        polygon(self.sides() + other.sides())
    }

    fn split_off(&mut self, sides: u64) -> Self {
        *self.sides -= sides;
        polygon(sides)
    }

    fn into_sides(self) -> u64 {
        self.sides()
    }
}

#[derive(Drop)]
struct Maker(u64);

impl Source for Maker {
    type Item = Polygon<3>;

    fn make(&self) -> Polygon<3> {
        polygon(self.0)
    }

    fn weigh(&self, item: Polygon<3>) -> u64 {
        item.padding[2]
    }
}

trait Small: Copy + Drop {
    fn into_byte(self) -> u8;
}

impl Small for u8 {
    fn into_byte(self) -> u8 {
        self
    }
}

fn main() {
    let byte: Box<dyn Small> = Box::new(3u8);
    assert!(byte.into_byte() == 3);

    let (small, large) = (polygon::<0>(4), polygon::<100>(10));
    assert!(with_parent(&small) == 0 && with_parent(&large) == 17);
    assert!(first_large(&small, &large) == 10 && first_large(&small, &small) == 0);
    assert!(child_count(Some(&large)) == 2 && child_count(None) == 0);
    assert_sides(&small, 4);
    assert!(round_trip(&Maker(2)) == 9);

    assert!(sides_below(&small) == 5 && sides_below(&large) == 11);

    // Each pass gives its stack back. Together they would take over 8 MiB.
    let shape: &dyn Shape = &large;
    for _ in 0..12_000 {
        assert!(shape.parent().is_some());
    }

    let mut copy = boxed(&large);
    assert!(halve(&mut *copy) == 5);
    assert!(copy.into_sides() == 5 && large.sides() == 10);

    assert!(chain::count() == 256);
    branches::check();
}
