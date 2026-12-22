// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use sorted::{Key, Pair, Point};

fn by_x(point: Point) -> Pair<across::ByX> {
    Pair::new(point, point)
}

fn under_another_order(point: Point) -> Pair<up::ByY> {
    by_x(point)
}

fn under_the_default(point: Point) {
    let pair: Pair<Point> = by_x(point);
}

fn under_the_reverse(point: Point) -> Pair<up::Reversed<across::ByX>> {
    by_x(point)
}

fn as_a_type(point: Point) {
    let copy: across::ByX = point;
}

fn with_no_bound() {
    let none: Option<across::ByX> = None;
}

trait Fine: Key {}

impl Fine for Point {}

fn fine<T: Key + Fine>(pair: &Pair<T>) {}

fn written_under_a_subtrait(point: Point) {
    fine::<across::ByX>(&by_x(point));
}

fn inferred_under_a_subtrait(point: Point) {
    fine(&by_x(point));
}

impl Key for Point as Halved {
    fn key(&self) -> u8 {
        self.key() / 2
    }
}

mod two_imports {
    use across::ByX;
    use sorted::{Key, Point};
    use up::ByY;

    fn key(point: Point) -> u8 {
        point.key()
    }
}

impl PartialEq for u8 as Never {
    fn eq(&self, other: &u8) -> bool {
        false
    }
}

impl Eq for u8 as Never {}

mod operator {
    use super::Never;

    fn is_zero(number: u8) -> bool {
        number == 0
    }
}

struct Heap<T: Key>(T);

fn heap<T: Key>(first: T) -> Heap<T> {
    Heap(first)
}

fn into_a_type_with_no_key(point: Point) -> Heap<Point> {
    heap::<across::ByX>(point)
}

#[keyed_by(Key)]
struct Unbounded<T>(T);

struct Wrapper<T>(Unbounded<T>);

fn search<T: Key>(wrapper: &Wrapper<T>) {}

fn through_a_wrapper(wrapper: &Wrapper<Point>) {
    search::<across::ByX>(wrapper);
}

fn contains<T: Key, Q: Key>(pair: &Pair<T>, key: &Q) {}

fn looked_up_by_the_default(point: Point) {
    contains(&by_x(point), &point);
}

mod hash_set {
    use super::Never;

    fn has_zero(set: &std::collections::HashSet<u8>) -> bool {
        set.contains(&0u8)
    }
}
