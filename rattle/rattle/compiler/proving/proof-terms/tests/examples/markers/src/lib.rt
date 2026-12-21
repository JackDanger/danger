// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies of each kind of type, and `Copy` and `Sync` bounds.

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: usize,
}

#[derive(Clone, Copy)]
enum Either<'a, T> {
    Near(T),
    Far(&'a u8, Point),
}

fn twice<T: Copy>(value: T) -> (T, T) {
    (value, value)
}

fn two_points(point: Point) -> (Point, Point) {
    (point, point)
}

fn two_pairs(pair: (u8, Point)) -> ((u8, Point), (u8, Point)) {
    twice(pair)
}

fn two_options(option: Option<u8>) -> (Option<u8>, Option<u8>) {
    (option, option)
}

fn two_of_either<'a, T: Copy>(either: Either<'a, T>) -> (Either<'a, T>, Either<'a, T>) {
    (either, either)
}

fn two_arrays(bytes: [u8; 4]) -> ([u8; 4], [u8; 4]) {
    (bytes, bytes)
}

fn share<T: Sync>(_value: &T) {}

fn share_again<T: Sync>(value: &T) {
    share(value)
}

fn share_pair(pair: &(Point, bool)) {
    share(pair)
}

fn share_either<'a, T: Sync>(either: &Either<'a, T>) {
    share(either)
}

fn share_nested<'a, T: Sync, U: Sync>(nested: &Option<(Box<T>, &'a U, &'a mut T)>) {
    share(nested)
}

fn share_locked<T: Send>(locked: &std::sync::Mutex<T>) {
    share(locked)
}

fn with_private_fields<'a, T: Copy>(
    it: &hiding::Marked<'a, (T, Point)>,
) -> hiding::Marked<'a, (T, Point)> {
    *it
}

fn with_a_private_law<T: Copy>(it: &laws::Wrapped<T>) -> laws::Wrapped<T> {
    *it
}

fn ends_beside_private_fields(target: &mut u8) {
    let _address = &hiding::counted(target);
    *target = 1;
}

/// A private field may hold a `&mut`, so its loop has a `-settled` goal.
#[total]
fn measured(targets: &hiding::Targets<'_>, mut left: u8) {
    while left > 0 {
        left -= 1;
    }
}

#[derive(Clone)]
pub struct Sample<T>(T);

impl Copy for Sample<u8> {}

impl Copy for Sample<u16> {}

fn by_two_impls(narrow: &Sample<u8>, wide: &Sample<u16>) -> (Sample<u8>, Sample<u16>) {
    (*narrow, *wide)
}
