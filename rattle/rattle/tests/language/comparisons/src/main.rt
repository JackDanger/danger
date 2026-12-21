// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons, `Default` and their derives. It exits with 0.

#![dialect(Rust)]

use core::cmp::Ordering;

macro_rules! all {
    ($($holds:expr),* $(,)?) => {
        $($holds)&&*
    };
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    High = 5,
    Low = -3,
    Middle,
}

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Tree<T> {
    Leaf(T),
    #[default]
    Empty,
    Node(Box<Tree<T>>, Box<Tree<T>>),
}

/// A public field is stored first, but compared where it is written.
#[derive(Default, PartialEq, PartialOrd)]
struct Point {
    y: f64,
    pub x: i32,
}

fn derives() -> bool {
    let node = Tree::Node(Box::new(Tree::Leaf(3u8)), Box::new(Tree::Empty));
    let nan = Point { y: f64::from_bits(!0), x: 0 };
    all!(
        Level::Low < Level::Middle,
        Level::Middle.max(Level::High) == Level::High,
        node == node.clone(),
        node != Tree::Empty,
        Tree::Leaf(9) < node,
        node < Tree::Node(Box::new(Tree::Leaf(4)), Box::new(Tree::Leaf(0))),
        Tree::<Level>::default() == Tree::Empty,
        Point { y: 1.0, x: 9 } < Point { y: 2.0, x: 0 },
        Point::default() == Point { y: -0.0, x: 0 },
        nan != nan,
        nan.partial_cmp(&nan) == None,
    )
}

fn is_less<T: PartialOrd>(left: T, right: T) -> bool {
    left < right
}

fn wrappers() -> bool {
    let (mut one, three) = (1u8, Some(3u8));
    let done: Result<u8, bool> = Ok(1);
    all!(
        &mut one == &1,
        is_less(&&one, &&2),
        is_less(Box::new('a'), Box::new('b')),
        None < three,
        &three != &None,
        done < Err(false),
        (1, three) > (1, None),
        (1, 2, 3) < (1, 3, 0),
        one.cmp(&1).then_with(|| 2.cmp(&1)) == Ordering::Greater,
    )
}

fn slices(slice: &[u8], unique: &mut [u8]) -> bool {
    all!(
        slice == [1, 2, 3],
        &[1, 2, 3] == slice,
        slice[1..] == [2, 3],
        slice[..2] < *slice,
        unique != slice,
        Some(slice) == Some(&[1, 2, 3]),
        "b".cmp("ab").is_gt(),
        [[false, true]] < [[true, false]],
    )
}

fn other_forms(list: Vec<u8>, text: String) -> bool {
    all!(
        list == [1, 2],
        list == &[1, 2],
        list != &list[1..],
        &list[..] == list,
        list[1..] == [2],
        vec![1, 2] != Vec::new(),
        text == "ab",
        "a" != text,
        &text == "ab",
        text[1..] == *"b",
    )
}

struct Parity(u8);

impl PartialEq for Parity {
    fn eq(&self, other: &Parity) -> bool {
        self.0 % 2 == other.0 % 2
    }
}

fn written() -> bool {
    all!(Parity(1) == Parity(3), &Parity(1) != &Parity(2))
}

fn main() -> u8 {
    if !derives() {
        1
    } else if !wrappers() {
        2
    } else if !slices(&[1, 2, 3], &mut [1, 2]) {
        3
    } else if !written() {
        4
    } else if !other_forms(vec![1, 2], String::from("ab")) {
        5
    } else {
        0
    }
}
