// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Lists, references and iterators whose elements have two types.

struct Meters(u8);

impl PartialEq<u8> for Meters {
    fn eq(&self, other: &u8) -> bool {
        self.0 == *other
    }
}

impl PartialOrd<u8> for Meters {
    fn partial_cmp(&self, other: &u8) -> Option<std::cmp::Ordering> {
        self.0.partial_cmp(other)
    }
}

fn nested_lists() {
    let rows = vec![vec![String::from("a")], vec![]];
    println!("{} {}", rows == vec![vec!["a"], vec![]], rows == vec![vec!["a"], vec!["b"]]);
    println!("{} {}", [[Meters(1)]] == [[1]], [[Meters(1)]] != [[2]]);
    println!("{}", vec![[1u8]] == vec![&[1u8][..]]);
}

fn references() {
    let (mut one, mut number) = (Meters(1), 1u8);
    println!("{} {}", vec![&one] == vec![&number], vec![&one] == vec![&2]);
    println!("{}", vec![&one] == vec![&mut number]);
    println!("{}", vec![&mut one] == vec![&number]);
    println!("{}", vec![&mut one] == vec![&mut number]);
}

fn iterators() {
    let words = vec![String::from("a"), String::from("b")];
    println!("{} {}", words.iter().eq(["a", "b"].iter()), words.iter().ne(["a"]));
    println!("{}", words.into_iter().eq(["a", "c"]));

    let lengths = || [Meters(1), Meters(2)].into_iter();
    println!("{:?} {:?}", lengths().partial_cmp([1, 3]), lengths().partial_cmp([1]));
    println!("{} {}", lengths().lt([1, 2]), lengths().le([1, 2]));
    println!("{} {}", lengths().gt([0]), lengths().ge([2]));
}

/// One type on both sides still needs no annotation.
fn one_type<T: PartialEq>(left: &Vec<T>, right: &Vec<T>) -> bool {
    left.eq(right) && left.iter().eq(right) && (1u8..3).eq([1, 2]) && Some(&1u8) == Some(&1)
}

fn main() {
    nested_lists();
    references();
    iterators();
    println!("{}", one_type(&vec![1], &vec![1]));
}
