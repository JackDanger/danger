// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::iter::{Product, Sum};

/// It takes only what fits.
#[derive(Debug, Default)]
struct Few<T>(Vec<T>);

impl<T> Extend<T> for Few<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        if self.0.len() == 3 {
            return;
        }
        let room = 3 - self.0.len();
        self.0.extend(items.into_iter().take(room));
    }
}

impl<'a, T: Copy + 'a> Extend<&'a T> for Few<T> {
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = &'a T>,
    {
        self.extend(items.into_iter().copied());
    }
}

impl<T> FromIterator<T> for Few<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut few = Few(Vec::new());
        few.extend(items);
        few
    }
}

#[derive(Clone, Copy, Debug)]
struct Modular(u32);

impl Sum for Modular {
    fn sum<I: Iterator<Item = Self>>(terms: I) -> Self {
        terms.fold(Modular(0), |a, b| Modular((a.0 + b.0) % 7))
    }
}

impl<'a> Sum<&'a Modular> for Modular {
    fn sum<I: Iterator<Item = &'a Modular>>(terms: I) -> Self {
        terms.copied().sum()
    }
}

impl Product for Modular {
    fn product<I: Iterator<Item = Self>>(factors: I) -> Self {
        Modular(factors.map(|it| it.0).product::<u32>() % 7)
    }
}

struct Countdown(usize);

impl Iterator for Countdown {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0, Some(self.0))
    }
}

impl ExactSizeIterator for Countdown {}

/// Its hint overflows if it has no items.
struct Between(usize, usize);

impl Iterator for Between {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.0 >= self.1 {
            return None;
        }
        self.0 += 1;
        Some(self.0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.1 - self.0, None)
    }
}

struct Tree(u64, Vec<Tree>);

fn weight(tree: &Tree) -> u64 {
    tree.0 + tree.1.iter().map(|it| weight(it)).sum::<u64>()
}

fn labels(tree: &Tree) -> Vec<u64> {
    let mut found = vec![tree.0];
    found.extend(tree.1.iter().flat_map(|it| labels(it)));
    found
}

fn fill<C: Default + Extend<u8>>() -> C {
    let mut filled = C::default();
    filled.extend([1, 2]);
    filled.extend((3..6).map(|it| it * 2));
    filled
}

fn main() {
    println!("{:?} {:?}", fill::<Few<u8>>(), fill::<VecDeque<u8>>());
    let mut few: Few<u8> = Few(Vec::new());
    few.extend(&[9, 8]);
    few.extend(0u8..);
    println!("{few:?}");

    let (even, odd): (Few<u32>, Few<u32>) = (0..9u32).partition(|it| it % 2 == 0);
    let (letters, numbers): (String, Few<u32>) = "abcd".chars().zip(1u32..).unzip();
    println!("{even:?} {odd:?} {letters} {numbers:?}");

    let mut digits = "12x3".chars().map(|it| it.to_digit(10));
    println!("{:?} {:?}", (5..).collect::<Few<u8>>(), digits.by_ref().collect::<Option<Few<u32>>>());
    println!("{:?}", Vec::from_iter(digits));

    let terms = [Modular(3), Modular(5), Modular(6)];
    println!("{:?} {:?}", terms.iter().sum::<Modular>(), terms.into_iter().product::<Modular>());
    let mut parsed = ["1", "x", "3"].into_iter().map(|it| it.parse::<u32>().map(Modular));
    println!("{:?} {:?}", parsed.by_ref().sum::<Result<Modular, _>>(), parsed.next());
    println!("{:?}", [Some(2), Some(4)].into_iter().product::<Option<i32>>());

    println!("{} {}", Countdown(3).len(), Countdown(9).collect::<Vec<_>>().capacity());
    println!("{:?}", Between(5, 2).collect::<Vec<_>>());

    let tree = Tree(1, vec![Tree(2, vec![Tree(3, Vec::new())]), Tree(4, Vec::new())]);
    println!("{} {:?}", weight(&tree), labels(&tree));

    let (mut map, mut set) = (BTreeMap::new(), HashSet::new());
    map.insert("a", 0);
    set.insert("a");
    map.extend("b c".split(' ').zip(1..));
    set.extend(map.keys().copied());
    println!("{map:?} {}", set.len());
}
