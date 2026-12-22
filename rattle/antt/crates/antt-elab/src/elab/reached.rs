// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which libraries a module reaches, kept as numbers.
//!
//! While a module is checked the session asks whether a qualifier of its header is spelled as a module is named: like the first segment of the name of some module
//! that this one reaches ([`super::Table::module_named`]). Every module of a session has such a set. As sets of strings
//! they cost the square of the number of libraries along a chain of them, in time and in memory.
//! So the first segments are numbered once for the session ([`Heads`]), and a module's set is a
//! list of numbers, or one bit for each number, whichever is smaller ([`Numbers`]).

use crate::hash::TextMap;
use std::sync::Arc;

/// The first segments of a session's modules' names, each with its number.
#[derive(Clone, Default)]
pub(crate) struct Heads {
    names: Vec<String>,
    numbers: TextMap<String, u32>,
    /// whether a greater number has a greater name, as it has until a name comes late
    in_order: bool,
}

impl Heads {
    pub(crate) fn len(&self) -> usize {
        self.names.len()
    }

    pub(crate) fn number(&self, head: &str) -> Option<u32> {
        self.numbers.get(head).copied()
    }

    /// Gives `head` the next number, if it has none.
    pub(crate) fn add(&mut self, head: &str) {
        if self.numbers.contains_key(head) {
            return;
        }
        self.in_order = self
            .names
            .last()
            .is_none_or(|last| self.in_order && last.as_str() < head);
        self.numbers
            .insert(head.to_string(), self.names.len() as u32);
        self.names.push(head.to_string());
    }
}

/// A set of [`Heads`]' numbers.
#[derive(Clone)]
pub(crate) enum Numbers {
    /// in rising order
    Few(Arc<[u32]>),
    /// bit `n % 64` of word `n / 64` for the number `n`; a number past the end is not in the set
    Many(Arc<[u64]>),
}

impl Numbers {
    /// The set that `bits` holds, laid out as in [`Numbers::Many`], in whichever form is smaller.
    fn of(bits: &[u64]) -> Numbers {
        let members: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
        // (four bytes a member against eight a word)
        match members <= 2 * bits.len() {
            true => Numbers::Few(members_of(bits).collect()),
            false => Numbers::Many(bits.into()),
        }
    }

    fn holds(&self, n: u32) -> bool {
        match self {
            Numbers::Few(list) => list.binary_search(&n).is_ok(),
            Numbers::Many(bits) => {
                (bits.get(n as usize / 64)).is_some_and(|w| w & (1 << (n % 64)) != 0)
            }
        }
    }
}

/// Puts the number `n` into `bits`, which has room for it.
fn mark(bits: &mut [u64], n: u32) {
    bits[n as usize / 64] |= 1 << (n % 64);
}

/// The numbers whose bits are set, rising. (An empty word costs one look.)
fn members_of(bits: &[u64]) -> impl Iterator<Item = u32> + '_ {
    (bits.iter().enumerate()).flat_map(|(at, &word)| {
        std::iter::successors(Some(word), |left| Some(left & left.wrapping_sub(1)))
            .take_while(|left| *left != 0)
            .map(move |left| at as u32 * 64 + left.trailing_zeros())
    })
}

/// A set of numbers in the making: the union of what is put in. It is a list while that is short, so that a module with a
/// few small imports costs nothing that grows with the number of [`Heads`].
pub(crate) struct Gathering {
    list: Vec<u32>,
    bits: Option<Vec<u64>>,
    /// how many words hold a bit for every number
    words: usize,
}

impl Gathering {
    pub(crate) fn over(heads: &Heads) -> Gathering {
        Gathering {
            list: Vec::new(),
            bits: None,
            words: heads.len().div_ceil(64),
        }
    }

    /// The bits, with what the list held put into them.
    fn bits(&mut self) -> &mut [u64] {
        let bits = self.bits.get_or_insert_with(|| vec![0; self.words]);
        self.list.drain(..).for_each(|n| mark(bits, n));
        bits
    }

    pub(crate) fn one(&mut self, n: u32) {
        self.list.push(n);
        if self.bits.is_some() || self.list.len() > 4 * self.words {
            self.bits();
        }
    }

    pub(crate) fn all(&mut self, set: &Numbers) {
        match set {
            Numbers::Few(list) => list.iter().for_each(|&n| self.one(n)),
            Numbers::Many(theirs) => {
                (self.bits().iter_mut().zip(theirs.iter())).for_each(|(w, t)| *w |= t)
            }
        }
    }

    pub(crate) fn done(mut self) -> Numbers {
        if self.bits.is_none() {
            self.list.sort_unstable();
            self.list.dedup();
            if self.list.len() <= 2 * self.words {
                return Numbers::Few(self.list.into());
            }
        }
        Numbers::of(self.bits())
    }
}

/// What the display takes for a module's name while one module is checked ([`super::Shared::reach`]).
#[derive(Clone)]
pub struct Reached {
    heads: Arc<Heads>,
    numbers: Numbers,
}

impl std::fmt::Debug for Reached {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.sorted()).finish()
    }
}

impl Reached {
    pub(crate) fn new(heads: Arc<Heads>, numbers: Numbers) -> Reached {
        Reached { heads, numbers }
    }

    pub fn contains(&self, name: &str) -> bool {
        (self.heads.number(name)).is_some_and(|n| self.numbers.holds(n))
    }

    /// The names, sorted.
    pub(crate) fn sorted(&self) -> Vec<String> {
        let name = |n: u32| self.heads.names[n as usize].clone();
        let mut names: Vec<String> = match &self.numbers {
            Numbers::Few(list) => list.iter().map(|&n| name(n)).collect(),
            Numbers::Many(bits) => members_of(bits).map(name).collect(),
        };
        if !self.heads.in_order {
            names.sort();
        }
        names
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A set says the same in either form, whether its names were numbered in order or came late.
    #[test]
    fn a_set_of_numbers_says_what_a_set_of_names_says() {
        let all: Vec<String> = (0..300).map(|k| format!("l{k:03}")).collect();
        for late in [false, true] {
            let mut heads = Heads::default();
            all.iter()
                .skip(usize::from(late))
                .for_each(|n| heads.add(n));
            heads.add(&all[0]);
            assert_eq!(heads.in_order, !late);
            let heads = Arc::new(heads);
            for every in [1, 2, 7, 40, 150] {
                let members: Vec<&String> = all.iter().step_by(every).collect();
                let mut one_by_one = Gathering::over(&heads);
                // (thrice, so that a small set too outgrows the list: at 40; at 150 it does not)
                for name in members.iter().rev().chain(&members).chain(&members) {
                    one_by_one.one(heads.number(name).expect("numbered"));
                }
                let numbers = one_by_one.done();
                assert_eq!(
                    matches!(numbers, Numbers::Few(_)),
                    members.len() <= 10,
                    "{every}"
                );
                // (the union of a set with itself and with one of its members)
                let mut union = Gathering::over(&heads);
                union.one(heads.number(members[0]).expect("numbered"));
                union.all(&numbers);
                union.all(&numbers);
                let reached = Reached::new(Arc::clone(&heads), union.done());
                assert_eq!(
                    reached.sorted().iter().collect::<Vec<_>>(),
                    members,
                    "{every}"
                );
                for name in &all {
                    assert_eq!(
                        reached.contains(name),
                        members.contains(&name),
                        "{name}, {every}"
                    );
                }
                assert!(!reached.contains("nobody"));
            }
            // (a list that never outgrew itself, and yet is longer than the bits)
            let mut long = Gathering::over(&heads);
            (0..15).for_each(|n| long.one(n));
            assert!(matches!(long.done(), Numbers::Many(_)));
        }
    }
}
