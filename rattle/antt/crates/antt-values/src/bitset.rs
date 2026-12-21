// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of small numbers: places of a telescope, level parameters, variables. The first 64 lie in a word, the others on the heap.

use crate::close::Bits;
use crate::machine::Machine;
use crate::term::{FUZZY, Tm};

#[derive(Default, PartialEq, Eq, Hash, Debug)]
pub struct BitSet {
    low: u64,
    high: Option<Box<High>>,
}

/// The words behind the first. The last is not zero, so that equal sets are alike.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct High(Vec<u64>);

impl Clone for BitSet {
    #[inline(always)]
    fn clone(&self) -> BitSet {
        self.down(0)
    }
}

/// The numbers of a set, the least first.
pub struct Each<'a>(Bits, usize, &'a [u64]);

impl Iterator for Each<'_> {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        loop {
            if let Some(x) = self.0.next() {
                return Some(self.1 + x as usize);
            }
            (self.0, self.1) = (Bits(*self.2.split_off_first()?), self.1 + 64);
        }
    }
}

impl BitSet {
    pub const NONE: BitSet = BitSet::word(0);

    #[inline(always)]
    pub const fn word(low: u64) -> BitSet {
        BitSet { low, high: None }
    }

    /// The numbers below `n`.
    #[inline(always)]
    pub fn first(n: usize) -> BitSet {
        match n {
            ..=64 => BitSet::word(!u64::MAX.unbounded_shl(n as u32)),
            _ => BitSet::first_of_many(n),
        }
    }

    #[cold]
    fn first_of_many(n: usize) -> BitSet {
        let ones = |k: usize| !u64::MAX.unbounded_shl((n - 64 * k).min(64) as u32);
        BitSet::of_words((0..n.div_ceil(64)).map(ones))
    }

    #[cold]
    fn of_words(mut words: impl Iterator<Item = u64>) -> BitSet {
        let (low, mut high) = (words.next().unwrap_or(0), Vec::from_iter(words));
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        let high = (!high.is_empty()).then(|| Box::new(High(high)));
        BitSet { low, high }
    }

    #[inline(always)]
    fn high(&self) -> &[u64] {
        self.high.as_ref().map_or(&[], |it| &it.0)
    }

    fn word_at(&self, k: usize) -> u64 {
        match k.checked_sub(1) {
            None => self.low,
            Some(k) => self.high().get(k).copied().unwrap_or(0),
        }
    }

    /// How many words it takes.
    #[inline(always)]
    pub fn words(&self) -> usize {
        1 + self.high().len()
    }

    /// The one word that holds it all, if one does.
    #[inline(always)]
    pub fn as_word(&self) -> Option<u64> {
        self.high.is_none().then_some(self.low)
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.low == 0 && self.high.is_none()
    }

    #[inline(always)]
    pub fn has(&self, k: usize) -> bool {
        let word = if k < 64 {
            self.low
        } else {
            self.word_at(k / 64)
        };
        word >> (k % 64) & 1 == 1
    }

    #[inline(always)]
    pub fn add(&mut self, k: usize) {
        match k {
            ..64 => self.low |= 1 << k,
            _ => self.put_high(k, true),
        }
    }

    #[inline(always)]
    pub fn remove(&mut self, k: usize) {
        match k {
            ..64 => self.low &= !(1 << k),
            _ => self.put_high(k, false),
        }
    }

    #[cold]
    fn put_high(&mut self, k: usize, on: bool) {
        if self.has(k) == on {
            return;
        }
        let high = &mut self
            .high
            .get_or_insert_with(|| Box::new(High(Vec::new())))
            .0;
        high.resize(high.len().max(k / 64), 0);
        high[k / 64 - 1] ^= 1 << (k % 64);
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        self.high.take_if(|it| it.0.is_empty());
    }

    #[inline(always)]
    fn with(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
        match self.high.is_none() && other.high.is_none() {
            true => BitSet::word(op(self.low, other.low)),
            false => self.with_all(other, op),
        }
    }

    #[cold]
    fn with_all(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
        let words = self.words().max(other.words());
        BitSet::of_words((0..words).map(|k| op(self.word_at(k), other.word_at(k))))
    }

    #[inline(always)]
    pub fn or(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a | b)
    }

    #[inline(always)]
    pub fn and(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a & b)
    }

    #[inline(always)]
    pub fn less(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a & !b)
    }

    #[inline(always)]
    pub fn meets(&self, other: &BitSet) -> bool {
        self.low & other.low != 0 || (self.high().iter().zip(other.high())).any(|(a, b)| a & b != 0)
    }

    /// Those from `n` on, each less `n`.
    #[inline(always)]
    pub fn down(&self, n: usize) -> BitSet {
        match self.high {
            None => BitSet::word(self.low.unbounded_shr(n.min(64) as u32)),
            _ => self.all_down(n),
        }
    }

    #[cold]
    fn all_down(&self, n: usize) -> BitSet {
        let (skip, by) = (n / 64, (n % 64) as u32);
        let word = |k| self.word_at(k) >> by | self.word_at(k + 1).unbounded_shl(64 - by);
        BitSet::of_words((skip..self.words()).map(word))
    }

    /// Each number plus `n`.
    #[inline(always)]
    pub fn up(&self, n: usize) -> BitSet {
        match self.high.is_none() && (self.low == 0 || self.low.leading_zeros() as usize >= n) {
            true => BitSet::word(self.low.unbounded_shl(n as u32)),
            false => self.all_up(n),
        }
    }

    #[cold]
    fn all_up(&self, n: usize) -> BitSet {
        let (skip, by) = (n / 64, (n % 64) as u32);
        let before = |k: usize| k.checked_sub(1).map_or(0, |k| self.word_at(k));
        let word = |k| self.word_at(k) << by | before(k).unbounded_shr(64 - by);
        BitSet::of_words(std::iter::repeat_n(0, skip).chain((0..=self.words()).map(word)))
    }

    /// Adds `other.up(n)`.
    #[inline(always)]
    pub fn add_up(&mut self, other: &BitSet, n: usize) {
        match other
            .as_word()
            .filter(|it| it.leading_zeros() as usize >= n)
        {
            Some(word) => self.low |= word.unbounded_shl(n as u32),
            None => other.iter().for_each(|x| self.add(x + n)),
        }
    }

    /// Each x becomes n − 1 − x; all must be below `n`.
    #[inline(always)]
    pub fn turned(&self, n: usize) -> BitSet {
        match n {
            ..=64 => BitSet::word(self.low.reverse_bits().unbounded_shr(64 - n as u32)),
            _ => self.iter().map(|x| n - 1 - x).collect(),
        }
    }

    #[inline(always)]
    pub fn iter(&self) -> Each<'_> {
        Each(Bits(self.low), 0, self.high())
    }

    #[inline(always)]
    pub fn last(&self) -> Option<usize> {
        let word = self.high().last().copied().unwrap_or(self.low);
        Some(64 * self.high().len() + word.checked_ilog2()? as usize)
    }

    pub fn len(&self) -> usize {
        let ones = self.high().iter().map(|w| w.count_ones());
        ones.fold(self.low.count_ones(), |a, b| a + b) as usize
    }
}

impl FromIterator<usize> for BitSet {
    fn from_iter<I: IntoIterator<Item = usize>>(all: I) -> BitSet {
        let mut set = BitSet::NONE;
        all.into_iter().for_each(|k| set.add(k));
        set
    }
}

impl Machine<'_> {
    /// The variables that a text names, written out or shared by a blank: exact, whatever its mask says.
    #[inline(always)]
    pub fn variables_in(&mut self, t: Tm) -> BitSet {
        match self.terms.exact_mask(t) {
            Some(mask) => BitSet::word(mask),
            None => self.variables_listed(t),
        }
    }

    #[cold]
    fn variables_listed(&mut self, t: Tm) -> BitSet {
        if !self.terms.rooted(t) {
            return self.free(t, false).map(|x| x as usize).collect();
        }
        let (shared, all) = (self.terms.written(t).0, self.terms.loose(t));
        let mut named = BitSet::first((all - shared) as usize).up(shared as usize);
        self.written(t, false).for_each(|x| named.add(x as usize));
        named
    }

    /// The variables of `t` that lie outside the innermost `under`, each less `under`, and are in the set.
    #[inline(always)]
    pub fn variables_among(&mut self, t: Tm, under: u32, set: &BitSet) -> BitSet {
        self.variables_among_from(t, under, set, 0)
    }

    /// The same of `set.down(from)`.
    #[inline(always)]
    pub fn variables_among_from(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> BitSet {
        // (of the variables below 63 the mask never says too little)
        let word = set
            .as_word()
            .map(|it| it.unbounded_shr(from.min(64) as u32));
        if let Some(set) = word.filter(|it| it.leading_zeros() > under) {
            let named = self.terms.mask(t) >> under & set;
            if named == 0 || self.terms.flags(t) & FUZZY == 0 || self.lists_what_it_writes(t) {
                return BitSet::word(named);
            }
        }
        self.among_many(t, under, set, from)
    }

    /// Whether `variables_among_from` finds any.
    #[inline(always)]
    pub fn names_among_from(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> bool {
        let word = set
            .as_word()
            .map(|it| it.unbounded_shr(from.min(64) as u32));
        if let Some(set) = word.filter(|it| it.leading_zeros() > under) {
            let named = self.terms.mask(t) >> under & set;
            if named == 0 || self.terms.flags(t) & FUZZY == 0 {
                return named != 0;
            }
        }
        self.names_among_many(t, under, set, from)
    }

    #[cold]
    fn names_among_many(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> bool {
        !self.variables_among_from(t, under, set, from).is_empty()
    }

    /// The variables of `t` that are among the innermost `n`.
    #[inline(always)]
    pub fn variables_below(&mut self, t: Tm, n: usize) -> BitSet {
        match self.terms.exact_mask(t) {
            Some(mask) => BitSet::word(mask & !u64::MAX.unbounded_shl(n.min(64) as u32)),
            None => self.below_many(t, n),
        }
    }

    #[cold]
    fn below_many(&mut self, t: Tm, n: usize) -> BitSet {
        match n < self.terms.loose(t) as usize {
            true => self.variables_among(t, 0, &BitSet::first(n)),
            false => self.variables_listed(t),
        }
    }

    /// It names one of the innermost `n` variables.
    #[inline(always)]
    pub fn names_inner(&mut self, t: Tm, n: usize) -> bool {
        match self.terms.exact_mask(t) {
            Some(mask) => mask & !u64::MAX.unbounded_shl(n.min(64) as u32) != 0,
            None => !self.below_many(t, n).is_empty(),
        }
    }

    /// For each entry of a telescope, whether a later one names it.
    pub fn named_later(&mut self, tele: &[Tm]) -> Vec<bool> {
        crate::check::named_later(tele, &[], |t| self.variables_in(t))
    }

    #[cold]
    fn lists_what_it_writes(&self, t: Tm) -> bool {
        self.terms.rooted(t) && self.terms.written(t).2.is_some()
    }

    #[cold]
    fn among_many(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> BitSet {
        let last = set.last().and_then(|it| it.checked_sub(from));
        let Some(last) = last.filter(|_| self.terms.loose(t) > under) else {
            return BitSet::NONE;
        };
        if self.terms.rooted(t) {
            self.meter.walk(set.words() as u64 / 8);
            return self
                .variables_listed(t)
                .down(under as usize)
                .and(&set.down(from));
        }
        self.meter.walk(u64::from(set.words() >= 8));
        let outside = (self.free(t, false)).filter_map(|x| Some(x.checked_sub(under)? as usize));
        (outside
            .take_while(|&x| x <= last)
            .filter(|&x| set.has(x + from)))
        .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::BitSet;
    use std::collections::BTreeSet;

    #[test]
    fn it_is_a_set_at_any_width() {
        let mut seed = 7u64;
        let mut draw = |n: usize| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) as usize % n
        };
        let set = |it: &BTreeSet<usize>| BitSet::from_iter(it.iter().copied());
        for round in 0..4000 {
            let wide = [8, 64, 65, 130, 400][round % 5];
            let [a, b] = [0, 1].map(|_| BTreeSet::from_iter((0..draw(40)).map(|_| draw(wide))));
            let (x, y, n) = (set(&a), set(&b), draw(200));
            assert!(x.iter().eq(a.iter().copied()) && x.len() == a.len());
            assert_eq!((x.last(), x.is_empty()), (a.last().copied(), a.is_empty()));
            assert_eq!(x.or(&y), set(&(&a | &b)));
            assert_eq!(x.and(&y), set(&(&a & &b)));
            assert_eq!(x.less(&y), set(&(&a - &b)));
            assert_eq!(x.meets(&y), !a.is_disjoint(&b));
            assert_eq!(x.up(n), a.iter().map(|k| k + n).collect());
            assert_eq!(
                x.down(n),
                a.iter().filter_map(|k| k.checked_sub(n)).collect()
            );
            assert_eq!(BitSet::first(n), (0..n).collect());
            assert_eq!(x.turned(wide), a.iter().map(|k| wide - 1 - k).collect());
            let mut less = x.clone();
            b.iter().for_each(|&k| less.remove(k));
            assert_eq!(less, x.less(&y));
            assert!((0..wide + 70).all(|k| x.has(k) == a.contains(&k)));
        }
    }
}
