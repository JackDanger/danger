// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The modules that a check on threads has still to begin, in the order in which it begins them: those under the longest chains of importers first.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

/// The weight of the heaviest chain from a module up; a number that follows the graph's order as it was when the module came here; and the module.
type Key = (Reverse<usize>, u32, u32);

#[derive(Default)]
struct Lists {
    all: BTreeSet<Key>,
    /// those that are not to be elaborated
    cached: BTreeSet<Key>,
}

impl Lists {
    fn of(&self, cached_alone: bool) -> &BTreeSet<Key> {
        if cached_alone {
            &self.cached
        } else {
            &self.all
        }
    }

    fn insert(&mut self, key: Key, is_cached: bool) {
        self.all.insert(key);
        self.cached.extend(is_cached.then_some(key));
    }

    /// Whether it is cached, if it was here.
    fn remove(&mut self, key: &Key) -> Option<bool> {
        self.all.remove(key).then(|| self.cached.remove(key))
    }
}

#[derive(Default)]
pub(super) struct ToCome {
    /// by module
    keys: Vec<Key>,
    /// what each module that is left weighs, and their sum
    work: (Vec<usize>, usize),
    left: Lists,
    /// those of `left` that do not sleep
    awake: Lists,
    /// the others, by the import that each waits for
    asleep: crate::hash::Map<usize, Vec<usize>>,
}

impl ToCome {
    /// `order`: dependencies first. `work`: what elaborating a module weighs; `None` if it is not to be elaborated.
    pub(super) fn new<I: Iterator<Item = usize>>(
        (order, modules): (&[usize], usize),
        imports: impl Fn(usize) -> I,
        work: impl Fn(usize) -> Option<usize>,
    ) -> ToCome {
        let (mut keys, mut above) = (vec![Key::default(); modules], vec![0; modules]);
        let mut each = vec![0; modules];
        for (at, &k) in order.iter().enumerate().rev() {
            each[k] = work(k).unwrap_or(0);
            let chain = above[k] + each[k] + 1;
            keys[k] = (Reverse(chain), at as u32, k as u32);
            imports(k).for_each(|i| above[i] = above[i].max(chain));
        }
        let lists = || Lists {
            all: order.iter().map(|&k| keys[k]).collect(),
            cached: (order.iter().filter(|&&k| work(k).is_none()))
                .map(|&k| keys[k])
                .collect(),
        };
        ToCome {
            left: lists(),
            awake: lists(),
            asleep: Default::default(),
            work: (each.clone(), each.iter().sum()),
            keys,
        }
    }

    pub(super) fn in_order(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
        self.left.of(cached_alone).iter().map(|key| key.2 as usize)
    }

    /// [`ToCome::in_order`] without those that sleep.
    pub(super) fn awake(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
        self.awake.of(cached_alone).iter().map(|key| key.2 as usize)
    }

    /// `k` cannot begin while its import `until` is neither made nor taken.
    pub(super) fn sleeps(&mut self, k: usize, until: usize) {
        self.awake.remove(&self.keys[k]);
        self.asleep.entry(until).or_default().push(k);
    }

    /// `it` is made or taken, or some module imports it no longer.
    pub(super) fn wakes_those_over(&mut self, it: usize) {
        for k in self.asleep.remove(&it).unwrap_or_default() {
            let key = self.keys[k];
            if self.left.all.contains(&key) {
                self.awake.insert(key, self.left.cached.contains(&key));
            }
        }
    }

    /// `k`, and what comes after it in [`ToCome::in_order`].
    pub(super) fn beginning_with(
        &self,
        k: usize,
        cached_alone: bool,
    ) -> impl Iterator<Item = usize> {
        let after = self.left.of(cached_alone).range(self.keys[k]..);
        let after = after.map(|key| key.2 as usize);
        std::iter::once(k).chain(after.filter(move |it| *it != k))
    }

    /// The weight of the heaviest chain from `k` up.
    pub(super) fn chain(&self, k: usize) -> usize {
        self.keys.get(k).map_or(0, |key| key.0.0)
    }

    pub(super) fn heaviest_chain(&self) -> usize {
        self.left.all.first().map_or(0, |key| key.0.0)
    }

    pub(super) fn work_left(&self) -> usize {
        self.work.1
    }

    pub(super) fn is_taken(&mut self, k: usize) {
        self.work.1 -= self.work.0.get_mut(k).map_or(0, std::mem::take);
        if let Some(key) = self.keys.get(k) {
            self.left.remove(key);
            self.awake.remove(key);
        }
        self.wakes_those_over(k);
    }

    /// The module `k` has entered the graph late. It comes last until [`ToCome::has_more_imports`] finds it under a chain.
    pub(super) fn has_entered(&mut self, k: usize, place: usize, work: Option<usize>) {
        let (key, is_cached) = ((Reverse(0), place as u32, k as u32), work.is_none());
        self.keys.resize(self.keys.len().max(k + 1), Key::default());
        self.work.0.resize(self.keys.len(), 0);
        self.work.0[k] = work.unwrap_or(0);
        self.work.1 += self.work.0[k];
        self.keys[k] = key;
        self.left.insert(key, is_cached);
        self.awake.insert(key, is_cached);
    }

    /// The chains through `k` go on below its new imports. `place`: each module's place in an order that has dependencies first.
    pub(super) fn has_more_imports<I: Iterator<Item = usize>>(
        &mut self,
        (k, place): (usize, &[usize]),
        imports: impl Fn(usize) -> I,
        work: impl Fn(usize) -> Option<usize>,
    ) {
        // (importers first, so that a module's chain is final when it is passed on)
        let mut todo = BinaryHeap::from([(place[k], k)]);
        while let Some((_, j)) = todo.pop() {
            while todo.peek().is_some_and(|again| again.1 == j) {
                todo.pop();
            }
            for i in imports(j) {
                let (old, chain) = (self.keys[i], self.keys[j].0.0 + work(i).unwrap_or(0) + 1);
                if chain > old.0.0
                    && let Some(is_cached) = self.left.remove(&old)
                {
                    self.keys[i].0 = Reverse(chain);
                    self.left.insert(self.keys[i], is_cached);
                    if self.awake.remove(&old).is_some() {
                        self.awake.insert(self.keys[i], is_cached);
                    }
                    todo.push((place[i], i));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ToCome;

    /// Over drawn graphs in which edges come and modules are taken, the modules stand as in a list that is made anew after each step: by the heaviest chain above
    /// them, and then by their places. And the first that can begin is awake.
    #[test]
    fn the_order_is_that_of_a_list_made_anew() {
        let mut seed = 7u64;
        let mut draw = |below: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) as usize % below
        };
        for _ in 0..200 {
            let (n, late) = (2 + draw(20), draw(2));
            let place = Vec::from_iter(0..n);
            let weights = Vec::from_iter((0..n).map(|_| Some(draw(4)).filter(|it| *it > 0)));
            let work = |k: usize| weights[k];
            let mut edges =
                Vec::from_iter((0..n).map(|k| Vec::from_iter(k.checked_sub(1 + draw(3)))));
            (edges.iter_mut()).for_each(|it| it.retain(|&i| i >= late));
            let mut left = Vec::from_iter(late..n);
            let mut it = ToCome::new((&left, n), |k| edges[k].iter().copied(), work);
            if late == 1 {
                it.has_entered(0, 0, work(0));
                left.insert(0, 0);
                edges[n - 1].push(0);
                it.has_more_imports((n - 1, &place), |k| edges[k].iter().copied(), work);
            }
            while !left.is_empty() {
                let k = left[draw(left.len())];
                if k > 0 && draw(2) == 0 {
                    edges[k].push(draw(k));
                    it.has_more_imports((k, &place), |k| edges[k].iter().copied(), work);
                } else if edges[k].iter().all(|i| !left.contains(i)) {
                    left.retain(|&j| j != k);
                    it.is_taken(k);
                }
                let anew = ToCome::new((&left, n), |k| edges[k].iter().copied(), work);
                assert_eq!(it.work_left(), anew.work_left());
                let waits = |k: usize| edges[k].iter().find(|i| left.contains(i));
                for cached in [false, true] {
                    assert!(it.in_order(cached).eq(anew.in_order(cached)));
                    let can = |k: &usize| waits(*k).is_none();
                    assert_eq!(it.awake(cached).find(can), anew.in_order(cached).find(can));
                    let sleep = Vec::from_iter(it.awake(cached).take_while(|k| !can(k)));
                    (sleep.into_iter()).for_each(|k| it.sleeps(k, *waits(k).expect("it waits")));
                }
            }
        }
    }
}
