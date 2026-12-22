// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where in the text each built term came from.

use crate::hash::Map;
use crate::span::Span;
use antt_terms::syntax::TmId;
use std::cell::LazyCell;

/// A map from terms to places.
pub struct Spans {
    /// Sorted. Nearly every term is noted as it is made, with a greater handle than any before it, and so is pushed here unhashed.
    /// After [`Spans::rekeyed`] the sort waits for the first use, since most lists are read only for a refusal.
    rising: LazyCell<List, Box<dyn FnOnce() -> List + Send>>,
    /// the rest, each below the last of `rising`
    others: Map<TmId, Span>,
}

type List = Vec<(TmId, Span)>;

impl Default for Spans {
    fn default() -> Spans {
        Spans {
            rising: LazyCell::new(Box::new(Vec::new)),
            others: Map::default(),
        }
    }
}

pub struct Entry<'s>(&'s mut Spans, TmId);

impl Entry<'_> {
    pub fn or_insert(self, span: Span) {
        self.0.put(self.1, span, false);
    }
}

impl Spans {
    pub fn entry(&mut self, t: TmId) -> Entry<'_> {
        Entry(self, t)
    }

    pub fn get(&self, t: &TmId) -> Option<&Span> {
        match self.rising.binary_search_by_key(t, |it| it.0) {
            Ok(at) => Some(&self.rising[at].1),
            Err(_) => self.others.get(t),
        }
    }

    /// `anew`: whether `span` replaces a place that `t` has.
    fn put(&mut self, t: TmId, span: Span, anew: bool) {
        if self.rising.last().is_none_or(|last| last.0 < t) {
            return self.rising.push((t, span));
        }
        let had = match self.rising.binary_search_by_key(&t, |it| it.0) {
            Ok(at) => &mut self.rising[at].1,
            Err(_) => self.others.entry(t).or_insert(span),
        };
        if anew {
            *had = span;
        }
    }

    /// As [`Map::absorb`].
    #[cfg(test)]
    pub fn absorb(&mut self, mut other: Spans) {
        self.rising.reserve(other.rising.len());
        self.extend(other.rising.drain(..).chain(other.others.into_sorted()));
    }

    /// As [`Map::rekeyed`].
    pub fn rekeyed(mut self, turn: impl Fn(TmId) -> Option<TmId>) -> Spans {
        let mut kept = std::mem::take(&mut *self.rising);
        if !self.others.is_empty() {
            kept.extend(self.others.into_sorted());
            kept.sort_by_key(|it| it.0);
        }
        kept.retain_mut(|it| turn(it.0).map(|new| it.0 = new).is_some());
        crate::hash::fit(&mut kept);
        let sorted = || {
            kept.sort_by_key(|it| it.0);
            kept.dedup_by(|later, first| {
                let same = later.0 == first.0;
                if same {
                    first.1 = later.1;
                }
                same
            });
            kept
        };
        Spans {
            rising: LazyCell::new(Box::new(sorted)),
            others: Map::default(),
        }
    }
}

impl Extend<(TmId, Span)> for Spans {
    fn extend<I: IntoIterator<Item = (TmId, Span)>>(&mut self, entries: I) {
        (entries.into_iter()).for_each(|(t, span)| self.put(t, span, true));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_answers_as_a_map_does() {
        let ts = antt_terms::syntax::Terms::new();
        let ids = Vec::from_iter((0..60).map(|_| ts.add(antt_terms::syntax::Tm::IType)));
        let mut seed = 1usize;
        let mut next = |below: usize| {
            seed = (seed * 1103515245 + 12345) % (1 << 31);
            (seed >> 8) % below
        };
        for _ in 0..300 {
            let mut made = || {
                let (mut list, mut map, mut at) = (Spans::default(), Map::new(), next(20));
                for k in 0..next(30) {
                    at = if next(4) == 0 {
                        next(60)
                    } else {
                        (at + 1) % 60
                    };
                    list.entry(ids[at]).or_insert(Span::at(k + at * 100));
                    map.entry(ids[at]).or_insert(Span::at(k + at * 100));
                }
                (list, map)
            };
            let ((mut list, mut map), other) = (made(), made());
            list.absorb(other.0);
            map.absorb(other.1);
            assert!(ids.iter().all(|t| list.get(t) == map.get(t)));
            let to = Vec::from_iter((0..60).map(|_| ids.get(next(90)).copied()));
            let turn = |t: TmId| to[(t.index() - ids[0].index()) as usize];
            let (list, map) = (list.rekeyed(turn), map.rekeyed(turn));
            assert!(ids.iter().all(|t| list.get(t) == map.get(t)));
        }
    }
}
