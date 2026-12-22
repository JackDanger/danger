// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Answers for pairs that were dear. Nested calls name their arguments again in their bodies, so one pair is met many times.

use super::Key;
use super::bundles::Misses;
use super::fit::{At, Fit};
use crate::tc::Tc;
use antt_values::{Level, Map, Val};
use std::mem::take;
use std::rc::Rc;

/// A pair that took more steps than this is not read twice.
const WORTH_KEEPING: u64 = 16;

/// What one reading keeps.
#[derive(Default)]
pub(super) struct Answers {
    /// the last two for each pair: a pair is mostly met by turns before and after the notes of its neighbors
    answers: Map<(Val, Val, u8), [Option<Rc<Answer>>; 2]>,
    /// how often the notes have been looked at, or something was let through unread
    pub looks: u64,
    /// how often two λs have been entered at no type: at another position they may have one, so what rests on that is not kept
    pub untyped: u64,
}

struct Answer {
    yes: bool,
    /// The notes after the reading, and how many stood before it. None: it did not look at them.
    notes: Option<(Vec<(Key, Val)>, Vec<(u32, Level)>, [usize; 2])>,
    /// how many variables had lost their provisional notes before the reading
    spoiled: usize,
    reports: Reports,
}

/// The reports that are taken back somewhere, so that they have to be raised again.
struct Reports {
    flags: [bool; 3],
    missed: Misses,
    spoiled: Vec<Key>,
}

impl Answers {
    /// What a reading that goes on with these notes has met counts here too. (One that only tests a line or cases does not count.)
    pub fn counts_too(&mut self, inner: &Answers) {
        self.looks += inner.looks;
        self.untyped += inner.untyped;
    }
}

impl Fit<'_> {
    fn flags(&mut self) -> [&mut bool; 3] {
        let b = &mut *self.b;
        [&mut b.numeral, &mut b.unread, &mut b.shown_by_eta]
    }

    /// What `read` answers for the pair, or has answered. In a second reading the answer also turns on whether binders are around,
    /// and on whether the position may tell types.
    pub fn once(
        &mut self,
        tc: &mut Tc,
        (p, t): (Val, Val),
        at: At,
        read: impl FnOnce(&mut Self, &mut Tc) -> bool,
    ) -> bool {
        let typed = self.under.is_some() && !matches!(at, At::Unknown);
        let (b, wild) = (&*self.b, self.wild.is_some());
        let how = [b.in_a_type, b.late, self.eta, wild, self.is_inside(), typed];
        let key = (
            p,
            t,
            how.into_iter().fold(0, |all, it| all << 1 | u8::from(it)),
        );
        if let Some(known) = self.known(key) {
            return known;
        }
        let (began, mark, looks) = (tc.steps(), self.mark(), self.kept.looks);
        let untyped = self.kept.untyped;
        let (had, missed) = (self.flags().map(take), take(&mut self.b.missed));
        let around = self.missed_around;
        self.missed_around |= missed.projected;
        tc.m.meter.enters();
        let yes = read(self, tc);
        tc.m.meter.leaves();
        self.missed_around = around;
        if tc.steps() - began > WORTH_KEEPING && untyped == self.kept.untyped {
            let (terms, levels) = (&self.b.terms, &self.b.levels);
            tc.m.holds_beside(
                size_of::<Answer>() + size_of_val(&terms[..]) + size_of_val(&levels[..]),
            );
            let notes = (self.kept.looks > looks)
                .then(|| (terms.clone(), levels.clone(), [mark.terms, mark.levels]));
            let under = self.under.as_ref();
            let reports = Reports {
                spoiled: under.map_or(Vec::new(), |it| it.spoiled[mark.spoiled..].to_vec()),
                missed: self.b.missed,
                flags: self.flags().map(|it| *it),
            };
            let it = Rc::new(Answer {
                yes,
                notes,
                spoiled: mark.spoiled,
                reports,
            });
            let last = self.kept.answers.entry(key).or_default();
            *last = [Some(it), last[0].take()];
        }
        self.flags()
            .into_iter()
            .zip(had)
            .for_each(|(it, had)| *it |= had);
        self.b.missed = missed.or(self.b.missed);
        yes
    }

    /// An answer holds at the notes at which it was found. Later notes keep a yes whose own notes come first among them, and a no but
    /// in a second reading, where a variable that has a note, or has lost it, fits more.
    fn known(&mut self, key: (Val, Val, u8)) -> Option<bool> {
        let (b, spoiled) = (&*self.b, self.mark().spoiled);
        let holds = |it: &&Rc<Answer>| {
            let Some((terms, levels, [n, m])) = &it.notes else {
                return true;
            };
            let (before, its) = (&terms[..*n], &levels[..*m]);
            match it.yes {
                true if b.terms.starts_with(terms) && b.levels.starts_with(levels) => true,
                true => b.terms == before && b.levels == its,
                false if self.under.is_some() => {
                    b.terms == before && b.levels == its && it.spoiled == spoiled
                }
                false => b.terms.starts_with(before) && b.levels.starts_with(its),
            }
        };
        let it = self
            .kept
            .answers
            .get(&key)?
            .iter()
            .flatten()
            .find(holds)?
            .clone();
        if let Some((terms, levels, _)) = &it.notes {
            self.kept.looks += 1;
            if it.yes {
                self.b
                    .terms
                    .extend(terms.get(self.b.terms.len()..).unwrap_or_default());
                self.b
                    .levels
                    .extend(levels.get(self.b.levels.len()..).unwrap_or_default());
            }
        }
        self.b.missed = self.b.missed.or(it.reports.missed);
        (self.flags().into_iter().zip(it.reports.flags)).for_each(|(it, raised)| *it |= raised);
        if let Some(under) = self.under.as_mut().filter(|_| it.yes) {
            under.spoiled.extend(&it.reports.spoiled);
        }
        Some(it.yes)
    }
}
