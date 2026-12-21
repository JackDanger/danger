// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Skeletons: which leading places of a declared type are implicit (s4 §4.11). A handle names the places from one on; 0 if none of them
//! is implicit.

use crate::El;
use antt_tree::Item;
use antt_tree::rows::{self, Kernel, Row};
use antt_values::hash::Map;
use antt_values::kept::{ROWS, of_item};
use antt_values::{DefId, Held, Name, narrow};
use std::ops::Range;

#[derive(Clone, Copy, PartialEq)]
pub struct Implicit {
    pub name: Name,
    /// `⦃x⦄`
    pub instance: bool,
}

#[derive(Default)]
pub struct Skeletons {
    /// each place, and how many of its skeleton follow it
    places: Vec<(Option<Implicit>, u32)>,
    of_rows: Map<Item, u32>,
}

impl Skeletons {
    pub fn again(mut self) -> Skeletons {
        self.places.clear();
        self.of_rows = crate::drive::emptied(self.of_rows);
        self
    }
}

impl El<'_, '_> {
    pub fn skeleton(&mut self, places: &[Option<Implicit>]) -> u32 {
        let Some(last) = places.iter().rposition(Option::is_some) else {
            return 0;
        };
        let (all, left) = (&mut self.skeletons.places, (0..=last as u32).rev());
        let first = narrow(all.len() + 1);
        all.extend(places.iter().copied().zip(left));
        first
    }

    /// That of the row's telescope, past so many places.
    pub fn skeleton_of_row(&mut self, g: Item, skip: u32) -> u32 {
        let known = self.skeletons.of_rows.get(&g).copied();
        let first = known.unwrap_or_else(|| {
            let words = self.of_row(0, g, |el, row| {
                let each = |it: &Option<rows::Implicit>| match it {
                    Some(it) => u64::from(el.m.name(&it.name).0) << 2 | 2 | u64::from(it.instance),
                    None => 0,
                };
                let written = row.telescope.iter().rposition(Option::is_some);
                row.telescope[..written.map_or(0, |k| k + 1)]
                    .iter()
                    .map(each)
                    .collect()
            });
            let each = |(&it, left): (&u64, u32)| {
                let (name, instance) = (Name((it >> 2) as u32), it & 1 == 1);
                ((it != 0).then_some(Implicit { name, instance }), left)
            };
            let (all, len) = (&mut self.skeletons.places, words.len() as u32);
            let first = if len == 0 { 0 } else { narrow(all.len() + 1) };
            all.extend(
                self.m.of_items.words[words]
                    .iter()
                    .zip((0..len).rev())
                    .map(each),
            );
            self.skeletons.of_rows.insert(g, first);
            first
        });
        self.past(first, skip)
    }

    /// What `find` reads off a row, where the machine keeps words. A row is never made anew for one item of the kernel's.
    /// `what`: the question's number, 0 for skeletons and 1 for heads.
    pub fn of_row(
        &mut self,
        what: u64,
        g: Item,
        find: impl Fn(&mut Self, &Row) -> Vec<u64> + Copy,
    ) -> Range<usize> {
        let row = self.looks.row(g);
        let find = |el: &mut Self, _| {
            let found = antt_tree::looks::blindly(el, |el| &mut el.looks, |el| find(el, row));
            let from = el.m.of_items.words.len();
            el.m.of_items.words.extend(found);
            [from, el.m.of_items.words.len()].map(|n| n as u64)
        };
        let [from, to] = match row.kernel {
            Kernel::Def(id) | Kernel::Sealed(id) | Kernel::Field(id) | Kernel::Record(id) => {
                Some(id)
            }
            Kernel::Sort(it) => Some(it.data),
            Kernel::Con(it) => Some(it.data),
            _ => None,
        }
        .and_then(|id| {
            of_item(
                self,
                |el| el.m,
                (ROWS + 2 * u64::from(g.0) + what, DefId(id), Held::NONE),
                find,
            )
        })
        .unwrap_or_else(|| find(self, Held::NONE));
        from as usize..to as usize
    }

    /// The places after so many.
    pub fn past(&self, at: u32, skip: u32) -> u32 {
        match at {
            1.. if skip <= self.skeletons.places[at as usize - 1].1 => at + skip,
            _ => 0,
        }
    }

    /// The first place, and the rest.
    #[inline]
    pub fn place(&self, at: u32) -> (Option<Implicit>, u32) {
        match at {
            0 => (None, 0),
            _ => (self.skeletons.places[at as usize - 1].0, self.past(at, 1)),
        }
    }

    /// All the places up to the last implicit one.
    pub fn places(&self, at: u32) -> impl Iterator<Item = Option<Implicit>> + Clone {
        let all = &self.skeletons.places;
        let from = (at as usize).checked_sub(1);
        let run = from.map_or(&all[..0], |k| &all[k..=k + all[k].1 as usize]);
        run.iter().map(|it| it.0)
    }
}
