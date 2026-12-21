// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds on what is computed, and how often each was met.

use crate::no::Part;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bound {
    OneForm,
    ALaterType,
    FormsInBetween,
    NormalForms,
    ConstructorsPutIn,
    KernelsLook,
    Sides,
    StepsOfLaws,
}

const ALL: [(&str, u64); 8] = [
    ("OneForm", 50_000),
    ("ALaterType", 10_000),
    ("FormsInBetween", 550_000),
    ("NormalForms", 1_000_000),
    ("ConstructorsPutIn", 250_000),
    ("KernelsLook", 1_000_000),
    ("Sides", 500_000),
    ("StepsOfLaws", 250_000),
];

/// The share of each kind of computing in the first, short try.
pub const SMALL: u64 = 10_000;

impl Bound {
    pub fn most(self) -> u64 {
        ALL[self as usize].1
    }
}

#[derive(Clone, Default)]
pub struct Shares {
    spent: [u64; 8],
    met: [u32; 8],
    /// the shares are those of the short try, and one of them has run out
    pub small: bool,
    pub ran_out: bool,
    /// the steps of one evaluation, where cheap ones come first, and whether one has taken more
    pub patience: Option<u64>,
    pub lost_patience: bool,
    /// the cheap means are over
    pub reads_long_types: bool,
    given_anew: bool,
    types_in_vain: u32,
}

impl Shares {
    /// The three kinds of computing begin anew.
    pub fn anew(&mut self, small: bool) {
        for it in [
            Bound::FormsInBetween,
            Bound::NormalForms,
            Bound::ConstructorsPutIn,
        ] {
            self.spent[it as usize] = 0;
        }
        self.small = small;
    }

    pub fn left(&self, it: Bound) -> u64 {
        use Bound::*;
        let small = self.small && matches!(it, FormsInBetween | NormalForms | ConstructorsPutIn);
        let most = if small { SMALL } else { it.most() };
        most.saturating_sub(self.spent[it as usize])
    }

    pub fn took(&mut self, it: Bound, steps: u64) {
        self.spent[it as usize] = self.spent[it as usize].wrapping_add(steps);
    }

    /// Steps that were counted on this share, and are another's.
    pub fn gives(&mut self, it: Bound, steps: u64) {
        self.spent[it as usize] = self.spent[it as usize].wrapping_sub(steps);
    }

    pub fn gets_back(&mut self, it: Bound) {
        self.spent[it as usize] = 0;
    }

    /// What a small share has left out is computed later, so that is not told.
    pub fn met(&mut self, it: Bound) {
        use Bound::*;
        match self.small && matches!(it, FormsInBetween | NormalForms | ConstructorsPutIn) {
            true => self.ran_out = true,
            false => self.met[it as usize] += 1,
        }
    }

    /// How often one of the three kinds of computing has found its whole share spent.
    pub fn spent_ones(&self) -> u32 {
        use Bound::*;
        [FormsInBetween, NormalForms, ConstructorsPutIn]
            .map(|it| self.times(it))
            .iter()
            .sum()
    }

    /// True the first time.
    pub fn once_more(&mut self) -> bool {
        !std::mem::replace(&mut self.given_anew, true)
    }

    pub fn met_any(&self) -> bool {
        self.met != [0; 8]
    }

    pub fn times(&self, it: Bound) -> u32 {
        self.met[it as usize]
    }

    pub fn for_a_type(&self) -> Bound {
        match self.types_in_vain {
            ..2 => Bound::OneForm,
            _ => Bound::ALaterType,
        }
    }

    pub fn a_type_in_vain(&mut self, it: Bound) {
        self.types_in_vain += 1;
        self.met(it);
    }

    pub fn told(&self) -> Part {
        let row = |(&(bound, most), &times): (&(&'static str, u64), &u32)| {
            Part::Row(vec![
                ("bound", Part::Word(bound)),
                ("most", Part::Number(most.into())),
                ("times", Part::Number(times.into())),
            ])
        };
        Part::List(
            ALL.iter()
                .zip(&self.met)
                .filter(|it| *it.1 > 0)
                .map(row)
                .collect(),
        )
    }
}
