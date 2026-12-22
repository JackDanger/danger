// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp` (s4 §4.13): rewriting by all the equations of a list until none applies.
//!
//! A *round* rewrites all *places* at which an equation is a step, and *stands* once its evidence is typed: a line of types
//! (`places`, `alone`), or a function (`iff`). One engine (`rounds`) makes the rounds of the call's attempts (`call`), of side
//! conditions, and of `search`.

mod alone;
pub mod apply;
mod call;
mod loops;
mod places;
pub mod rounds;
mod told;

pub use call::simp;
pub use rounds::Rounds;
pub use told::Told;

use crate::added::*;
use crate::no::{Class, Part};
use crate::rules::{FITS, HEIGHT};
use crate::written::Written;
use crate::{No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Tm, Val};

/// What all rounds over one `Rules` remember.
#[derive(Default)]
pub struct Kept {
    /// the written forms of values
    pub written: Written,
    /// a count that rises whenever an answer may turn on the context's hypotheses
    pub asked: u64,
    /// moves at every fit, look-up or reuse that might serve another time
    stirred: u64,
    /// how many instances were no step, or not smaller
    no_steps: u64,
    /// A late stage has passed its share of steps and the next has begun. Rounds that end so undo their late stages.
    overrun: bool,
    places: places::Kept,
}

impl Kept {
    pub fn forget_the_equations(&mut self) {
        self.places = Default::default();
    }
}

/// Fits that take a stuck term for the record of its fields.
#[derive(Default)]
pub struct ByEta {
    /// they do not count
    pub held_back: bool,
    /// one was passed over for that
    pub wanted: bool,
}

/// Appends those that are not there yet.
fn add_new<T: PartialEq>(to: &mut Vec<T>, more: impl IntoIterator<Item = T>) {
    for it in more {
        if !to.contains(&it) {
            to.push(it);
        }
    }
}

/// The first of each.
pub fn once<T: PartialEq>(all: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut found = Vec::new();
    add_new(&mut found, all);
    found
}

pub trait Closes {
    /// Proves what `tactic` has left of the call's goal by the constant path.
    fn closed(&mut self, tactic: &'static str, left: Val) -> Res<Tm>;
}

impl Closes for Tc<'_, '_> {
    fn closed(&mut self, tactic: &'static str, left: Val) -> Res<Tm> {
        (self.refl(self.cx, left)).ok_or_else(|| not_closed(self, tactic, left))
    }
}

fn not_closed(tc: &Tc, tactic: &'static str, left: Val) -> Box<No> {
    let vain = match tc.stands.tried {
        true => Part::Absent,
        false => Part::Val(tc.cx, left),
    };
    let code = "tactic-leaves-no-path-to-close";
    No::new(Kind::NoProofFound, Class::NothingFound, code, tc.at)
        .with("tactic", Part::Word(tactic))
        .with("left", Part::says(tc.cx, left))
        .with("@vain", vain)
}

/// The bound that the search for a side condition has met, as a finding's `BoundMet`: the `count` of fits, or the depth.
pub fn bounds(tc: &Tc, count: bool) -> Part {
    let (form, most) = match count {
        true => ("Count", tc.more(FITS.into())),
        false => ("Depth", HEIGHT.into()),
    };
    Part::Form(form, vec![("most", Part::Number(most.into()))])
}
