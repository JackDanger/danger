// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search that `rw` makes in a goal (s4 §4.13): where a term occurs, or what a pattern with unknowns fits.

pub(crate) mod needs;
mod pattern;
mod term;
mod tied;
mod toll;
mod turns;

use crate::matcher::{Binds, Key, Var};
use crate::no::Part;
use crate::walk::{Seeker, Walk};
use crate::{Res, Tc};
use antt_values::{Cx, DefId, Tm, Val};

/// The thing to look for, and how to read the goal for it.
#[derive(Clone, Copy)]
pub struct Target {
    /// a term or a pattern's side, with its type; both are values of [`Search::root`]
    pub a: Val,
    pub ty: Val,
    /// Patterns only: if the plain readings fit nowhere and a call or cases may hide more, try the computed reading as well.
    pub late: bool,
    /// Make the plain reading alone, under [`crate::walk::How::held`].
    pub held: bool,
    /// Terms only: make the computed reading alone, cases included, changed as the turn says.
    pub only: Option<Turn>,
    /// Write the unchanged parts of the body by [`crate::written::How::Folded`] instead of quoting them. A quoted part keeps its `let`s,
    /// ascriptions and coercions, and the types that these state may fail once the term is a variable.
    pub plain: bool,
}

/// A variant of the computed reading.
#[derive(Clone, Copy, PartialEq)]
pub enum Turn {
    /// For a stuck term. Before a call is opened, its arguments are read as written. If the term stands there in the same spelling, the call
    /// stays, only those places count, and [`Found::by_arguments`] is set.
    First,
    /// For the goal that `First` left, in which the motive's variable may stand. A call that stayed can still compute to something that holds
    /// the term, so the parts that name the variable are searched, with such calls opened.
    Second,
    /// The fields of a stuck record are no places.
    Whole,
}

/// What a pattern leaves open, and what the caller wants of its instances.
#[derive(Clone, Default)]
pub struct Pattern {
    /// the term variables, each after those that its type names, and the level parameters
    pub terms: Vec<Var>,
    pub levels: Vec<u32>,
    /// the variables in `⦃ ⦄`, which a look-up may fill
    pub in_brackets: Vec<Key>,
    /// If the matcher let binders through unread and the side is still open, read the place once more, under the binders.
    pub under_binders: bool,
    /// With keys: one instance is wanted, so the plain reading stops at the first that gives them all, is neither late nor misread, and has
    /// nothing waiting. With or without, a reading stops once eight instances have none of these three marks, or 64 are not late.
    pub first_alone: Option<Vec<Key>>,
}

/// What the walk came across. `rw` chooses its next attempt by it, and words its refusals and notes.
#[derive(Default)]
pub struct Counted {
    /// how many places the term occurs at; a shared value counts at each of its places
    pub count: u64,
    /// the first 16 of these, in the form that `walk/told.rs` makes; empty for a pattern
    pub occurrences: Vec<Part>,
    /// the definitions that were opened, first met first, none twice; `where` functions and generated names are left out
    pub exposed: Vec<DefId>,
    /// likewise those whose stuck calls a plain reading left folded
    pub kept: Vec<DefId>,
    /// the first occurrence that only η showed, as a field of a stuck record
    pub in_a_whole_record: Option<Part>,
    /// for each such occurrence, the nearest stuck call that has it among its arguments, none twice: opened, it may take the record apart
    pub kept_around_a_record: Vec<DefId>,
}

/// What [`Search::run`] gives.
#[derive(Default)]
pub struct Found {
    /// For a term that occurs: the goal as a term of [`Search::start`], the occurrences replaced by the motive's variable. It is not checked here.
    pub body: Option<Tm>,
    pub out: Counted,
    /// For a pattern, in the order met: outside in, left to right. Only these fields are set: `terms` (values of [`Search::root`]), `levels`,
    /// - `waiting`: the keys whose values are unchecked, since their types are still open;
    /// - `doubtful`: the type of such a value did not match its key's;
    /// - `misread`: the reading under binders was a misfit, or what it added did not stand;
    /// - `idle`: one instance is wanted, and a key stands for the whole place;
    /// - `late`: the matcher ranks the fit so, or only a reading with cases showed it.
    ///
    /// If nothing waits and the side is closed once the values are put in, it was found to convert with the place.
    pub instances: Vec<Binds>,
    /// the first near miss: a key and the value, of [`Search::root`], that failed the key's type
    pub passed_over: Option<(Key, Val)>,
    /// [`Turn::First`] left a call folded for what its arguments hold
    pub by_arguments: bool,
    /// the places of `box` forms, which no search enters
    pub skipped: Vec<Part>,
    /// how many places were of unknown type, and so could not be confirmed
    pub untyped: u32,
    /// a later reading did not come to its end
    cut: bool,
}

impl Found {
    /// What a refusal has to add if the search found nothing and did not look everywhere.
    pub fn says_if_cut(&self) -> Part {
        match self.cut && self.body.is_none() && self.instances.is_empty() {
            true => Part::Form("rw-a-walk-was-cut", Vec::new()),
            false => Part::Absent,
        }
    }
}

/// One search of the type `goal`.
#[derive(Clone, Copy)]
pub struct Search<'x> {
    /// the context of the call
    pub root: Cx,
    /// where the walk begins: `root`, and for a term the motive's variable on top
    pub start: Cx,
    pub goal: Val,
    pub target: Target,
    pub pattern: Option<&'x Pattern>,
    /// the definitions that the call's list names, whose calls are opened
    pub opened: &'x [DefId],
}

impl Search<'_> {
    /// Reads the goal in one way after another until something is found; if nothing is, the plain reading's account is given. A term: computed
    /// with cases, plain, plain with cases. A pattern: plain, with cases, computed, and as a last try by the matcher's other roads.
    /// It refuses cases that are too large to write, and an occurrence beneath a form of the cube that cannot be rebuilt.
    pub fn run(self, tc: &mut Tc) -> Res<Found> {
        match self.pattern {
            Some(pattern) => self.for_a_pattern(tc, pattern),
            None => self.for_a_term(tc),
        }
    }

    /// For a note: how many occurrences the plain reading shows, if it shows some and its body differs from `computed`, which `run` gave.
    /// The look has [`crate::walk::IN_THE_CASES`] steps.
    pub fn in_plain_sight(self, tc: &mut Tc, computed: Tm) -> Option<u64> {
        let plain = self.plainly(tc)?;
        (plain.body? != computed).then_some(plain.out.count)
    }

    /// For a body with `n` occurrences that is ill typed: the body, of `start`, with the term put back just where typing demands it, and the
    /// number of such places. Their order does not matter: if several smallest choices serve, all that any of them puts back is put back.
    /// `None` if no occurrence stays free. The caller sets the bound on steps and checks the result.
    /// `priced`: each check is charged by the body's size too, so that a large and tangled goal meets that bound early.
    pub fn each_by_itself(self, tc: &mut Tc, n: u32, priced: bool) -> Option<(Tm, u64)> {
        let tied = tied::Tied::new(tc, &self, n);
        let apart = Search {
            start: tied.cx(),
            ..self
        };
        let found = apart.for_a_term(tc).ok()?;
        tied.freed(tc, (found.body?, found.out.count), priced)
    }
}

/// The walk over the goal. If a limit unwinds through it, the form `rw` in `tc.doing` gets the field `inside`: the first eight definitions
/// that were open at that place.
fn telling_what_is_open<S: Seeker>(tc: &mut Tc, w: &mut Walk<S>, goal: Val) -> Res<Option<Tm>> {
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| w.over(tc, goal)));
    done.unwrap_or_else(|stop| {
        if let Part::Form("rw", fields) = &mut tc.doing {
            fields.retain(|it| it.0 != "inside");
            fields.push(("inside", w.open_here(8)));
        }
        std::panic::resume_unwind(stop)
    })
}
