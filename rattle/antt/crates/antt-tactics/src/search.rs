// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search`, and the search for side conditions (s4 §4.13): a goal is proved by applying lemmas backward.
//! A call searches again and again, each time with dearer *means*: unknowns, fields, records built, rewriting, other tactics.
//! `course` has their order, `table` finds the proof that one set of means gives, and `fit` applies a rule to a goal.
//!
//! A *rule* proves a goal from premises. A *given* is a term at hand: a listed one, a field, or a *made fact*, which a lemma has yielded forward.
//! A `Fact` of [`Rules`] is a listed lemma.

pub mod fit;
pub mod proof;
pub mod seeker;

mod course;
mod forward;
mod later;
mod notes;
mod others;
mod parts;
mod rewrite;
mod shapes;
mod sides;
mod table;
mod words;

pub use course::search;
pub use rewrite::premise_of_a_rewriting;
pub use sides::{Lent, condition, its_one_element};

use crate::added::*;
use crate::matcher::{Binds, Key};
use crate::no::{Class, Part};
use crate::omega::kit::{self, Piece};
use crate::rules::{Fact, Given as Term, Listed, Lists, Rules, Unopened};
use crate::{Given, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Held, Levels, Map, Tm, Val};
use std::cell::Cell;
use std::rc::Rc;

/// What `depth`, `fits`, `parts` and `steps` are where the call does not say.
pub const OPTIONS: [u64; 4] = [5, 1_000, 1_000, 10_000_000];

/// The search's part of [`Rules`]: who searches, with which means, and what lasts from one search to the next. A side condition has the default.
pub struct State {
    /// the goal is no side condition, so `simp`'s rounds close no path
    pub searches: bool,
    /// a numeral is read as a successor at a goal
    pub peels: bool,
    /// a rule was dropped since a numeral left an argument untold
    pub met_a_numeral: Rc<Cell<bool>>,
    /// for `hlevel`: rules are matched by normal forms
    pub by_normal_forms: bool,
    /// a hypothesis that is listed bare is a rule twice, as a hypothesis and as an entry
    pub keeps_the_listed: bool,
    /// arguments in `⦃ ⦄` are looked up
    pub looks_up: bool,
    /// the call is `search` itself
    own: bool,
    may: Means,
    met: Met,
    /// how many of the givens are listed terms (all, but in `search`); `beside` tells of the others, in their order
    listed: usize,
    beside: Vec<proof::Beside>,
    /// the entry of the first lemma that made a fact which was left out
    left_out: Option<usize>,
    makings: Vec<proof::Making>,
    /// those of them that `Call::hands` has kept
    handed: antt_values::Set<usize>,
    /// as the last search of `search` left it
    table: table::Table,
    /// by premise and type held against it, what that tells of the unknowns
    told: Map<(Val, Val, Held, Rc<[Key]>), Option<Binds>>,
    /// by the type of a rule
    laid_out: Map<Val, Rc<seeker::Laid>>,
    /// by a lemma's type, levels and a depth: each such lemma, with its term and type there
    at_levels: Map<(Val, Levels, u32), Vec<(crate::lemma::Lemma, Option<(Tm, Val)>)>>,
    /// the heads of goals that took too long to write
    too_long: Vec<u64>,
    /// for `Tc::held_in_turn`
    known: Map<Val, Val>,
    rewriting: rewrite::State,
    served: notes::Served,
}

impl Default for State {
    fn default() -> Self {
        State {
            searches: false,
            peels: true,
            met_a_numeral: Rc::default(),
            by_normal_forms: false,
            keeps_the_listed: false,
            looks_up: true,
            own: false,
            may: Means::default(),
            met: Met::default(),
            listed: usize::MAX,
            beside: Vec::new(),
            left_out: None,
            makings: Vec::new(),
            handed: Default::default(),
            table: table::Table::default(),
            told: Map::default(),
            laid_out: Map::default(),
            at_levels: Map::default(),
            too_long: Vec::new(),
            known: Map::default(),
            rewriting: rewrite::State::default(),
            served: notes::Served::default(),
        }
    }
}

/// What a search may use beside hypotheses and the list.
#[derive(Clone, Copy, Default)]
struct Means {
    unknowns: bool,
    /// each premise that names an unknown may settle it, in turn
    any_premise: bool,
    /// a record is built from proofs of its fields
    records: bool,
    /// of a constructor at both ends of a path
    congruence: bool,
    /// the constant path settles an unknown
    refl_settles: bool,
    /// a rule that has fitted a function type whole is not fitted inside it
    fits_once: bool,
    /// the count of steps is looked at before each comparison
    strict: bool,
}

/// What searches have met that a later means could use.
#[derive(Clone, Copy, Default)]
struct Met {
    /// a rule with an unknown, where none is allowed
    passed_over: bool,
    /// a goal that is a record type
    record: bool,
    /// arguments after the premise that settled an unknown
    later_premises: bool,
    /// a path that was left unproved
    path: bool,
    /// a premise with an unknown that the constant path could settle
    refl: bool,
    /// a rule that fitted a function type whole and inside
    second_fit: bool,
    /// a hypothesis that is listed bare and fitted as an entry
    listed_twice: bool,
}

/// The entries of a call that applies lemmas backward.
pub struct List {
    pub givens: Vec<Term>,
    pub facts: Rc<[Fact]>,
    pub listed: Rc<[Listed]>,
    /// the entries as lemmas, for rewriting and for `grind`
    kept: Vec<Unopened>,
    /// the set `arith`, if the list holds it whole
    arith: Vec<Piece>,
    /// of each entry that has the mark `←`, its text with the mark and without
    marked: Vec<(TmId, TmId)>,
}

impl List {
    /// The set `arith` is taken out first. `at_need` is handed on to `Tc::entries`.
    pub fn read(tc: &mut Tc, given: &Given, at_need: bool) -> Res<List> {
        let all = given.list.as_deref().unwrap_or_default();
        let (mut arith, mut items, mut likely) = (Vec::new(), Vec::new(), 0);
        for it in all {
            let sought = all.len() >= kit::KIT && !it.back;
            let piece = sought.then(|| kit::piece(tc, it, likely)).flatten();
            likely = piece.map_or(0, |it| it.0 as usize + 1);
            arith.extend(piece);
            items.extend(piece.is_none().then_some(it));
        }
        if !kit::is_whole(&arith) {
            (arith, items) = (Vec::new(), Vec::from_iter(all));
        }
        let mut kept = Vec::new();
        let read = tc.entries(&items, given.list_at, at_need, Some(&mut kept))?;
        Ok(List {
            givens: read.givens,
            facts: read.facts.into(),
            listed: read.listed.into(),
            kept,
            arith,
            marked: Vec::from_iter(
                all.iter()
                    .filter(|it| it.back)
                    .map(|it| (it.whole, it.text)),
            ),
        })
    }

    /// The text of the entry, without its mark.
    fn unmarked(&self, entry: usize) -> TmId {
        let whole = self.listed[entry].whole;
        let marked = self.marked.iter().find(|it| it.0 == whole);
        marked.map_or(whole, |it| it.1)
    }

    pub fn rules(&self) -> Rules {
        let has = Lists {
            equations: Rc::default(),
            givens: self.givens.clone(),
            facts: self.facts.clone(),
        };
        let mut rules = Rules::of(has, Rc::default(), self.listed.clone());
        let it = &mut rules.search;
        (it.searches, it.peels, it.keeps_the_listed) = (true, false, true);
        rules
    }
}

/// Refuses by `code` while a blank or a level is open in the goal.
pub fn determined(tc: &mut Tc, code: &'static str) -> Res {
    let (cx, goal) = (tc.cx, tc.goal);
    match tc.determined(cx, goal) {
        Ok(goal) => {
            tc.goal = goal;
            Ok(())
        }
        Err(open) => {
            let refusal = Part::Open(Part::Val(cx, goal).into(), "the goal");
            let no = No::new(
                Kind::RewriteUndetermined,
                Class::NotDeterminedYet,
                code,
                tc.at,
            );
            Err(no.with("refusal", refusal).about(open))
        }
    }
}
