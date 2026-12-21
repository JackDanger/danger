// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The comparisons that still wait or have failed, as they are told.

use super::Cx;
use super::error::ElabErrorKind;
use super::meta::{BlockReason, ConstraintId, Guard, MetaCxt};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use crate::span::Span;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{MetaId, Name, Terms, Tm, TmId};

#[derive(Clone)]
pub struct Constraint {
    pub cx: KCxt,
    reach: super::Reach,
    written: super::WrittenList,
    pub problem: Problem,
    pub site: Span,
    /// how a failure is reported
    pub kind: ElabErrorKind,
    pub about: Option<About>,
    /// the check whose term waits for it
    pub guard: Option<Guard>,
    pub state: ConstraintState,
    pub posted: u64,
    /// how many of the innermost binders of `cx` conversion itself bound on its way here
    pub own: u32,
    /// of a boundary: what it waits for in what is demanded alone
    pub demanded: Vec<MetaId>,
}
impl Constraint {
    /// [`super::Reach::guest`]
    pub(crate) fn guest(&self) -> Option<(u32, u32)> {
        self.reach.guest()
    }

    /// Whether the text at `site` stands under the very binders of `place`, so that a name means the same at both.
    pub(crate) fn has_the_binders_of(&self, place: &super::Reach) -> bool {
        self.reach.binders().eq(place.binders())
    }

    /// [`Constraint::written`].
    pub(crate) fn written_list(&self) -> &super::WrittenList {
        &self.written
    }

    /// The names of `cx`, oldest first, for printing the two sides. Built only when a message is
    /// printed: a list kept in each constraint was n² time and memory for n constraints under n
    /// binders, which no limit saw.
    ///
    /// A variable that the text at `site` can write has the name that the text writes it by ([`Self::written`]). Every other variable
    /// has its binder's name, or `x` if that is `_`, with a suffix where the name is one that the text writes, one given
    /// already, or one that means something else there (`kept`: [`super::kept_from_an_unwritable_binder`]). So a binder that a match has
    /// superseded gives way to the one that the match bound in its place.
    pub fn names(
        &self,
        st: &Reader<'_, '_>,
        ts: &Terms,
        in_hand: &dyn Fn(u32) -> bool,
        kept: &dyn Fn(&str, bool) -> bool,
    ) -> Vec<Name> {
        let n = self.cx.lvl().0;
        let written = self.written(st, ts, in_hand);
        let variables: Vec<Variable> = (0..n)
            .map(|l| match written.get(l as usize) {
                Some(Some(name)) => Variable::Written(*name),
                // (conversion's own binders too, so that the two sides give one name to each; one with no name takes what is left over)
                None if *ts.name_str(self.binders_name(st, ts, l)) == *"_" => Variable::Nameless,
                None | Some(None) => Variable::Unwritable(self.binders_name(st, ts, l)),
            })
            .collect();
        // (conversion's own binders are no variables of the place)
        let gives_way = |l, name| l < written.len() && self.reach.gives_way(Lvl(l as u32), name);
        let also_written = self.reach.bound_with_no_entry();
        named_as_the_text_does(ts, &variables, &also_written, kept, &gives_way)
    }

    /// The name of the binder of the variable of `cx` at level `l`.
    fn binders_name(&self, st: &Reader<'_, '_>, ts: &Terms, l: u32) -> Name {
        match self.cx.lookup(st, self.cx.lvl().0 - 1 - l) {
            Some(b) => b.name,
            None => ts.name("_"),
        }
    }

    /// Of each variable of the elaborator's context beneath `cx`, oldest first: the name that the text at `site` can write it by, if any. `in_hand`:
    /// whether the variable at a level is a function that is being defined. No binder of the text stands for it, and the text writes it by its own
    /// name, unless a variable of that name hides it.
    fn written(
        &self,
        st: &Reader<'_, '_>,
        ts: &Terms,
        in_hand: &dyn Fn(u32) -> bool,
    ) -> Vec<Option<Name>> {
        let depth = self.cx.lvl().0;
        let mut written: Vec<Option<Name>> = (self.reach.writable_in(ts, depth).into_iter())
            .map(|w| w.map(|(name, _)| name))
            .collect();
        written.truncate((depth - self.own) as usize);
        for l in (0..depth - self.own).filter(|l| in_hand(*l)) {
            let own = Some(self.binders_name(st, ts, l));
            if !written.contains(&own) {
                written[l as usize] = own;
            }
        }
        written
    }

    /// Of each variable of the elaborator's context beneath `cx`, oldest first: whether no text at `site` can write it. (Of conversion's own
    /// binders it says nothing: a refusal tells of those otherwise, [`Self::conversions_own`].) `in_hand`: as for [`Self::written`].
    pub fn cannot_be_written(
        &self,
        st: &Reader<'_, '_>,
        ts: &Terms,
        in_hand: &dyn Fn(u32) -> bool,
    ) -> Vec<bool> {
        (self.written(st, ts, in_hand).iter())
            .map(Option::is_none)
            .collect()
    }

    /// [`super::Reach::parts`]
    pub(crate) fn parts(
        &self,
        ts: &Terms,
        unwritable: &[bool],
    ) -> Vec<(u32, antt_text::copy::PartOf)> {
        self.reach.parts(ts, unwritable)
    }

    /// How the two sides write the constant of an `unfold … in`.
    pub(crate) fn forms(&self, el: &super::Elab<'_>) -> super::unfold::HeldByLets {
        let depth = self.cx.lvl().0;
        super::unfold::HeldByLets::within(el, &self.reach, depth, self.cx.theory()).that_are_stuck()
    }

    /// What the elaborator made the variable at `level` of its context for, as far as the place's display tells.
    pub fn made_for(&self, level: Lvl) -> Option<super::MadeFor> {
        self.reach.made_for(level)
    }

    /// The levels of the induction hypotheses in the elaborator's context beneath `cx` that no pattern has named.
    pub fn unnamed_hypotheses(&self) -> Vec<u32> {
        let depth = self.cx.lvl().0;
        (0..depth)
            .filter(|l| self.reach.is_an_unnamed_hypothesis(Lvl(*l)))
            .collect()
    }

    /// Where the text at `site` binds the variable at `lvl` of the elaborator's context as `_` ([`super::Cx::blank_that_binds`]).
    pub(crate) fn blank_that_binds(&self, terms: &Terms, lvl: Lvl) -> Option<Span> {
        self.reach.blank_that_binds(terms, lvl)
    }

    /// Conversion's own binders, oldest first: each by its index in `cx`, and whether it is a dimension. No text binds any of them at `site`.
    pub fn conversions_own(&self, st: &Reader<'_, '_>) -> Vec<(u32, bool)> {
        let a_dimension = |i| self.cx.lookup(st, i).is_some_and(|b| b.ty == Val::INTERVAL);
        (0..self.own).rev().map(|i| (i, a_dimension(i))).collect()
    }

    /// [`records_of`] `cx`, for printing the two sides. Built only when a message is printed, as [`Constraint::names`] is.
    pub fn records(
        &self,
        st: &Reader<'_, '_>,
        metas: &super::meta::MetaCxt,
        terms: &Terms,
    ) -> Vec<Option<antt_text::copy::TypeHead>> {
        records_of(st, metas, terms, &self.cx)
    }
}

/// A variable that a late message shows, for [`named_as_the_text_does`].
#[derive(Clone, Copy)]
pub(super) enum Variable {
    /// the text at the message's place can write it, by this name
    Written(Name),
    /// no text there can write it; its binder's name
    Unwritable(Name),
    /// nothing is known of it, and it keeps its binder's name
    AsItIs(Name),
    /// a proof, which no term shows by a name, or a binder of conversion's own that has none: it takes a name that is left over
    Nameless,
}

/// The names of `variables`, oldest first. One that the text can write has the name that the text writes it by. One that no text can write has its binder's name, or `x` if
/// that is `_` or a number, with a suffix where the name is one that the text writes, one given already, or one that means something else there (`kept`:
/// [`super::kept_from_an_unwritable_binder`]). No suffix gives it another binder's name, and `kept` is told whether the name is such a made one. `gives_way`: [`super::Reach::gives_way`], by the variable's number. `also_written`: the names that the text writes there for what is not among `variables`, a `let` for one.
pub(super) fn named_as_the_text_does(
    ts: &Terms,
    variables: &[Variable],
    also_written: &[Name],
    kept: &dyn Fn(&str, bool) -> bool,
    gives_way: &dyn Fn(usize, Name) -> bool,
) -> Vec<Name> {
    let written = |v: &Variable| match v {
        Variable::Written(name) => Some(*name),
        _ => None,
    };
    let mut taken: Set<Name> = (variables.iter().filter_map(written))
        .chain(also_written.iter().copied())
        .collect();
    let binders: Set<Name> = (variables.iter())
        .filter_map(|v| match *v {
            Variable::Unwritable(name) | Variable::AsItIs(name) => Some(name),
            _ => None,
        })
        .collect();
    // (for each name without a suffix, whether it has not been tried itself, and the first suffix that has not: so a thousand binders of one name ask a thousand times, not a million)
    let mut untried: Map<Name, (bool, u64)> = Map::default();
    let mut fresh = |own: &str, of_the_context: Option<usize>| {
        // (a tuple's component is bound under its number)
        let no_name = own == "_" || own.bytes().all(|b| b.is_ascii_digit());
        let base = if no_name { "x" } else { own };
        let gives_way = of_the_context.is_some_and(|k| gives_way(k, ts.name(base)));
        let (plain, next) = untried.entry(ts.name(base)).or_insert((true, 1));
        loop {
            let spelling = match !gives_way && std::mem::take(plain) {
                true => base.into(),
                false => {
                    antt_text::print::Names::suffixed(base, std::mem::replace(next, *next + 1))
                }
            };
            let name = ts.name(&spelling);
            let made = *spelling != *own;
            let anothers = made && binders.contains(&name);
            if !kept(&spelling, made && of_the_context.is_some()) && !anothers && taken.insert(name)
            {
                break name;
            }
        }
    };
    let mut names: Vec<Option<Name>> = (variables.iter().enumerate())
        .map(|(k, v)| match *v {
            Variable::Written(name) | Variable::AsItIs(name) => Some(name),
            Variable::Unwritable(own) => Some(fresh(&ts.name_str(own), Some(k))),
            Variable::Nameless => None,
        })
        .collect();
    // (last, so that none takes a name from a variable that is shown)
    for name in names.iter_mut().filter(|name| name.is_none()) {
        *name = Some(fresh("_", None));
    }
    names.into_iter().flatten().collect()
}

/// Of each variable of `cx`, oldest first: what stands at the head of its type, as far as that is known by now ([`super::record_of_a_type_by_now`]).
fn records_of(
    st: &Reader<'_, '_>,
    metas: &super::meta::MetaCxt,
    terms: &Terms,
    cx: &KCxt,
) -> Vec<Option<antt_text::copy::TypeHead>> {
    let n = cx.lvl().0;
    (0..n)
        .map(|l| {
            let ty = cx.lookup(st, n - 1 - l)?.ty;
            super::record_of_a_type_by_now(st, metas, terms, ty)
        })
        .collect()
}

/// What a postponed BOUNDARY comparison was about, in its maker's terms, so that a failure found
/// only when a metavariable it waited for is solved reads like the one a definite mismatch
/// reports at once (rendered by the horizon): the face,
/// the two sides as the maker had them (`got` the term's own value there, `want` the
/// prescribed one), and which obligation it was.
#[derive(Clone)]
pub struct About {
    pub kind: AboutKind,
    pub face: Val,
    /// the type of the two sides. (A constraint that bears this may be a part of the comparison, at another type.)
    pub ty: Val,
    pub got: Val,
    pub want: Val,
    /// the variables that the two sides stand beneath and that no text binds at the comparison's place, outermost first
    pub unwritten: std::rc::Rc<[Val]>,
}

#[derive(Clone)]
pub enum AboutKind {
    /// a λ (or a path constructor's case) into an extension type: `what` names the term ("this
    /// λ's body", "the `loop` case")
    Ext { what: std::rc::Rc<str> },
    /// a term checked into a cubical subtype `A [φ ↦ u]`
    Sub,
    /// a tube of `former` against the cap, at `r`; `binder`: the tube's own dimension and its name, if the text names it
    TubeCap {
        r: Val,
        binder: Option<(Val, Name)>,
        former: Former,
    },
    /// a tube or face of `former` against an earlier one on `earlier`
    Overlap { earlier: Val, former: Former },
}

/// What a tube or a face was written under.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Former {
    Hcom,
    Com,
    System,
    Subtype,
    ExtType,
    /// no former: a term at `[φ ∨ ψ] → A`, elaborated once in each branch
    Partial,
}

#[derive(Clone, Debug)]
pub enum Problem {
    /// `Γ ⊢ lhs ≡ rhs : ty` (`ty = None`: as types)
    Value { ty: Option<Val>, lhs: Val, rhs: Val },
    /// two levels (§5.5)
    Level { lhs: Level, rhs: Level },
    /// the universe of `meta`'s recorded solution, under `depth` binders (its own telescope, and
    /// any further applications it was solved through — its type's codomain after `depth` Π
    /// binders is `Type level`), must be `level`: owed when the solution was recorded while it
    /// still mentioned unsolved metavariables, so that its universe could not be inferred then
    /// (§5.9 ∆, the sort step)
    Sort { meta: MetaId, level: Level },
}

impl Problem {
    pub(super) fn universe_of(meta: MetaId, level: Level) -> Self {
        Problem::Sort { meta, level }
    }
}

impl Constraint {
    /// Still waiting (not yet re-run).
    pub fn is_waiting(&self) -> bool {
        matches!(self.state, ConstraintState::Blocked { .. })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstraintState {
    /// Waiting on `on` / `on_levels`: it stands in the waiting list of each.
    Blocked {
        on: Vec<MetaId>,
        on_levels: Vec<LevelParam>,
        reason: BlockReason,
    },
    /// re-run, and it failed
    Failed,
}

/// Why two values (or types, or levels) are not unifiable: a rigid mismatch the kernel's
/// conversion found, or a solving step that can have no solution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnifyError {
    /// conversion answered "different" (the caller shows the two sides it asked about)
    Mismatch,
    /// `?m x̄ ≡ t` where `t` rigidly mentions a variable not among `x̄`: its binder's name, and its level in the comparison's context
    Scope {
        meta: MetaId,
        variable: (String, u32),
    },
    /// `?m x̄ ≡ t` where `t` rigidly mentions `?m`
    Occurs { meta: MetaId },
    /// the only candidate for `?m`, which is applied as a path, differs on a face from what `?m`'s type states there
    OffItsBoundary { meta: MetaId },
    /// a level equation with no solution (§5.5): the two levels as they stood when it failed.
    /// They are printed when the message is written (`Elab::because`), with the level
    /// metavariables solved by then substituted, as a late failure's pair is —
    /// so that the two name one level metavariable alike
    LevelUnsolvable { lhs: Level, rhs: Level },
    /// the value found for the type metavariable `?m` (a family of types if `family`) lives in
    /// the universe `Type has`, where `?m`'s own type wants one in `Type wants`: the universe
    /// obligation of a solution recorded unchecked, answered "no". The two
    /// levels as they stood then; printed when the message is written, as [`Self::LevelUnsolvable`]'s
    SolutionUniverse {
        meta: MetaId,
        family: bool,
        wants: Level,
        has: Level,
    },
    /// the value found for the type metavariable `?m` (a family of types if `family`) is in no
    /// universe, whatever the level wanted: `found` says what it is. Refused by `in_no_universe`
    /// before it is recorded, or by the same obligation after.
    /// `hint`: what to write instead, where `line_hint` knows it
    SolutionPretype {
        meta: MetaId,
        family: bool,
        found: NoUniverse,
        hint: &'static str,
    },
}

/// What stands in a type's place and is in no universe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoUniverse {
    /// a pretype: a subtype, a partial type, a function from `𝕀` or `𝔽`, or a Π with such a side
    Pretype,
    /// `𝕀` itself, which is not a type; likewise the next two
    Interval,
    /// `𝔽` itself
    Cofibrations,
    /// a `[φ]` itself
    Proofs,
}

/// What [`as_they_stand`] found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AsTheyStand {
    /// equal, whatever the open metavariables, holes and levels come to hold
    Equal,
    /// different, and nothing open — an unsolved metavariable, a hole, an open level
    /// metavariable — was met on the way: no filling repairs it
    Differ,
    /// not known equal, and the comparison met something open: it may yet become either
    Open,
}

/// `a ≡ b : ty` (with no type: as types) as the two sides stand: an open metavariable is equal to itself alone.
pub fn as_they_stand(
    cx: &Cx,
    st: &mut Reader<'_, '_>,
    ty: Option<Val>,
    a: Val,
    b: Val,
) -> AsTheyStand {
    let [ty, a, b] = [ty.unwrap_or(Val::NONE), a, b].map(|v| {
        let v = cx.k.here(st, v);
        st.solved(v)
    });
    let first = crate::values::refused::Pair::new(ty, [a, b]);
    let Some(way) = st.in_a_share(|st| st.way_to_the_refusal(cx.k.lvl().0, first)) else {
        return AsTheyStand::Open;
    };
    let mut met = way.iter().flat_map(|it| [it.ty, it.sides[0], it.sides[1]]);
    match way.last() {
        None => AsTheyStand::Equal,
        Some(last) if last.sides.iter().any(|&v| st.has_an_open_level(v)) => AsTheyStand::Open,
        _ if met.any(|v| waits_for(st, v).is_some()) => AsTheyStand::Open,
        _ => AsTheyStand::Differ,
    }
}

/// The metavariable whose solution could make the head of `v` compute, or that heads it.
pub fn waits_for(st: &mut Reader<'_, '_>, v: Val) -> Option<MetaId> {
    let w = st.through_solutions(v);
    (!w.v.waits()).then(|| st.blocker(w.v, &mut Default::default()))?
}

impl MetaCxt {
    pub(super) fn post_as_told(
        &mut self,
        (cx, site): (&Cx, Span),
        problem: Problem,
        (kind, about): (ElabErrorKind, Option<About>),
        (on, on_levels): (Vec<MetaId>, Vec<LevelParam>),
        reason: BlockReason,
    ) -> ConstraintId {
        let c = Constraint {
            cx: cx.k.clone(),
            reach: cx.reach(),
            written: cx.written_list(),
            problem,
            site,
            kind,
            about,
            guard: None,
            state: ConstraintState::Blocked {
                on: on.clone(),
                on_levels: on_levels.clone(),
                reason,
            },
            posted: 0,
            own: 0,
            demanded: Vec::new(),
        };
        self.postpone(c, &on, &on_levels)
    }
}

/// Whether the closed term `t` mentions `m`, directly or through solutions.
pub(crate) fn occurs_in(ts: &Terms, mcx: &MetaCxt, m: MetaId, t: TmId) -> bool {
    let (mut todo, mut met, mut found) = (vec![t], Set::<MetaId>::default(), false);
    while let Some(t) = todo.pop() {
        ts.for_each_reachable(&[t], |_, node| {
            if let Tm::Meta(it) = node
                && met.insert(it)
            {
                found |= it == m;
                todo.extend(mcx.entry(it).solution());
            }
        });
    }
    found
}

pub(crate) use crate::elab::by_number::ByNumber;
