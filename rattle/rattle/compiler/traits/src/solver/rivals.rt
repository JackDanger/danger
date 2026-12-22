// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose headers fit one bound. Their own bounds keep them apart, so at most one holds, unless a
//! named impl meets such a bound.
//!
//! A *screening* asks whether an impl's bounds fail. It solves them over copies of the unknowns, and
//! then forgets what it found.

ghost { from Rattle.traits.specs.Assumptions use HasAsked };
ghost { from Rattle.traits.specs.Pending use CanAsk, IsFinding };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use HasGenerics, HasItsParameters, Knows };
ghost { from Rattle.types.specs.Known use AddsFrom, AddsNothing, AreEnough, IsIn, WhereKnown };
ghost {
  from Rattle.types.specs.Ranges use
    AddsGoals, HasAll, HasBoth, HasGoal, HasGoals, KeepsFirst, count
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::pending::{Finding, Outcome, Search, Subgoals};
use super::{Asked, Found, Progress, Solver};
use crate::Pretense;
use crate::bounds::{as_bound, trait_in, unify_arguments, with_fresh_unknowns};
use crate::built_in::Rule;
use crate::check::overlap;
use crate::impls::{candidate, is_fallback};
use crate::matching::{Fit, match_header};
use base::{ItemId, SmallVec};
use limits::Limit;
use std::mem;
use types::proved::Inference;
use types::{Checkpoint, Goal, Head, Item, ItemKind, LangItem, Origin, Parameter, Ty, UnknownKind};

/// A bound, and the impls that are being screened for it.
#[derive(Drop)]
pub(crate) struct Rivals {
    asked: Asked,
    /// How many goals there were before any screening.
    start: usize,
    /// If every impl is ruled out, this one gives the goals that fail. A fallback is screened with none.
    first: Option<ItemId>,
    current: ItemId,
    waiting: SmallVec<ItemId>,
    /// Those that weren't ruled out.
    left: SmallVec<ItemId>,
    may_nest: bool,
    /// How many of `left` deeper screenings might have ruled out.
    cut_short: usize,
    /// Whether the search around these screenings was cut short before them.
    was_cut_short: bool,
}

impl Rivals {
    /// For when all are screened. Two impls may be left at any limit. If one is left, isn't a fallback
    /// and has no unknowns, then solving its bounds decides what its screening didn't.
    fn depends_on_limit(&self) -> bool {
        let is_solved_next = self.left.len() == 1
            && self.first.is_some()
            && self.asked.at_once.is_some();
        self.cut_short > 0 && self.left.len().saturating_sub(self.cut_short) < 2 && !is_solved_next
    }
}

/// A screening under way.
#[derive(Clone, Copy)]
pub(super) struct Screening {
    checkpoint: Checkpoint,
    pub(super) subgoals: Subgoals,
    header_fits: bool,
}

impl Screening {
    /// Whether the impl can't meet the bound, for any values of its unknowns.
    pub(super) fn end(
        &self,
        inference: &mut Inference,
        progress: Progress,
        next: &mut Vec<Goal>,
    ) -> bool
        requires start { self.now.subgoals.start ≤ length next.old }
        requires count { self.now.checkpoint.types ≤ count inference.old.table }
        ensures known { WhereKnown inference.old.table (λ items. Knows items inference.new.table) }
        ensures count { self.now.checkpoint.types ≤ count inference.new.table }
        ensures kept { KeepsFirst self.now.subgoals.start next.old next.new }
        ensures length { length next.new ≡ self.now.subgoals.start }
    {
        next.truncate(self.subgoals.start);
        // A budget that has run out stays spent.
        if inference.spent() <= self.subgoals.budget.types {
            inference.rewind(self.checkpoint);
        } else {
            inference.give_up();
        }
        !self.header_fits || progress == Progress::Failed
    }
}

impl<'a> Solver<'a> {
    /// Whether two impls, each with its header, could both hold for some types, whatever other
    /// crates add.
    pub(crate) fn may_both_hold(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        first: (&Item, Ty),
        second: (&Item, Ty),
    ) -> bool
        requires ready { IsReady self.now inference.old }
        requires first { IsIn self.now.items.now first.0.now × Has first.0.now.table first.1 }
        requires second { IsIn self.now.items.now second.0.now × Has second.0.now.table second.1 }
        ensures { Continues self.now inference.old inference.new }
    {
        let (left, right) = (
            inference.fresh_arguments(first.0),
            inference.fresh_arguments(second.0),
        );
        let a = inference.instantiate(first.0.table(), first.1, left.as_slice(), &mut Vec::new());
        let b = inference.instantiate(
            second.0.table(),
            second.1,
            right.as_slice(),
            &mut Vec::new(),
        );
        if !unify_headers(inference, a, b) {
            return false;
        }
        if (self.goes_by_header(trait_id) && !is_fallback(second.0))
            || inference.is_too_large(a, self.items.limits())
        {
            return true;
        }

        let screener = Solver {
            items: self.items,
            impls: self.impls,
            item: self.item,
            nesting: self.nesting,
            assumed: SmallVec::new(),
            declared_contests: SmallVec::new(),
            pretense: Pretense::OtherCrates,
            trust: self.trust,
            asker: Some(inference.new_asker()),
            screenings: 1,
            held: next_unknown(inference),
        };
        let mut goals = inference.take_goals();
        require_screened(inference, first.0, a, left.as_slice(), &mut goals);
        require_screened(inference, second.0, a, right.as_slice(), &mut goals);
        if screener.lacks_held_impl(inference, trait_id, &goals) {
            inference.return_goals(goals);
            return false;
        }
        let may_hold = screener.solve_all(inference, goals) != Progress::Failed;
        if inference.set_cut_short(false) && may_hold {
            self.cut_short(inference);
        }
        may_hold
    }

    /// Whether a type holds a witness that no known impl could be, with a name or without.
    fn lacks_held_impl(&self, inference: &Inference, trait_id: ItemId, goals: &[Goal]) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { HasGoals inference.now.table goals.now }
    {
        let takes_names = self.takes_names(trait_id);
        for &goal in goals {
            if self.is_held_of_nothing(inference, goal, takes_names) {
                return true;
            }
        }
        false
    }

    fn takes_names(&self, trait_id: ItemId) -> bool {
        matches!(self.items.find(trait_id), Some(item) if item.takes_named_impls())
    }

    /// A later crate's name may still be that witness, so then a type has to be free to have two impls.
    /// This goes by headers, since a name may also meet an impl's own bounds, or what a fallback needs.
    fn is_held_of_nothing(&self, inference: &Inference, goal: Goal, may_have_two: bool) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { HasGoal inference.now.table goal }
    {
        let Goal::Holds { bound, witness } = goal else {
            return false;
        };
        let Some((trait_id, subject)) = as_bound(inference, bound) else {
            return false;
        };
        let asked = Asked {
            trait_id,
            self_ty: inference.resolve(subject),
            whole: Some(bound),
            at_once: None,
        };
        self.is_held(inference, witness)
            && (may_have_two || !self.takes_names(trait_id))
            && self.impls.fallback(trait_id).is_none()
            && !self.has_candidate(inference, trait_id, asked.self_ty)
            && !self.may_fit_missing_impl(inference, &asked)
            && !self.has_named_candidate(inference, &asked)
            && self.is_knowable(inference, &asked, bound)
    }

    fn has_named_candidate(&self, inference: &Inference, asked: &Asked) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        for &id in self.impls.named(asked.trait_id) {
            if self.fit_of(inference, asked, id) != Fit::No {
                return true;
            }
        }
        false
    }

    /// The language's rules and the prover find these impls by their headers alone. The rule for
    /// `Future` is only for async blocks, and its impls are found as any trait's are.
    fn goes_by_header(&self, trait_id: ItemId) -> bool {
        !matches!(self.impls.rule(trait_id), None | Some(Rule::Future))
            || self.items.lang(LangItem::Model) == Some(trait_id)
            || self.items.lang(LangItem::Owns) == Some(trait_id)
    }

    /// Whether a screening has to leave this witness open. A type holds it, so it may be a named impl.
    #[inline]
    pub(super) fn is_held(&self, inference: &Inference, witness: Ty) -> bool
        requires { Has inference.now.table witness }
    {
        self.held > 0 && matches!(inference.head(witness), Head::Unknown(it) if it < self.held)
    }

    /// Whether the impl's bounds could fail, and another impl's header could fit.
    pub(super) fn has_rival(
        &self,
        inference: &Inference,
        asked: &Asked,
        head: Head,
        item: &Item,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        if !has_bounds(item) || is_promised(item) {
            return false;
        }
        let mut room = Vec::new();
        let for_head = self.impls.for_bound(inference, asked, head, &mut room);
        for &id in for_head.iter().chain(self.impls.blanket(asked.trait_id)) {
            if id != item.id() && self.fit_of(inference, asked, id) != Fit::No {
                return true;
            }
        }
        false
    }

    /// `first` fits. This gives `None` unless an impl that could fit has a header that overlaps its own.
    #[inline(never)]
    pub(super) fn find_among_rivals(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        head: Head,
        first: ItemId,
        next: &Vec<Goal>,
    ) -> Option<Finding<'a>>
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has {
            IfSome result (IsFinding self.now inference.new next.now next.now)
        }
    {
        let mut waiting = SmallVec::new();
        let mut room = Vec::new();
        let for_head = self.impls.for_bound(inference, asked, head, &mut room);
        for &id in for_head.iter().chain(self.impls.blanket(asked.trait_id)) {
            if id != first
                && self.fit_of(inference, asked, id) != Fit::No
                && self.headers_overlap(inference, asked.trait_id, first, id)
            {
                waiting.push(id);
            }
        }
        if waiting.is_empty() {
            return None;
        }
        if !self.may_screen(inference) {
            return Some(Outcome::Ready(Found::Unsure));
        }

        Some(Outcome::Needs(Search::Rivals(Box::new(Rivals {
            asked: *asked,
            start: next.len(),
            first: Some(first),
            current: first,
            waiting,
            left: SmallVec::new(),
            may_nest: false,
            cut_short: 0,
            was_cut_short: inference.is_cut_short(),
        }))))
    }

    /// The search goes on to the trait's other impls only if this one is ruled out.
    pub(crate) fn screen_fallback(
        &self,
        inference: &Inference,
        asked: &Asked,
        fallback: ItemId,
        next: &Vec<Goal>,
    ) -> Finding<'a>
        ensures {
            CanAsk self.now.items.now inference.now.table asked.now
            → IsFinding self.now inference.now next.now next.now result
        }
    {
        if !self.may_screen(inference) {
            return Outcome::Ready(Found::Unsure);
        }
        Outcome::Needs(Search::Rivals(Box::new(Rivals {
            asked: *asked,
            start: next.len(),
            first: None,
            current: fallback,
            waiting: SmallVec::new(),
            left: SmallVec::new(),
            may_nest: true,
            cut_short: 0,
            was_cut_short: inference.is_cut_short(),
        })))
    }

    /// If the limit forbids it, this calls `cut_short`.
    fn may_screen(&self, inference: &Inference) -> bool {
        if self.screenings < self.items.limits().max_nested_screenings {
            return true;
        }
        if self.screenings < u32::MAX {
            self.cut_short(inference);
        }
        false
    }

    /// Gives up on an answer that depends on the limit. Inside a screening it only notes that, since
    /// the screening may fail anyway.
    fn cut_short(&self, inference: &Inference) {
        if self.screenings == 0 {
            inference.give_up_at(Limit::NestedScreenings);
        } else {
            inference.set_cut_short(true);
        }
    }

    fn headers_overlap(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        first: ItemId,
        second: ItemId,
    ) -> bool
        requires { IsReady self.now inference.old }
        ensures { Continues self.now inference.old inference.new }
    {
        let (Some(a), Some(b)) = (
            candidate(self.items, first, trait_id),
            candidate(self.items, second, trait_id),
        ) else {
            return false;
        };
        let checkpoint = inference.checkpoint();
        let is_shared = overlap(inference, a, b);
        inference.rewind(checkpoint);
        is_shared
    }

    fn fit_of(&self, inference: &Inference, asked: &Asked, id: ItemId) -> Fit
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        let Some((item, header)) = candidate(self.items, id, asked.trait_id) else {
            return Fit::No;
        };
        let (self_fit, others_fit) = match_header(
            inference,
            item.table(),
            header,
            asked.self_ty,
            asked.whole,
            &mut SmallVec::new(),
        );
        self_fit.max(others_fit)
    }

    /// Adds the goals of the current impl's bounds, and gives the solver for them.
    pub(super) fn begin_screening(
        &self,
        inference: &mut Inference,
        rivals: &Rivals,
        next: &mut Vec<Goal>,
    ) -> (Screening, Solver<'a>)
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table rivals.now.asked }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures start { result.0.subgoals.start ≡ length next.old }
        ensures count { result.0.checkpoint.types ≡ count inference.old.table }
        ensures items { result.1.items.now ≡ self.now.items.now }
        ensures ready { IsReady result.1 inference.new }
    {
        inference.set_cut_short(false);
        let checkpoint = inference.checkpoint();
        let subgoals = Subgoals::afresh(self.items, inference, next.len());
        let held = self.require_rival(inference, &rivals.asked, rivals.current, next);

        let screening = Screening {
            checkpoint,
            subgoals,
            header_fits: held.is_some(),
        };
        let screener = Solver {
            items: self.items,
            impls: self.impls,
            item: self.item,
            nesting: self.nesting,
            assumed: SmallVec::from_slice(self.assumed.as_slice()),
            declared_contests: SmallVec::from_slice(self.declared_contests()),
            pretense: self.pretense,
            trust: self.trust,
            asker: self.another_asker(inference),
            screenings: if rivals.may_nest {
                self.screenings.saturating_add(1)
            } else {
                u32::MAX
            },
            held: held.unwrap_or(0),
        };
        (screening, screener)
    }

    /// If the impl's header fits a copy of the bound, this gives a number above the copy's unknowns.
    fn require_rival(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        id: ItemId,
        next: &mut Vec<Goal>,
    ) -> Option<u32>
        requires { CanAsk self.now.items.now inference.old.table asked.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
    {
        let (item, header) = candidate(self.items, id, asked.trait_id)?;
        let whole = asked.bound(self.items(), inference);
        let bound = with_fresh_unknowns(inference, whole);
        let arguments = inference.fresh_arguments(item);
        let instance = inference.instantiate(
            item.table(),
            header,
            arguments.as_slice(),
            &mut Vec::new(),
        );
        if !unify_arguments(inference, instance, bound) {
            return None;
        }

        let held = next_unknown(inference);
        if !inference.is_too_large(instance, self.items.limits()) {
            require_screened(inference, item, instance, arguments.as_slice(), next);
        }
        Some(held)
    }

    /// One that fits and has no bounds is taken when it is met first, so it wins in any order.
    fn plain_rival(&self, inference: &Inference, rivals: &Rivals) -> Option<ItemId>
        requires ready { IsReady self.now inference.now }
        requires asked { CanAsk self.now.items.now inference.now.table rivals.now.asked }
    {
        rivals.first?;
        for &id in rivals.left.as_slice() {
            if !has_bounds(self.items.find(id)?)
                && self.fit_of(inference, &rivals.asked, id) == Fit::Yes
            {
                return Some(id);
            }
        }
        None
    }

    /// Goes on once the current impl has been screened.
    pub(super) fn after_screening(
        &self,
        inference: &mut Inference,
        mut rivals: Rivals,
        is_ruled_out: bool,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table rivals.asked }
        requires start { rivals.start ≡ length next.old }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        let is_cut_short = inference.set_cut_short(rivals.was_cut_short);
        if !is_ruled_out {
            rivals.left.push(rivals.current);
            rivals.cut_short = rivals.cut_short.saturating_add(usize::from(is_cut_short));
        }
        // Screenings that start no others are cheap, and are usually enough.
        if rivals.waiting.is_empty() && rivals.left.len() > 1 && !rivals.may_nest {
            rivals.may_nest = true;
            mem::swap(&mut rivals.waiting, &mut rivals.left);
        }
        if let Some(id) = rivals.waiting.pop() {
            rivals.current = id;
            return Outcome::Needs(Search::Rivals(Box::new(rivals)));
        }

        if rivals.depends_on_limit() {
            self.cut_short(inference);
        }
        let sole = match rivals.left.as_slice() {
            &[] => rivals.first,
            &[only] if rivals.first.is_some() => Some(only),
            _ => match self.plain_rival(inference, &rivals) {
                Some(id) => Some(id),
                None => return Outcome::Ready(Found::Unsure),
            },
        };
        let head = inference.head(rivals.asked.self_ty);
        self.find_default(inference, &rivals.asked, head, sole, next)
    }
}

pub(super) fn has_bounds(item: &Item) -> bool {
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(_) = parameter {
            return true;
        }
    }
    false
}

/// What an `impl Trait` promises comes before any blanket impl.
fn is_promised(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Impl(it) if matches!(it.origin(), Origin::Opaque(_)))
}

/// A number above those of all the unknowns so far.
fn next_unknown(inference: &mut Inference) -> u32
    ensures { AddsNothing inference.old.table inference.new.table }
{
    let mark = inference.fresh(UnknownKind::Any);
    match inference.head(mark) {
        Head::Unknown(it) => it,
        _ => u32::MAX,
    }
}

/// Adds a goal for each of an impl's bounds. An argument that isn't in its header gets a later
/// unknown, which the screening may set.
fn require_screened(
    inference: &mut Inference,
    item: &Item,
    instance: Ty,
    arguments: &[Ty],
    goals: &mut Vec<Goal>,
)
    requires generics { HasGenerics item.now }
    requires count { HasItsParameters item.now }
    requires has { Has inference.old.table instance }
    requires enough { AreEnough item.now arguments.now }
    requires arguments { HasAll inference.old.table arguments.now }
    ensures known { AddsFrom inference.old.table inference.new.table item.now.table }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
{
    let mut own = SmallVec::new();
    for &argument in arguments {
        let is_free = inference.unknown_kind(argument).is_some()
            && !inference.contains(instance, inference.head(argument));
        own.push(if is_free {
            inference.fresh(UnknownKind::Any)
        } else {
            argument
        });
    }
    inference.require_bounds(item, own.as_slice(), goals);
}

/// The only two traits whose impls compete are `Into` and `From`, which take their types in opposite orders.
fn unify_headers(inference: &mut Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth inference.old.table a b }
    ensures { AddsNothing inference.old.table inference.new.table }
{
    if trait_in(inference.head(a)) == trait_in(inference.head(b)) {
        return unify_arguments(inference, a, b);
    }
    let (source, target) = (inference.child(a, 0), inference.child(a, 1));
    let (result, argument) = (inference.child(b, 0), inference.child(b, 1));
    inference.unify(source, argument) && inference.unify(target, result)
}
