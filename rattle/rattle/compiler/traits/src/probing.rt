// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Asking whether a bound could hold, without setting any unknown.
//!
//! Method lookup moves on when the answer is no. So a wrong answer quietly calls another method,
//! and this says when it can't tell.
//!
//! To *guess* is to take a type from an assumption that suggests it but doesn't force it. That
//! is supported only where the order of goals can't matter. Any other goal that a guess might
//! decide is *contested*, and typeck refuses a body that doesn't settle it the same way.

mod contests;

ghost { from Rattle.traits.specs.Assumptions use HasAsked };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed };
ghost { from Rattle.types.specs.Known use IsItem, IsTrait };
ghost { from Rattle.types.specs.Ranges use HasGoal, HasGoals };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use crate::Progress;
use crate::bounds::with_fresh_unknowns;
use crate::built_in::Rule;
use crate::proved::Solver;
use crate::solver::{Asked, Budget};
use base::{ItemId, SmallVec};
pub(crate) use contests::declared_contests;
use types::proved::Inference;
use types::{Goal, Head, LangItem, Survey, Ty, UnknownKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Implements {
    No,
    /// For some of the trait's arguments, and some values of the unknowns.
    Maybe,
    /// The solver reached one of its limits.
    TooComplex,
    /// Like `Maybe`, but a guess on the way might turn the answer into no.
    Contested,
}

/// Impls that core doesn't have yet, which a solver can pretend to have. No code exists for them,
/// so its witnesses are thrown away.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Pretense {
    Nothing,
    MissingImpls,
    /// Those, and any other that the library could gain for one of its own types.
    AnyLibraryImpl,
    /// An impl with a `?Sized` parameter, where that would have no size.
    UnsizedArguments,
    /// The missing impls. It also lets an associated type differ by a witness. Only method lookup asks this.
    AnyWitness,
    /// The missing impls, and any that another crate could add. Only the check for overlap asks this.
    OtherCrates,
    /// `Drop` for each parameter and associated type, which the dialect's types leave unwritten.
    ImplicitDrops,
}

impl<'a> Solver<'a> {
    /// It counts the impls of [`Pretense`], so that a missing one is an error and not another method.
    pub fn probe(&self, inference: &mut Inference, trait_id: ItemId, self_ty: Ty) -> Implements
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        let asked = Asked {
            trait_id,
            self_ty,
            whole: None,
            at_once: None,
        };
        if !self.has_candidate(inference, trait_id, self_ty)
            && !self.may_fit_missing_impl(inference, &asked)
        {
            return Implements::No;
        }
        let progress = match inference.survey(self_ty, self.items().limits()) {
            Survey::TooLarge => Progress::GaveUp,
            Survey::Known if self.plainly_implements(inference, trait_id, self_ty) =>
                Progress::Solved,
            _ => self.attempt_any(inference, trait_id, self_ty),
        };

        match progress {
            Progress::Solved | Progress::Stuck => if self.is_contested_lookup(
                inference, trait_id, self_ty,
            ) {
                Implements::Contested
            } else {
                Implements::Maybe
            },
            Progress::Failed => Implements::No,
            Progress::GaveUp => Implements::TooComplex,
        }
    }

    fn plainly_implements(&self, inference: &mut Inference, trait_id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        // A trait's last parameter is its witness.
        if self.items().known(trait_id).generics().parameters().len() > 2 {
            return false;
        }
        let checkpoint = inference.checkpoint();
        let (budget, mut goals) = (Budget::new(self.items(), inference), inference.take_goals());
        let found = self.find_at_once(Some(budget), inference, trait_id, self_ty, &mut goals);
        inference.return_goals(goals);
        inference.rewind(checkpoint);
        found.is_some()
    }

    /// Whether a trait has a blanket impl, and a bound gives `One` of a `type One: Base<Item = ..>`.
    /// That `Item` then has two readings, but no method of `IntoIterator` names it.
    pub fn blanket_meets_two_readings(&self, inference: &Inference, trait_id: ItemId) -> bool
        requires { IsReady self.now inference.now }
    {
        if !self.impls().has_blanket(self.items(), trait_id) {
            return false;
        }
        for &assumed in self.assumed() {
            if self.items().lang(types::LangItem::IntoIterator) != Some(assumed.trait_id())
                && gives_a_tied_type(self.items(), inference, assumed.trait_id(), assumed.bound())
            {
                return true;
            }
        }
        false
    }

    /// Whether an inherent impl's bounds can't hold at this type, whatever is inferred later.
    pub fn fails_impl(&self, inference: &mut Inference, id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_item { IsItem self.now.items.now id }
        ensures { Continues self.now inference.old inference.new }
    {
        let item = self.items().known(id);
        let types::ItemKind::Impl(header) = item.kind() else {
            return false;
        };
        if inference.survey(self_ty, self.items().limits()) == Survey::TooLarge {
            return false;
        }

        let checkpoint = inference.checkpoint();
        let found = with_fresh_unknowns(inference, self_ty);
        let (arguments, mut goals) = (inference.fresh_arguments(item), Vec::new());
        let declared = inference.instantiate(
            item.table(),
            header.self_ty(),
            arguments.as_slice(),
            &mut goals,
        );
        inference.require_bounds(item, arguments.as_slice(), &mut goals);
        let fails = inference.unify(declared, found) && self.any_fails(inference, &goals);
        inference.rewind(checkpoint);
        fails
    }

    /// Like a probe of a trait, this overlooks a lacking marker, and which witness a type holds.
    fn any_fails(&self, inference: &mut Inference, goals: &[Goal]) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { HasGoals inference.old.table goals.now }
        ensures { Continues self.now inference.old inference.new }
    {
        for &goal in goals {
            if self.surely_fails(inference, goal) {
                return true;
            }
        }
        false
    }

    fn surely_fails(&self, inference: &mut Inference, goal: Goal) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { HasGoal inference.old.table goal }
        ensures { Continues self.now inference.old inference.new }
    {
        let Goal::Holds { bound, .. } = goal else {
            return false;
        };
        if self.attempt(inference, bound) != Progress::Failed {
            return false;
        }
        let loose = self.without_witnesses(inference, bound);
        self.attempt_with(Pretense::AnyWitness, inference, loose) == Progress::Failed
    }

    /// With any arguments for the trait.
    fn attempt_any(&self, inference: &mut Inference, trait_id: ItemId, self_ty: Ty) -> Progress
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        let checkpoint = inference.checkpoint();
        let bound = self.bound_with_any(inference, trait_id, self_ty);
        let mut progress = self.attempt(inference, bound);
        if progress == Progress::Failed {
            let loose = self.without_witnesses(inference, bound);
            progress = self.attempt_with(Pretense::AnyWitness, inference, loose);
        }
        inference.rewind(checkpoint);
        progress
    }

    fn bound_with_any(&self, inference: &mut Inference, trait_id: ItemId, self_ty: Ty) -> Ty
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { Has inference.new.table result }
    {
        let mut arguments = SmallVec::new();
        arguments.push(self_ty);
        let count = self.items().known(trait_id).generics().parameters().len();
        while arguments.len() < count.saturating_sub(1) {
            arguments.push(inference.fresh(UnknownKind::Any));
        }

        inference.make(
            Head::Bound {
                trait_id,
                binds: 0,
                has_self: true,
            },
            &[],
            arguments.as_slice(),
        )
    }

    /// A trait's associated type at a copy of this type, if that may implement it. The copy has its own
    /// unknowns, so the result is only for comparing.
    pub fn possible_part(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        index: u32,
        self_ty: Ty,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let ty = inference.fresh(UnknownKind::Any);
        if inference.is_too_large(self_ty, self.items().limits()) {
            return Some(ty);
        }

        let copy = with_fresh_unknowns(inference, self_ty);
        let bound = self.bound_with_any(inference, trait_id, copy);
        let witness = inference.fresh(UnknownKind::Any);
        if self.solve(inference, Goal::Holds { bound, witness }, &mut Vec::new())
            == Progress::Failed
        {
            return None;
        }
        self.solve(
            inference,
            Goal::Part { witness, index, ty },
            &mut Vec::new(),
        );
        Some(ty)
    }

    /// Whether the bound could hold, for some value of its unknowns.
    pub fn may_hold(&self, inference: &mut Inference, bound: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table bound }
        ensures { Continues self.now inference.old inference.new }
    {
        inference.is_too_large(bound, self.items().limits())
            || self.attempt(inference, bound) != Progress::Failed
    }

    /// Whether a bound fails only for want of these impls.
    pub fn needs(&self, pretense: Pretense, inference: &mut Inference, bound: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table bound }
        ensures { Continues self.now inference.old inference.new }
    {
        !inference.is_too_large(bound, self.items().limits())
            && self.attempt(inference, bound) == Progress::Failed
            && self.attempt_with(pretense, inference, bound) != Progress::Failed
    }

    pub(crate) fn may_fit_missing_impl(&self, inference: &Inference, asked: &Asked) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
    {
        let ty = asked.self_ty;
        if self.pretense() == Pretense::AnyLibraryImpl
            && self.may_gain_impl(asked.trait_id, inference.head(ty))
        {
            return true;
        }
        match self.items().known(asked.trait_id).lang() {
            Some(LangItem::Deref | LangItem::DerefMut) => {
                let head = inference.head(ty);
                self.is_pointer(inference, ty)
                    || matches!(head, Head::Named(id) if self.items().lang(LangItem::PinRef) == Some(id))
            }
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce) => {
                self.is_pointer(inference, ty)
                    && self.may_be_called(inference, inference.child(ty, 0))
            }
            Some(lang) => crate::operators::may_be_left_out(inference, lang, asked),
            None => false,
        }
    }

    /// It leaves out `Into`, which another trait gives, and `Iterator`, which no iterator lacks.
    fn may_gain_impl(&self, trait_id: ItemId, head: Head) -> bool
        requires { IsTrait self.now.items.now trait_id }
    {
        let lang = self.items().known(trait_id).lang();
        if let Some(rule) = self.impls().rule(trait_id) {
            let Head::Named(id) = head else {
                return false;
            };
            if rule == Rule::Copy && self.is_never_copy(id) {
                return false;
            }
            // A returned `impl Trait` may hide a type that has the marker.
            return self.goes_by_fields(trait_id) || (rule != Rule::Call && self.is_in_library(id));
        }
        if !self.is_in_library(trait_id)
            || matches!(lang, Some(LangItem::Into | LangItem::Iterator))
        {
            return false;
        }
        lang == Some(LangItem::TryFrom)
            || match head {
                Head::Named(id) => self.is_in_library(id),
                _ => !matches!(head, Head::Parameter(_) | Head::Part(_)),
            }
    }

    /// A type with a destructor can't be `Copy`, and one that is only `Clone` isn't meant to be.
    fn is_never_copy(&self, id: ItemId) -> bool {
        let items = self.items();
        // A reader may expect the first to be `Copy` all the same, and the second can be.
        if matches!(items.find(id), Some(item) if item.name() == "Arguments" || item.name() == "ManuallyDrop")
        {
            return false;
        }
        matches!(items.find(id), Some(item) if matches!(item.kind(), types::ItemKind::Type(it) if it.has_written_drop()))
            || matches!(items.lang(LangItem::Clone), Some(clone) if self.impls().has_for_head(items, clone, Head::Named(id)))
    }

    pub(crate) fn is_in_library(&self, id: ItemId) -> bool {
        matches!(self.items().find(id), Some(item) if item.is_in_library())
    }

    /// A reference or a box, wide or not.
    fn is_pointer(&self, inference: &Inference, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        let Head::Named(id) = inference.head(ty) else {
            return matches!(inference.head(ty), Head::Reference(_));
        };
        self.items().known_definition(id).dyn_form().is_some()
            || matches!(
                self.items().known(id).lang(),
                Some(
                    LangItem::RefSlice
                        | LangItem::MutSlice
                        | LangItem::RefDyn
                        | LangItem::MutDyn
                        | LangItem::PinDyn
                        | LangItem::BoxDyn
                        | LangItem::PinBoxDyn
                )
            )
    }

    fn may_be_called(&self, inference: &Inference, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        let mut callee = ty;
        while self.is_pointer(inference, callee) {
            callee = inference.child(callee, 0);
        }
        for lang in [LangItem::Fn, LangItem::FnMut, LangItem::FnOnce] {
            if let Some(trait_id) = self.items().lang(lang)
                && (self.has_candidate(inference, trait_id, callee)
                    || self.dyn_lists(inference, callee, trait_id, true))
            {
                return true;
            }
        }
        match self.items().lang(LangItem::DynFnOnce) {
            Some(shim) => self.dyn_lists(inference, callee, shim, false),
            None => false,
        }
    }

    pub(crate) fn goes_by_fields(&self, trait_id: ItemId) -> bool {
        matches!(
            self.impls().rule(trait_id),
            Some(Rule::Send | Rule::Sync | Rule::Unpin)
        )
    }

    pub(crate) fn attempt(&self, inference: &mut Inference, asked: Ty) -> Progress
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table asked }
        ensures { Continues self.now inference.old inference.new }
    {
        let checkpoint = inference.checkpoint();
        let bound = with_fresh_unknowns(inference, asked);
        let witness = inference.fresh(UnknownKind::Any);
        let mut stuck = inference.take_goals();
        let progress = self.solve(inference, Goal::Holds { bound, witness }, &mut stuck);

        inference.return_goals(stuck);
        inference.rewind(checkpoint);
        progress
    }
}

/// A closure may capture one.
pub(crate) fn has_parameter(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    inference.any_part(ty, |part| {
        matches!(
            inference.head(part),
            Head::Parameter(_) | Head::Closure(_) | Head::AsyncBlock(_)
        )
    })
}

fn gives_a_tied_type(
    items: &types::Items,
    inference: &Inference,
    trait_id: ItemId,
    bound: Ty,
) -> bool
    requires closed { IsClosed items.now }
    requires has { Has inference.now.table bound }
{
    let Some(item) = items.find_known(trait_id) else {
        return false;
    };
    for &given in inference.children(bound) {
        if let Head::Binding(part) = inference.head(given)
            && is_tied(item.table(), part)
        {
            return true;
        }
    }
    false
}

/// Whether a bound on a trait's part gives an associated type.
fn is_tied(table: &types::Table, part: u32) -> bool {
    for index in 0..table.len() {
        let bound = Ty::from_index(index);
        if matches!(table.head_at(bound), Head::Bound { .. })
            && let Some(&subject) = table.children_at(bound).first()
            && let Some(&last) = table.children_at(bound).last()
            && table.head_at(subject) == Head::Part(part)
            && matches!(table.head_at(last), Head::Binding(_))
        {
            return true;
        }
    }
    false
}
