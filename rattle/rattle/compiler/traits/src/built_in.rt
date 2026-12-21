// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witnesses that come from rules of the language.

ghost { from Rattle.traits.specs.Assumptions use HasAsked };
ghost { from Rattle.traits.specs.Conditions use KnowsCondition };
ghost {
  from Rattle.traits.specs.Pending use
    CanAsk, CanRequire, IsAdvanced, IsBuilt, IsFinding, NeedsTraits
};
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.traits.types use solver-pending-Building as Building };
ghost { from Rattle.types.specs.Known use AddsHead, IsTrait, Keeps };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };

use crate::assumed::has_supertrait;
use crate::bounds::trait_in;
use crate::parts::signature_of;
use crate::Pretense;
use crate::proved::Solver;
use crate::solver::pending::{Advanced, Building, Finding, Outcome, Trial};
use crate::solver::{Asked, Budget, Found};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Access, Goal, Head, Items, LangItem, Ty, UnknownKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rule {
    Copy,
    Drop,
    /// `Fn`, `FnMut` and `FnOnce`.
    Call,
    Future,
    /// A `dyn` lists `Drop`.
    DynDrop,
    FnPtr,
    /// Any type passes here, and the prover checks it.
    Unconditional,
    /// Its one impl gets its arguments from `solver/spelling.rt`.
    Spelled,
    /// Its one impl is only for a struct or an enum that has no type parameter.
    NotGeneric,
    /// Its one impl is only for an enum.
    IsEnum,
    /// For a named type, these three come from the conditions that its crate infers.
    Send,
    Sync,
    Unpin,
}

/// Whether a crate may write an impl, of a trait with this rule, for a type with this head.
pub(crate) fn may_have_impl(rule: Option<Rule>, head: Head) -> bool {
    match rule {
        None | Some(Rule::Spelled | Rule::NotGeneric | Rule::IsEnum) => true,
        Some(Rule::DynDrop | Rule::FnPtr | Rule::Unconditional) => false,
        Some(Rule::Call | Rule::Future) => matches!(head, Head::Named(_) | Head::Reference(_)),
        Some(_) => matches!(head, Head::Named(_)),
    }
}

pub(crate) fn rules(items: &Items) -> Vec<(ItemId, Rule)> {
    let all = [
        (LangItem::Drop, Rule::Drop),
        (LangItem::Copy, Rule::Copy),
        (LangItem::Fn, Rule::Call),
        (LangItem::FnMut, Rule::Call),
        (LangItem::FnOnce, Rule::Call),
        (LangItem::Future, Rule::Future),
        (LangItem::DynDrop, Rule::DynDrop),
        (LangItem::FnPtr, Rule::FnPtr),
        (LangItem::Unconditional, Rule::Unconditional),
        (LangItem::Spelled, Rule::Spelled),
        (LangItem::NotGeneric, Rule::NotGeneric),
        (LangItem::IsEnum, Rule::IsEnum),
        (LangItem::Send, Rule::Send),
        (LangItem::Sync, Rule::Sync),
        (LangItem::Unpin, Rule::Unpin),
    ];

    let mut rules = Vec::new();
    for (lang, rule) in all {
        if let Some(id) = items.lang(lang) {
            rules.push((id, rule));
        }
    }
    rules
}

/// What a rule asks of a type.
#[derive(Clone, Copy)]
enum Condition {
    Always,
    Never,
    /// That it is a closure or a function with the bound's parameters.
    Callable,
    /// That each type in it implements this trait.
    Contents(ItemId),
    /// That it implements this other trait.
    Itself(ItemId),
    /// What this struct's or enum's rule for the marker asks of its arguments.
    Declared(ItemId),
}

fn always_if(holds: bool) -> Condition
    ensures { (items : _) → KnowsCondition items result }
{
    if holds {
        Condition::Always
    } else {
        Condition::Never
    }
}

/// The bounds that have to hold for a rule to apply.
#[derive(Clone, Copy)]
enum Needs<'a> {
    Contents(ItemId),
    Itself(ItemId),
    /// The index of an argument, and its trait.
    Arguments(&'a [(u32, ItemId)]),
}

/// A rule that applies, and the witnesses so far of the bounds that it needs.
#[derive(Drop)]
pub(crate) struct Requiring<'a> {
    trait_id: ItemId,
    self_ty: Ty,
    at_once: Option<Budget>,
    needs: Needs<'a>,
    witnesses: SmallVec<Ty>,
}

impl Requiring<'_> {
    fn next_bound(&self, inference: &Inference) -> Option<(ItemId, Ty)>
        requires { Has inference.now.table self.now.self_ty }
        ensures has { IfSome result λ it. Has inference.now.table it.1 }
        ensures is_trait {
            (items : _) → NeedsTraits items self.now.needs → IfSome result λ it. IsTrait items it.0
        }
    {
        let (ty, index) = (self.self_ty, self.witnesses.len());
        match self.needs {
            Needs::Contents(needed) if matches!(inference.head(ty), Head::Tuple) => Some((
                needed,
                *inference.children(ty).get(index)?,
            )),
            Needs::Contents(needed) if index == 0 => Some((needed, inference.child(ty, 0))),
            Needs::Itself(needed) if index == 0 => Some((needed, ty)),
            Needs::Contents(_) | Needs::Itself(_) => None,
            Needs::Arguments(conditions) => {
                let &(argument, needed) = conditions.get(index)?;
                Some((needed, inference.child(ty, argument as usize)))
            }
        }
    }

    fn postpone(
        &mut self,
        items: &types::Items,
        inference: &mut Inference,
        needed: ItemId,
        ty: Ty,
        next: &mut Vec<Goal>,
    )
        requires { Has inference.old.table ty }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            (items : _)
            → CanRequire items inference.old.table self.old
            → CanRequire items inference.new.table self.new
        }
    {
        let bound = inference.bound(items, needed, &[ty]);
        let witness = inference.fresh(UnknownKind::Any);
        next.push(Goal::Holds { bound, witness });
        self.witnesses.push(witness);

        // A failed try is rewound and spends no budget, so two at each level would never end.
        if matches!(self.needs, Needs::Arguments(_)) {
            self.at_once = None;
        }
    }
}

impl<'a> Solver<'a> {
    pub(crate) fn find_built_in(
        &self,
        inference: &mut Inference,
        rule: Rule,
        asked: &Asked,
        next: &mut Vec<Goal>,
    ) -> Option<Finding<'a>>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            IfSome result (IsFinding self.now inference.new next.old next.new)
        }
        ensures built { IfSome result IsBuilt }
    {
        let (trait_id, ty) = (asked.trait_id, asked.self_ty);
        let needs = match self.condition(inference, rule, trait_id, ty) {
            Condition::Always => {
                let witness = inference.make(Head::BuiltIn(trait_id), &[], &[ty]);
                return Some(Outcome::Ready(Found::Witness(witness)));
            }
            Condition::Never => return None,
            Condition::Callable => {
                let witness = calls(inference, trait_id, asked.self_ty, asked.whole?)?;
                return Some(Outcome::Ready(Found::Witness(witness)));
            }
            Condition::Contents(needed) => Needs::Contents(needed),
            Condition::Itself(needed) => Needs::Itself(needed),
            Condition::Declared(id) => Needs::Arguments(
                self.items()
                    .known_definition(id)
                    .marker_conditions(trait_id)?,
            ),
        };
        Some(self.require(inference, asked, needs, next))
    }

    fn condition(&self, inference: &Inference, rule: Rule, trait_id: ItemId, ty: Ty) -> Condition
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { KnowsCondition self.now.items.now result }
    {
        let head = inference.head(ty);
        match rule {
            Rule::Copy => self
                .by_head(LangItem::Copy, trait_id, head)
                .unwrap_or(Condition::Never),
            Rule::Drop => self.drops(trait_id, head),
            Rule::Call => Condition::Callable,
            Rule::Future => always_if(matches!(head, Head::AsyncBlock(_))),
            // A box finds `Drop` by its place in the table, which an unlisted supertrait lacks.
            Rule::DynDrop => match (head, self.items().lang(LangItem::Drop)) {
                (Head::Dyn, Some(drop)) => always_if(self.dyn_lists(inference, ty, drop, false)),
                _ => Condition::Never,
            },
            Rule::FnPtr => always_if(matches!(head, Head::Function { .. })),
            Rule::Unconditional => Condition::Always,
            Rule::Spelled | Rule::NotGeneric | Rule::IsEnum => Condition::Never,
            Rule::Send | Rule::Sync | Rule::Unpin => self.is_marked(inference, rule, trait_id, ty),
        }
    }

    fn require(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        needs: Needs<'a>,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        requires needs { NeedsTraits self.now.items.now needs }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
        ensures built { IsBuilt result }
    {
        let mut requiring = Requiring {
            trait_id: asked.trait_id,
            self_ty: asked.self_ty,
            at_once: asked.at_once,
            needs,
            witnesses: SmallVec::new(),
        };
        let advanced = self.keep_requiring(inference, &mut requiring, next);
        if let Outcome::Ready(witness) = advanced {
            return Outcome::Ready(Found::Witness(witness));
        }
        Building::BuiltIn(requiring).into_finding(advanced)
    }

    /// `found` is the witness of `ty: needed`.
    pub(crate) fn require_found(
        &self,
        inference: &mut Inference,
        requiring: &mut Requiring<'a>,
        needed: ItemId,
        ty: Ty,
        found: Option<Ty>,
        next: &mut Vec<Goal>,
    ) -> Advanced
        requires requiring { CanRequire self.now.items.now inference.old.table requiring.old }
        requires needed { IsTrait self.now.items.now needed × Has inference.old.table ty }
        requires found { HasAny inference.old.table found }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            IsAdvanced self.now inference.new next.new (Building.BuiltIn requiring.new) result
        }
    {
        match found {
            Some(witness) => requiring.witnesses.push(witness),
            None => requiring.postpone(self.items(), inference, needed, ty, next),
        }
        self.keep_requiring(inference, requiring, next)
    }

    fn keep_requiring(
        &self,
        inference: &mut Inference,
        requiring: &mut Requiring<'a>,
        next: &mut Vec<Goal>,
    ) -> Advanced
        requires { CanRequire self.now.items.now inference.old.table requiring.old }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            IsAdvanced self.now inference.new next.new (Building.BuiltIn requiring.new) result
        }
    {
        while let Some((needed, ty)) = requiring.next_bound(inference) {
            if let Some(trial) = Trial::begin(requiring.at_once, inference, needed, ty, next) {
                return Outcome::Needs(trial);
            }
            requiring.postpone(self.items(), inference, needed, ty, next);
        }

        let mut parts = SmallVec::from_slice(&[requiring.self_ty]);
        parts.extend_from_slice(requiring.witnesses.as_slice());
        let head = Head::BuiltIn(requiring.trait_id);
        Outcome::Ready(inference.make(head, &[], parts.as_slice()))
    }

    pub(crate) fn may_be_built_in(&self, inference: &Inference, trait_id: ItemId, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        match self.impls().rule(trait_id) {
            None => false,
            Some(Rule::Unconditional) => true,
            Some(Rule::Call) => matches!(
                inference.head(ty),
                Head::Closure(_)
                    | Head::Function {
                        is_unsafe: false,
                        ..
                    }
            ),
            Some(Rule::Future) => matches!(inference.head(ty), Head::AsyncBlock(_)),
            Some(Rule::Send | Rule::Sync | Rule::Unpin)
                if matches!(inference.head(ty), Head::Named(_)) => { true }
            Some(_) => !matches!(
                inference.head(ty),
                Head::Named(_) | Head::Parameter(_) | Head::Part(_)
            ),
        }
    }

    fn is_marked(&self, inference: &Inference, rule: Rule, trait_id: ItemId, ty: Ty) -> Condition
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { KnowsCondition self.now.items.now result }
    {
        let marker = match rule {
            Rule::Send => LangItem::Send,
            Rule::Sync => LangItem::Sync,
            _ => LangItem::Unpin,
        };
        match inference.head(ty) {
            head if rule != Rule::Unpin && self.trusts(trait_id, head) => Condition::Always,
            Head::Named(id) => Condition::Declared(id),
            Head::Dyn => always_if(self.dyn_lists(inference, ty, trait_id, true)),
            head => self
                .by_head(marker, trait_id, head)
                .unwrap_or(Condition::Never),
        }
    }

    fn by_head(&self, lang: LangItem, trait_id: ItemId, head: Head) -> Option<Condition>
        requires { IsTrait self.now.items.now trait_id }
        ensures { IfSome result (KnowsCondition self.now.items.now) }
    {
        match rule_for_head(lang, head)? {
            ByHead::Always => Some(Condition::Always),
            ByHead::Contents => Some(Condition::Contents(trait_id)),
            ByHead::SyncContents => Some(Condition::Contents(
                self.items().known_lang(LangItem::Sync)?,
            )),
        }
    }

    /// A `dyn` only names bounds. That it is `Send` says so of the type that it hides.
    pub(crate) fn dyn_lists(
        &self,
        inference: &Inference,
        object: Ty,
        trait_id: ItemId,
        may_inherit: bool,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table object }
    {
        for &bound in inference.children(object) {
            if let Some(listed) = trait_in(inference.head(bound))
                && (listed == trait_id
                    || may_inherit && has_supertrait(self.items(), listed, trait_id))
            {
                return true;
            }
        }
        false
    }

    /// Any other type drops if it is `Copy`.
    fn drops(&self, drop: ItemId, head: Head) -> Condition
        requires { IsTrait self.now.items.now drop }
        ensures { KnowsCondition self.now.items.now result }
    {
        if let Some(condition) = self.by_head(LangItem::Drop, drop, head) {
            return condition;
        }
        if self.pretense() == Pretense::ImplicitDrops
            && matches!(head, Head::Parameter(_) | Head::Part(_))
        {
            return Condition::Always;
        }
        match self.items().known_lang(LangItem::Copy) {
            Some(copy) => Condition::Itself(copy),
            None => Condition::Never,
        }
    }
}

/// What a rule asks of a type whose head decides it.
#[derive(Clone, Copy)]
pub enum ByHead {
    Always,
    /// That each type in it has the same trait.
    Contents,
    SyncContents,
}

/// Headers use these rules too, since a type has to get one witness everywhere.
#[inline]
pub fn rule_for_head(lang: LangItem, head: Head) -> Option<ByHead> {
    let is_for_threads = matches!(lang, LangItem::Send | LangItem::Sync);
    if lang == LangItem::Unconditional {
        return Some(ByHead::Always);
    } else if lang == LangItem::FnPtr && matches!(head, Head::Function { .. }) {
        return Some(ByHead::Always);
    } else if !is_for_threads
        && !matches!(lang, LangItem::Copy | LangItem::Drop | LangItem::Unpin)
    {
        return None;
    }

    match head {
        Head::Reference(access) => rule_for_reference(lang, access),
        Head::MaybeUninit if lang == LangItem::Drop => Some(ByHead::Always),
        Head::Tuple | Head::Array | Head::MaybeUninit => Some(ByHead::Contents),
        Head::Pointer { .. } if !is_for_threads => Some(ByHead::Always),
        Head::AsyncBlock(_) if lang == LangItem::Drop => Some(ByHead::Always),
        // Elaboration checks a closure's captures, which aren't known yet. An unknown is a number.
        Head::Scalar(_)
        | Head::Never
        | Head::Function { .. }
        | Head::Closure(_)
        | Head::Unknown(_) => Some(ByHead::Always),
        _ => None,
    }
}

fn rule_for_reference(lang: LangItem, access: Access) -> Option<ByHead> {
    match (lang, access) {
        (LangItem::Send | LangItem::Sync, Access::Shared) => Some(ByHead::SyncContents),
        (LangItem::Send | LangItem::Sync, _)
        | (LangItem::Drop, Access::Owning | Access::OwningPinned) => Some(ByHead::Contents),
        (LangItem::Copy, Access::Shared) | (LangItem::Drop | LangItem::Unpin, _) => Some(
            ByHead::Always,
        ),
        _ => None,
    }
}

/// The trait's argument is the tuple of the parameters.
fn calls(inference: &mut Inference, trait_id: ItemId, callee: Ty, bound: Ty) -> Option<Ty>
    requires { HasBoth inference.old.table callee bound }
    ensures keeps { AddsHead inference.old.table inference.new.table (Head.BuiltIn trait_id) }
    ensures has { HasAny inference.new.table result }
{
    let expected = inference.child(bound, 1);
    let signature = signature_of(inference, callee)?;

    let parts = match inference.head(callee) {
        Head::Closure(_) => SmallVec::from_slice(inference.children(signature)),
        _ => inference.pointer_parts(signature),
    };
    let Some(parameters) = parts.as_slice().get(1..) else {
        inference.note_flaw();
        return None;
    };
    let arguments = inference.tuple(parameters);
    if inference.unify(expected, arguments) {
        Some(inference.make(Head::BuiltIn(trait_id), &[], &[callee, arguments]))
    } else {
        None
    }
}
