// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which goals are contested, since a guess might decide them.

ghost { from Rattle.traits.specs.Assumptions use AssumeTraits, HasAssumption };
ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed };
ghost { from Rattle.types.specs.Known use AreAll, IsItem, IsTrait };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use closed-Sort as Sort };

use crate::Impls;
use crate::assumed::{Assumed, arguments_fit};
use crate::bounds::{are_alike, argument_count, trait_in};
use crate::built_in::Rule;
use crate::impls::{ANY, implemented};
use crate::matching::Fit;
use crate::probing::has_parameter;
use crate::proved::Solver;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{FloatTy, Head, IntTy, Items, Parameter, Part, Scalar, Sort, Ty};
use walk::Members;

impl<'a> Solver<'a> {
    pub(super) fn is_contested_lookup(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        self_ty: Ty,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
    {
        // A parameter's methods come straight from its bounds, so there is nothing to guess.
        let is_parameter = matches!(inference.head(self_ty), Head::Parameter(_));
        self.leads_to_contest(inference, trait_id, false)
            && !(is_parameter && self.may_assume(inference, trait_id, self_ty))
    }

    /// Whether a witness is undecided, or has an impl where a guess might have taken an assumption.
    /// If not, any such guess was right.
    pub fn may_contradict_guess(&self, inference: &Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
    {
        inference.any_part(witness, |part| {
            self.head_may_contradict_guess(inference, part)
        })
    }

    fn head_may_contradict_guess(&self, inference: &Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
    {
        match inference.head(witness) {
            Head::Unknown(_) => true,
            Head::BuiltIn(trait_id) => self.is_rival(inference, trait_id, false, ANY),
            Head::Impl(id) => {
                if let Some((trait_id, _)) = implemented(self.items().known(id)) {
                    return self.is_rival(
                        inference,
                        trait_id,
                        self.impls().blanket(trait_id).contains(&id),
                        self.items().known(id).self_head().unwrap_or(ANY),
                    );
                }
                false
            }
            _ => false,
        }
    }

    /// Only a blanket impl can rival an assumption about a parameter or an associated type.
    /// `head` is that of the impl's `Self`.
    fn is_rival(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        is_blanket: bool,
        head: Head,
    ) -> bool
        requires { IsReady self.now inference.now }
    {
        for it in self.assumed() {
            let subject = inference.head(it.subject());
            let is_opaque = matches!(subject, Head::Parameter(_) | Head::Part(_));
            let is_for_other_type = matches!(head, Head::Named(_) | Head::Reference(_))
                && head != subject;
            if it.trait_id() == trait_id
                && !is_for_other_type
                && (is_blanket || !is_opaque)
                && self.is_contestable(inference, trait_id, it)
            {
                return true;
            }
        }
        is_blanket && self.declared_contests().contains(&trait_id)
    }

    /// Whether a guess might give a number its type. That includes goals that the solver never
    /// raises, as for a projection in a callee's header.
    pub fn may_guess_number(&self, inference: &Inference) -> bool
        requires { IsReady self.now inference.now }
    {
        for it in self.assumed() {
            if self.is_contestable(inference, it.trait_id(), it)
                && names_number(inference, it.bound())
            {
                return true;
            }
        }
        !self.declared_contests().is_empty()
    }

    /// Whether an assumption of this trait invites a guess at an argument that isn't its `Self`.
    pub fn assumes_two_types(&self, inference: &Inference, trait_id: ItemId) -> bool
        requires { IsReady self.now inference.now }
    {
        for it in self.assumed() {
            if it.trait_id() == trait_id
                && self.is_contestable(inference, it.trait_id(), it)
                && let Some(&other) = inference.children(it.bound()).last()
                && !inference.may_unify(it.subject(), other)
            {
                return true;
            }
        }
        false
    }

    /// Whether an assumption of this trait is about `left` and another type, even if no impl contests it.
    pub fn assumes_two_types_of(&self, inference: &Inference, trait_id: ItemId, left: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires left { Has inference.now.table left }
    {
        for it in self.assumed() {
            if it.trait_id() == trait_id
                && let Some(&other) = inference.children(it.bound()).last()
                && !inference.may_unify(it.subject(), other)
                && inference.may_unify(it.subject(), left)
            {
                return true;
            }
        }
        false
    }

    /// Whether an assumption of this trait is about `left` or a type around it, but isn't `left: Trait<right>`.
    pub fn assumes_other_pair(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        left: Ty,
        right: Ty,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires left { Has inference.now.table left }
        requires right { Has inference.now.table right }
    {
        for it in self.assumed() {
            if it.trait_id() == trait_id
                && let Some(&other) = inference.children(it.bound()).last()
                && may_hold_type(inference, it.subject(), left)
                && !(inference.may_unify(it.subject(), left) && inference.may_unify(other, right))
            {
                return true;
            }
        }
        false
    }

    /// Whether an assumption is about a type with a number inside. Any use of such a type may then
    /// invite a guess, even one that is built in here.
    pub fn assumes_around_number(&self, inference: &Inference) -> bool
        requires { IsReady self.now inference.now }
    {
        for it in self.assumed() {
            let subject = it.subject();
            if self.impls().rule(it.trait_id()) != Some(Rule::Unconditional)
                && !inference.children(subject).is_empty()
                && names_number(inference, subject)
            {
                return true;
            }
        }
        false
    }

    /// `Send`, `Sync` and `Unpin` depend on a type's fields, so a guess for any such goal may use
    /// any such assumption.
    pub(crate) fn is_contested_marker(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        bound: Ty,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
    {
        for it in self.assumed() {
            if self.is_contestable(inference, it.trait_id(), it)
                && self.goes_by_fields(it.trait_id())
            {
                return self.goes_by_fields(trait_id) && inference.has_unknown(bound);
            }
        }
        false
    }

    /// Whether solving this trait could reach an assumption that invites a guess. It goes by traits
    /// alone, so that it also covers the impls that the solver passes over.
    pub fn leads_to_contest(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        counts_itself: bool,
    ) -> bool
        requires { IsReady self.now inference.now }
    {
        for it in self.assumed() {
            if self.is_contestable(inference, it.trait_id(), it)
                && self.reaches(trait_id, it.trait_id(), counts_itself)
            {
                return true;
            }
        }
        for &declared in self.declared_contests() {
            if self.reaches(trait_id, declared, counts_itself) {
                return true;
            }
        }
        false
    }

    fn reaches(&self, from: ItemId, to: ItemId, counts_itself: bool) -> bool {
        (counts_itself && from == to) || self.impls().leads_to(from, to)
    }

    /// Whether a guess at an inherent impl's bounds might make lookup pass over its methods.
    pub fn is_contested_impl(&self, inference: &Inference, id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
        requires is_item { IsItem self.now.items.now id }
    {
        if self.assumed().is_empty() {
            return false;
        }

        let item = self.items().known(id);
        for parameter in item.generics().parameters() {
            if let Parameter::Witness(bound) = parameter
                && let Some(trait_id) = trait_in(item.table().head_at(*bound))
                && self.leads_to_contest(inference, trait_id, inference.has_unknown(self_ty))
            {
                return true;
            }
        }
        false
    }

    /// Of the assumptions that could fit a bound, the witness of the only one that gives an
    /// associated type. A guess would take it before the others.
    pub fn preferred_assumption(&self, inference: &Inference, bound: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
        ensures { HasAny inference.now.table result }
    {
        let mut found = SmallVec::new();
        for it in self.assumed() {
            if are_alike(inference.head(it.bound()), inference.head(bound))
                && argument_count(inference, it.bound()) < inference.children(it.bound()).len()
                && arguments_fit(inference, it.bound(), bound) != Fit::No
            {
                found.push(it.witness());
            }
        }
        match found.as_slice() {
            &[only] => Some(only),
            _ => None,
        }
    }

    /// Whether a goal with an unknown could fit both this assumption and an impl or a rule.
    fn is_contestable(&self, inference: &Inference, trait_id: ItemId, it: &Assumed) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { HasAssumption inference.now.table it.now }
        requires is_trait { IsTrait self.now.items.now trait_id }
    {
        match inference.head(it.subject()) {
            Head::Parameter(_) | Head::Part(_) => {
                argument_count(inference, it.bound()) > 1
                    && self.impls().has_blanket(self.items(), trait_id)
            }
            _ => !self.suggests_nothing(trait_id),
        }
    }

    /// These bounds may be left unwritten, so no reader takes a type from one.
    pub(crate) fn suggests_nothing(&self, trait_id: ItemId) -> bool {
        matches!(
            self.impls().rule(trait_id),
            Some(Rule::Drop | Rule::Unconditional)
        )
    }

    /// Whether a goal about this type could lead to one that an assumption fits. That takes a
    /// parameter, if each assumption has one.
    pub fn may_reach_assumption(&self, inference: &Inference, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        for it in self.assumed() {
            if self.is_contestable(inference, it.trait_id(), it)
                && !has_parameter(inference, it.bound())
            {
                return true;
            }
        }
        has_parameter(inference, ty)
    }
}

/// The traits with arguments and a blanket impl that the assumed traits declare of their associated types.
pub(crate) fn declared_contests(
    items: &Items,
    impls: &Impls,
    assumed: &[Assumed],
) -> SmallVec<ItemId>
    requires closed { IsClosed items.now }
    requires traits { AssumeTraits items.now assumed.now }
{
    if assumed.is_empty() {
        return SmallVec::new();
    }

    let mut seen = SmallVec::new();
    for it in assumed {
        seen.push(it.trait_id());
    }

    let mut found = SmallVec::new();
    let (mut position, mut members) = (0, Members::new());
    while let Some(&current) = seen.as_slice().get(position) {
        for &declared in traits_in_parts(items, current).as_slice() {
            if !members.contains(seen.as_slice(), declared) {
                seen.push(declared);
            }
            // A trait's parameters include `Self` and its witness.
            if items.known(declared).generics().parameters().len() > 2
                && impls.has_blanket(items, declared)
            {
                found.push(declared);
            }
        }
        position += 1;
    }
    found
}

/// The types that numbers default to don't count.
fn names_number(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    inference.any_part(ty, |part| match inference.head(part) {
        Head::Scalar(Scalar::Int(int)) => int != IntTy::I32,
        Head::Scalar(Scalar::Float(float)) => float != FloatTy::Binary64,
        _ => false,
    })
}

fn traits_in_parts(items: &Items, trait_id: ItemId) -> SmallVec<ItemId>
    requires { IsTrait items.now trait_id }
    ensures { AreAll items.now Sort.Trait result }
{
    let (mut found, table) = (SmallVec::new(), items.known(trait_id).table());
    for part in items.known_trait(trait_id).parts() {
        if let Part::Witness(bound) = part
            && let Some(other) = trait_in(table.head_at(*bound))
        {
            found.push(other);
        } else if let Part::Family(id) = part {
            found.push(*id);
        }
    }
    found
}

fn may_hold_type(inference: &Inference, whole: Ty, ty: Ty) -> bool
    requires { Has inference.now.table whole × Has inference.now.table ty }
{
    inference.any_part(
        whole,
        |part: Ty|
            requires { Has inference.now.table part × Has inference.now.table ty.now }
        { inference.may_unify(part, ty) },
    )
}
