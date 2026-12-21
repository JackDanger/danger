// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusing to let generic code mix a named impl with another.
//!
//! Code with the bounds `T: Ord + PartialOrd` expects `<` to agree with `cmp`.
//! Safety doesn't rest on that, since the code is proved for any witnesses.
//!
//! The rule is about one item's bounds. The type checker applies it to what a body names, elaboration to
//! each impl that it writes, and the check of a header to each impl that is stored there.

ghost {
  from Rattle.traits.specs.Assumptions use
    AssumeTraits, HasAssumed, HasAssumption, HasMet, MeetTraits
};
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, IsClosed, parameters_at };
ghost { from Rattle.types.specs.Known use AreAll, IsIn, IsTrait };
ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome };

use crate::assumed::{
    Assumed, add_supertraits, arguments_fit, bounds_on, has_supertrait, with_each_start, with_parts,
};
use crate::bounds::{are_equal, trait_in};
use crate::impls::{candidate, implemented};
use crate::matching::Fit;
use crate::named::{name_implements, named_impl_in, trait_of_impl};
use crate::parts::trait_of_part;
use crate::proved::Solver;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Items, LangItem, Parameter, Sort, Table, Ty, UnknownKind};
use walk::{Preorder, Seen};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mixing {
    /// Two of an item's bounds lead to different impls of this trait.
    TwoImpls(ItemId),
    /// A bound of this trait gets its default, which passes over a name that meets another bound.
    Bypassed(ItemId),
    /// This type needs the default impl of this trait.
    DefaultOnly(ItemId, ItemId),
    /// A search from here finds another impl of this trait than the one that an impl chose.
    Replaced(ItemId),
    /// A name meets a bound of this trait, at types for which its operation is built in.
    BuiltIn(ItemId),
}

impl<'a> Solver<'a> {
    /// What is wrong with using an item at these arguments, or an impl in one of them.
    pub fn find_mixing(
        &self,
        inference: &mut Inference,
        id: ItemId,
        arguments: &[Ty],
    ) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires arguments { HasAll inference.old.table arguments.now }
        ensures { Continues self.now inference.old inference.new }
    {
        if !has_named_impl(self.items(), inference, arguments) {
            return None;
        }
        if let Some(mixing) = self.mixing_in_bounds(inference, id, arguments) {
            return Some(mixing);
        }
        self.mixing_within(inference, arguments)
    }

    pub fn mixing_within(&self, inference: &mut Inference, witnesses: &[Ty]) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires witnesses { HasAll inference.old.table witnesses.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let (mut walk, mut seen) = (Preorder::over(witnesses), Seen::new());
        while let Some(witness) = walk.next() {
            if matches!(inference.head(witness), Head::Impl(_))
                && seen.is_new(inference.resolve(witness))
            {
                if let Some(mixing) = self.mixing_in_impl(inference, witness) {
                    return Some(mixing);
                }
                walk.enter(inference.children(witness));
            }
        }
        None
    }

    /// This leaves out the witnesses that this one is built on.
    pub fn mixing_in_impl(&self, inference: &mut Inference, witness: Ty) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures { Continues self.now inference.old inference.new }
    {
        let Head::Impl(id) = inference.head(witness) else {
            return None;
        };
        let arguments = SmallVec::from_slice(inference.children(witness));
        if !has_named_impl(self.items(), inference, arguments.as_slice()) {
            return None;
        }
        self.mixing_in_bounds(inference, id, arguments.as_slice())
    }

    fn mixing_in_bounds(
        &self,
        inference: &mut Inference,
        id: ItemId,
        arguments: &[Ty],
    ) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires arguments { HasAll inference.old.table arguments.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let item = self.items().find_known(id)?;

        // These are in terms of the item's own parameters, so two with one argument stay apart.
        let inside = Solver::new(self.items(), self.impls(), inference, id);
        let routes = with_each_start(self.items(), inference, inside.assumed());
        let mut goals = Vec::new();
        let mut bounds = with_parts(self.items(), inference, routes.as_slice(), &mut goals);
        add_supertraits(self.items(), inference, &mut bounds, &mut goals);
        inside.solve_fully(inference, goals);

        let all = bounds.as_slice();
        let met = self.with_witnesses(inference, all, arguments);
        for &own in met.as_slice() {
            if let Some(mixing) = self.mixing_at(inference, item, all, met.as_slice(), own) {
                return Some(mixing);
            }
        }
        None
    }

    /// Each route once, with its witness at these arguments, since each step of one takes a search.
    fn with_witnesses(
        &self,
        inference: &mut Inference,
        bounds: &[Assumed],
        arguments: &[Ty],
    ) -> SmallVec<(Assumed, Ty)>
        requires ready { IsReady self.now inference.old }
        requires bounds { HasAssumed inference.old.table bounds.now }
        requires are_traits { AssumeTraits self.now.items.now bounds.now }
        requires arguments { HasAll inference.old.table arguments.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasMet inference.new.table result }
        ensures are_traits { MeetTraits self.now.items.now result }
    {
        let mut met = SmallVec::new();
        for &bound in bounds {
            if !is_repeat(inference, met.as_slice(), bound)
                && let Some(witness) = self.follow(inference, bound.witness(), arguments)
            {
                met.push((bound, witness));
            }
        }
        met
    }

    /// A `dyn`, a returned `impl Trait` and a `for` loop search for the witnesses that this one has as parts.
    pub fn replaced_part(&self, inference: &mut Inference, witness: Ty) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures { Continues self.now inference.old inference.new }
    {
        let (head, children) = inference.node(witness);
        let Head::Impl(id) = head else {
            return None;
        };
        let arguments = SmallVec::from_slice(children);
        for index in 0..part_count(self.items(), id)? {
            if let Some(trait_id) = self.trait_if_replaced(
                inference,
                id,
                witness,
                arguments.as_slice(),
                index,
            ) {
                return Some(Mixing::Replaced(trait_id));
            }
        }
        None
    }

    fn trait_if_replaced(
        &self,
        inference: &mut Inference,
        id: ItemId,
        witness: Ty,
        arguments: &[Ty],
        index: u32,
    ) -> Option<ItemId>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        requires arguments { HasAll inference.old.table arguments.now }
        requires count { parameters_at self.now.items.now id ≤ length arguments.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let items = self.items();
        let trait_id = trait_of_part(items, items.find_known(id)?, index)?.id();
        let chosen = self.part(inference, witness, index)?;

        let (item, mut goals) = (items.find_known(id)?, Vec::new());
        let found = self.part_by_header(
            inference, item, witness, arguments, index, false, &mut goals,
        )?;
        if self.solve_fully(inference, goals) && differ_by_name(items, inference, chosen, found) {
            Some(trait_id)
        } else {
            None
        }
    }

    fn mixing_at(
        &self,
        inference: &mut Inference,
        item: &Item,
        bounds: &[Assumed],
        met: &[(Assumed, Ty)],
        first: (Assumed, Ty),
    ) -> Option<Mixing>
        requires ready { IsReady self.now inference.old }
        requires met { HasMet inference.old.table met.now }
        requires first {
            HasAssumption inference.old.table first.0 × Has inference.old.table first.1
        }
        requires is_trait { IsTrait self.now.items.now first.0.trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        let (items, (own, witness)) = (self.items(), first);
        if !chooses_named_impl(items, inference, witness) {
            return rival_default(items, inference, met, own, witness);
        }
        if is_built_in(items, inference, own) {
            return Some(Mixing::BuiltIn(own.trait_id()));
        }
        if let Some(trait_id) = self.name_for_fixed_type(inference, own, witness) {
            return Some(Mixing::Bypassed(trait_id));
        }

        for index in 0..item.table().len() {
            if let Some(mixing) = missing_default(
                items,
                inference,
                item.table(),
                Ty::from_index(index),
                witness,
            ) {
                return Some(mixing);
            }
        }

        for &(other, rival) in met {
            if self.are_at_odds(inference, item, (own, witness), (other, rival)) {
                return Some(Mixing::TwoImpls(own.trait_id()));
            }
            if is_beside(inference, other, own) && self.bypasses(inference, rival, witness) {
                return Some(Mixing::Bypassed(other.trait_id()));
            }
        }

        if has_other_impls(inference, own)
            || (self.may_fit_impl(inference, own.trait_id(), own.bound())
                && self.may_follow_by_blanket(own.trait_id(), bounds))
        {
            return Some(Mixing::Bypassed(own.trait_id()));
        }
        None
    }

    /// Whether code with these bounds may also get the trait from a blanket impl.
    fn may_follow_by_blanket(&self, trait_id: ItemId, bounds: &[Assumed]) -> bool {
        for &id in self.impls().blanket(trait_id) {
            if let Some((blanket, _)) = candidate(self.items(), id, trait_id)
                && self.may_meet_bounds_of(blanket, bounds)
            {
                return true;
            }
        }
        false
    }

    /// It compares only traits.
    fn may_meet_bounds_of(&self, blanket: &Item, bounds: &[Assumed]) -> bool
        requires { IsIn self.now.items.now blanket.now }
    {
        for parameter in blanket.generics().parameters() {
            if let &Parameter::Witness(bound) = parameter
                && let Some(needed) = trait_in(blanket.table().head_at(bound))
                && !self.may_be_derived(needed)
                && !bounds.iter().any(|it| it.trait_id() == needed)
            {
                return false;
            }
        }
        true
    }

    /// Whether a parameter may have this trait through another.
    fn may_be_derived(&self, trait_id: ItemId) -> bool {
        self.impls().has_blanket(self.items(), trait_id)
            || self.impls().fallback(trait_id).is_some()
            || self.items().lang(LangItem::Drop) == Some(trait_id)
    }

    /// Code whose bound fixes an associated type searches for that type's impls. This gives a trait for
    /// which the witness has a name instead.
    fn name_for_fixed_type(
        &self,
        inference: &mut Inference,
        own: Assumed,
        witness: Ty,
    ) -> Option<ItemId>
        requires ready { IsReady self.now inference.old }
        requires own { HasAssumption inference.old.table own }
        requires is_trait { IsTrait self.now.items.now own.trait_id }
        requires has { Has inference.old.table witness }
        ensures { Continues self.now inference.old inference.new }
    {
        let bounds = bounds_on_fixed_types(self.items(), inference, own);
        for &bound in bounds.as_slice() {
            if let Some(part) = self.part(inference, witness, bound.0)
                && chooses_named_impl(self.items(), inference, part)
            {
                return Some(bound.1);
            }
        }
        None
    }

    /// Each is one of the item's bounds, with its witness. Even two different bounds have to agree if
    /// one is a set's order, and the other is that of a key to look up in it.
    fn are_at_odds(
        &self,
        inference: &mut Inference,
        item: &Item,
        first: (Assumed, Ty),
        second: (Assumed, Ty),
    ) -> bool
        requires ready { IsReady self.now inference.old }
        requires first {
            HasAssumption inference.old.table first.0 × Has inference.old.table first.1
        }
        requires second {
            HasAssumption inference.old.table second.0 × Has inference.old.table second.1
        }
        ensures { Continues self.now inference.old inference.new }
    {
        let ((own, witness), (other, rival)) = (first, second);
        if other.trait_id() != own.trait_id() {
            return false;
        }
        if is_same_bound(inference, own, other.bound()) {
            return differ_by_name(self.items(), inference, witness, rival);
        }

        if is_held_by_type(inference, item, own.witness())
            && !is_held_by_type(inference, item, other.witness())
            && let Some(element) = self.part(inference, witness, 0)
            && let Some(key) = self.part(inference, rival, 0)
        {
            return has_subterm(inference, key, element) && !has_subterm(inference, rival, witness);
        }
        false
    }

    /// Whether `rival` is a default that `witness` replaces for its type, or is built on one.
    fn bypasses(&self, inference: &mut Inference, rival: Ty, witness: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table rival witness }
        ensures { Continues self.now inference.old inference.new }
    {
        let items = self.items();
        let defaults = chosen_impls(items, inference, rival);
        for &default in defaults.as_slice() {
            if replaces_trait_of(items, inference, witness, default)
                && let Some(ty) = self.part(inference, default, 0)
                && let Some(subject) = self.part(inference, witness, 0)
                && are_equal(inference, ty, subject)
                && !chooses_named_impl(items, inference, default)
            {
                return true;
            }
        }
        false
    }

    /// The witness that a parameter, or a part of one, stands for at these arguments.
    fn follow(&self, inference: &mut Inference, route: Ty, arguments: &[Ty]) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires arguments { HasAll inference.old.table arguments.now }
        requires has { Has inference.old.table route }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let (mut start, mut parts) = (route, SmallVec::new());
        while let Head::Part(index) = inference.head(start) {
            parts.push(index);
            start = *inference.children(start).first()?;
        }

        let Head::Parameter(parameter) = inference.head(start) else {
            return None;
        };
        let mut witness = *arguments.get(parameter as usize)?;
        while let Some(part) = parts.pop() {
            witness = self.part(inference, witness, part)?;
        }
        Some(witness)
    }

    fn part(&self, inference: &mut Inference, witness: Ty, index: u32) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let (ty, mut goals) = (inference.fresh(UnknownKind::Any), inference.take_goals());
        goals.push(Goal::Part { witness, index, ty });
        if self.solve_fully(inference, goals) {
            Some(ty)
        } else {
            None
        }
    }
}

fn is_repeat(inference: &Inference, met: &[(Assumed, Ty)], own: Assumed) -> bool
    requires met { HasMet inference.now.table met.now }
    requires own { HasAssumption inference.now.table own }
{
    for &(other, _) in met {
        if other.trait_id() == own.trait_id()
            && are_equal(inference, other.witness(), own.witness())
            && are_equal(inference, other.bound(), own.bound())
        {
            return true;
        }
    }
    false
}

/// A name that a type holds may give it two default impls.
fn rival_default(
    items: &Items,
    inference: &Inference,
    met: &[(Assumed, Ty)],
    own: Assumed,
    witness: Ty,
) -> Option<Mixing>
    requires met { HasMet inference.now.table met.now }
    requires own { HasAssumption inference.now.table own × Has inference.now.table witness }
    requires closed { IsClosed items.now }
{
    for &(other, rival) in met {
        if other.trait_id() == own.trait_id()
            && is_same_bound(inference, own, other.bound())
            && are_rivals(items, inference, witness, rival)
        {
            return Some(Mixing::TwoImpls(own.trait_id()));
        }
    }
    None
}

/// Whether code with this bound knows its subject's type, and so can use impls that rest on the default.
fn has_other_impls(inference: &Inference, assumed: Assumed) -> bool
    requires { HasAssumption inference.now.table assumed }
{
    match inference.children(assumed.bound()).first() {
        Some(&subject) => !matches!(
            inference.head(subject),
            Head::Parameter(_) | Head::Part(_) | Head::Unknown(_)
        ),
        None => false,
    }
}

/// Whether `other` asks something else of the subject of `own`, or asks anything of a type that contains it.
fn is_beside(inference: &Inference, other: Assumed, own: Assumed) -> bool
    requires { HasAssumption inference.now.table other × HasAssumption inference.now.table own }
{
    if are_equal(inference, other.subject(), own.subject()) {
        other.trait_id() != own.trait_id()
    } else {
        has_subterm(inference, other.subject(), own.subject())
    }
}

fn is_same_bound(inference: &Inference, assumed: Assumed, bound: Ty) -> bool
    requires assumed { HasAssumption inference.now.table assumed }
    requires has { Has inference.now.table bound }
{
    trait_in(inference.head(bound)) == Some(assumed.trait_id())
        && arguments_fit(inference, assumed.bound(), bound) == Fit::Yes
}

/// Of an impl's trait.
fn part_count(items: &Items, impl_id: ItemId) -> Option<u32>
    requires { IsClosed items.now }
{
    match items.find_known(trait_of_impl(items, impl_id)?)?.kind() {
        ItemKind::Trait(it) => u32::try_from(it.parts().len()).ok(),
        _ => None,
    }
}

fn bounds_on_fixed_types(
    items: &Items,
    inference: &Inference,
    assumed: Assumed,
) -> SmallVec<(u32, ItemId)>
    requires has { HasAssumption inference.now.table assumed }
    requires is_trait { IsTrait items.now assumed.trait_id }
{
    let mut bounds = SmallVec::new();
    for &fixed in inference.children(assumed.bound()) {
        if let Head::Binding(subject) = inference.head(fixed) {
            bounds.extend_from_slice(bounds_on(items, assumed.trait_id(), subject).as_slice());
        }
    }
    bounds
}

/// Whether an operator, a pattern or `?` has a fixed meaning at this bound's types.
fn is_built_in(items: &Items, inference: &Inference, assumed: Assumed) -> bool
    requires { HasAssumption inference.now.table assumed }
{
    let arguments = inference.children(assumed.bound());
    let (Some(item), Some(&left)) = (items.find_known(assumed.trait_id()), arguments.first()) else {
        return false;
    };
    if matches!(
        item.lang(),
        Some(
            LangItem::PartialEq
                | LangItem::PartialOrd
                | LangItem::LoosePartialEq
                | LangItem::LoosePartialOrd
        )
    ) {
        return is_primitive(items, inference.head(left));
    }
    let Some(&right) = arguments.get(1) else {
        return false;
    };

    let (subject, other) = (inference.head(left), inference.head(right));
    match item.lang() {
        None | Some(LangItem::Into) => false,
        Some(LangItem::From) => are_equal(inference, left, right),
        Some(_) => matches!(subject, Head::Scalar(_)) && is_primitive(items, other),
    }
}

fn is_primitive(items: &Items, head: Head) -> bool {
    match head {
        Head::Named(id) => items.lang(LangItem::RefStr) == Some(id),
        _ => matches!(head, Head::Scalar(_) | Head::Reference(_)),
    }
}

fn has_named_impl(items: &Items, inference: &Inference, types: &[Ty]) -> bool
    requires { HasAll inference.now.table types.now }
{
    for &ty in types {
        if named_impl_in(items, inference, ty).is_some() {
            return true;
        }
    }
    false
}

/// Unlike [`has_named_impl`], this doesn't count those that the witness's types hold.
pub(crate) fn chooses_named_impl(items: &Items, inference: &Inference, witness: Ty) -> bool
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
{
    for &part in chosen_impls(items, inference, witness).as_slice() {
        if matches!(impl_of(items, inference, part), Some(item) if item.is_named_impl()) {
            return true;
        }
    }
    false
}

/// This witness's impl and those that it is built on, down to each name. Those that types hold are left out.
fn chosen_impls(items: &Items, inference: &Inference, witness: Ty) -> SmallVec<Ty>
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
    ensures { HasAll inference.now.table result }
{
    let (mut walk, mut seen, mut chosen) = (Preorder::new(witness), Seen::new(), SmallVec::new());
    while let Some(part) = walk.next() {
        let Some(item) = impl_of(items, inference, part) else {
            continue;
        };
        if !seen.is_new(inference.resolve(part)) {
            continue;
        }
        chosen.push(part);
        if item.is_named_impl() {
            continue;
        }

        let mut index = 0u32;
        for &argument in inference.children(part) {
            if !is_held(item, index) {
                walk.push(argument);
            }
            index = index.saturating_add(1);
        }
    }
    chosen
}

/// Whether an impl's type has this parameter in it.
fn is_held(item: &Item, parameter: u32) -> bool
    requires { HasItsTypes item.now }
{
    matches!(item.kind(), ItemKind::Impl(it) if item.table().contains_at(it.self_ty(), Head::Parameter(parameter)))
}

fn impl_of<'a>(items: &'a Items, inference: &Inference, witness: Ty) -> Option<&'a Item>
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
    ensures { IfSome result (λ item. IsIn items.now item.now) }
{
    match inference.head(witness) {
        Head::Impl(id) => items.find_known(id),
        _ => None,
    }
}

/// Whether `witness` is of the default's trait or a supertrait, or has a name that implements that trait.
/// It compares only traits.
fn replaces_trait_of(items: &Items, inference: &Inference, witness: Ty, default: Ty) -> bool
    requires has { HasBoth inference.now.table witness default }
    requires closed { IsClosed items.now }
{
    let Some(own) = trait_of_witness(items, inference, witness) else {
        return false;
    };
    let Some(other) = trait_of_witness(items, inference, default) else {
        return false;
    };
    own == other
        || has_supertrait(items, other, own)
        || any_name_implements(items, inference, witness, other)
}

fn trait_of_witness(items: &Items, inference: &Inference, witness: Ty) -> Option<ItemId>
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
    ensures { IfSome result (IsTrait items.now) }
{
    Some(implemented(impl_of(items, inference, witness)?)?.0)
}

/// Whether these are two impls, each for a struct or an enum.
fn are_rivals(items: &Items, inference: &Inference, a: Ty, b: Ty) -> bool
    requires has { HasBoth inference.now.table a b }
    requires closed { IsClosed items.now }
{
    let (Some(first), Some(second)) = (impl_of(items, inference, a), impl_of(items, inference, b))
    else {
        return false;
    };
    first.id() != second.id()
        && matches!(first.self_head(), Some(Head::Named(_)))
        && matches!(second.self_head(), Some(Head::Named(_)))
}

/// Two assumptions never do, since this check passed wherever their witnesses were chosen.
fn differ_by_name(items: &Items, inference: &Inference, a: Ty, b: Ty) -> bool
    requires has { HasBoth inference.now.table a b }
    requires closed { IsClosed items.now }
{
    let mut pairs = Preorder::new((a, b));
    while let Some((left, right)) = pairs.next() {
        if inference.head(left) == inference.head(right) {
            pairs.enter_pairs(inference.children(left), inference.children(right));
        } else if chooses_named_impl(items, inference, left)
            || chooses_named_impl(items, inference, right)
        {
            return true;
        }
    }
    false
}

/// It looks through a name for a bare parameter, as in `Reversed<ByX>`.
fn any_name_implements(items: &Items, inference: &Inference, witness: Ty, trait_id: ItemId) -> bool
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
{
    let mut walk = Preorder::new(witness);
    while let Some(part) = walk.next() {
        let Some(item) = impl_of(items, inference, part) else {
            continue;
        };
        if name_implements(items, item, trait_id) {
            return true;
        }
        if matches!(item.self_head(), Some(Head::Parameter(_))) {
            walk.enter(inference.children(part));
        }
    }
    false
}

fn has_subterm(inference: &Inference, whole: Ty, part: Ty) -> bool
    requires { HasBoth inference.now.table whole part }
{
    inference.any_part(whole, |inside| are_equal(inference, inside, part))
}

/// Whether one of the item's types holds the parameter that this route starts from.
fn is_held_by_type(inference: &Inference, item: &Item, route: Ty) -> bool
    requires { Has inference.now.table route }
{
    let mut start = route;
    while let Some(&whole) = inference.children(start).first() {
        start = whole;
    }
    for index in 0..item.table().len() {
        let ty = Ty::from_index(index);
        if matches!(item.table().head_at(ty), Head::Named(_))
            && item.table().contains_at(ty, inference.head(start))
        {
            return true;
        }
    }
    false
}

/// The traits that a type in an item needs the defaults of. One that isn't generic gets no impl from
/// the item's users, so it has none.
pub fn default_only<'a>(items: &'a Items, table: &Table, ty: Ty) -> &'a [ItemId]
    requires { Has table.now ty }
    ensures { IsClosed items.now → AreAll items.now Sort.Trait result.now }
{
    if let Head::Named(id) = table.head_at(ty)
        && let Some(item) = items.find_known(id)
        && let ItemKind::Type(definition) = item.kind()
        && !definition.default_only().is_empty()
        && is_generic(table, ty)
    {
        return definition.default_only();
    }
    &[]
}

fn is_generic(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| matches!(table.head_at(part), Head::Parameter(_)))
}

/// If the type needs the default of a trait for which the witness has a name.
fn missing_default(
    items: &Items,
    inference: &Inference,
    table: &Table,
    ty: Ty,
    witness: Ty,
) -> Option<Mixing>
    requires ty { Has table.now ty }
    requires has { Has inference.now.table witness }
    requires closed { IsClosed items.now }
{
    let Head::Named(id) = table.head_at(ty) else {
        return None;
    };
    for &needed in default_only(items, table, ty) {
        if replaces_default(items, inference, witness, needed) {
            return Some(Mixing::DefaultOnly(id, needed));
        }
    }
    None
}

/// Whether a witness, or one that it is built on, has a name for this trait or for a supertrait.
fn replaces_default(items: &Items, inference: &Inference, witness: Ty, needed: ItemId) -> bool
    requires has { Has inference.now.table witness }
    requires needed { IsTrait items.now needed }
{
    let mut walk = Preorder::new(witness);
    while let Some(part) = walk.next() {
        if let Head::Impl(id) = inference.head(part)
            && chooses_named_impl(items, inference, part)
        {
            if let Some(own) = trait_of_impl(items, id)
                && (own == needed || has_supertrait(items, needed, own))
            {
                return true;
            }
            walk.enter(inference.children(part));
        }
    }
    false
}
