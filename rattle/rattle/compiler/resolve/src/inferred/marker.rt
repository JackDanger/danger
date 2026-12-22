// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.resolve.specs.Arities use
    AreOnParameters, IsChecked, IsFlawless, IsWhole, TakesParameters
};
ghost { from Rattle.resolve.specs.Rounds use HasRules, IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData, HasFirsts, HasTrait };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits, Knows };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from Rattle.types.specs.Closure.Mentions use sort_of };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome };

mod projected;
mod unpin;

use super::arity::{data_item, definition_in, open, parameters_of};
use super::{Condition, Need, Rule, fields_of};
use crate::Definitions;
use crate::inferred::Known;
use crate::terms::trait_of;
use base::{ItemId, SmallVec, checked};
use projected::{Projected, is_for_all, on_own_witness, push_projected};
use std::collections::HashSet;
use types::{
    Access, Head, Item, ItemKind, Items, LangItem, Lifetime, Origin, Parameter, Table, Ty,
};
use walk::Preorder;

/// The type and the trait of each `impl !Trait`.
pub(crate) type Withheld = HashSet<(ItemId, ItemId)>;

/// One with no conditions for each marker trait that the type has no written impl of.
pub(crate) fn best_rules(definitions: &Definitions, withheld: &Withheld, item: &Item) -> Vec<Rule>
    ensures { HasRules item.now.table result }
{
    let mut rules = Vec::with_capacity(3);
    for lang in [LangItem::Sync, LangItem::Send, LangItem::Unpin] {
        if let Some(marker) = inferred_marker(definitions, withheld, item.id(), lang) {
            rules.push(Rule {
                marker,
                holds: true,
                conditions: Vec::new(),
            });
        }
    }
    rules
}

fn inferred_marker(
    definitions: &Definitions,
    withheld: &Withheld,
    id: ItemId,
    lang: LangItem,
) -> Option<ItemId> {
    let marker = definitions.items().lang(lang)?;
    if withheld.contains(&(id, marker)) || definitions.has_stated_impl(marker, id) {
        return None;
    }
    Some(marker)
}

pub(super) fn rules_of(
    definitions: &Definitions,
    known: &Known<'_>,
    item: &Item,
    before: &[Rule],
) -> Vec<Rule>
    requires known { IsOf definitions.now.items known.now }
    requires item { IsFlawless definitions.now.items item.now }
    requires before { HasRules item.now.table before.now }
    requires traits { HasTraits definitions.now.items }
    ensures { HasRules item.now.table result }
{
    let mut rules = Vec::with_capacity(before.len());
    for rule in before {
        rules.push(with_fields(definitions, known, item, rule));
    }
    rules
}

fn with_fields(definitions: &Definitions, known: &Known<'_>, item: &Item, before: &Rule) -> Rule
    requires known { IsOf definitions.now.items known.now }
    requires item { IsFlawless definitions.now.items item.now }
    requires before { HasFirsts item.now.table before.now.conditions }
    requires traits { HasTraits definitions.now.items }
    ensures { HasFirsts item.now.table result.conditions }
{
    let walk = Walk {
        definitions,
        known,
        item,
    };
    let (marker, mut conditions) = (before.marker, before.conditions.to_vec());
    if !before.holds || !walk.require_fields(marker, &mut conditions) {
        return Rule {
            marker,
            holds: false,
            conditions: Vec::new(),
        };
    }
    Rule {
        marker,
        holds: true,
        conditions: sorted(conditions),
    }
}

/// The order of the fields is private.
fn sorted(mut conditions: Vec<Condition>) -> Vec<Condition>
    ensures { (table : _) → HasFirsts table conditions → HasFirsts table result }
{
    conditions.sort_by_key(|(ty, need)| (
        ty.index(),
        need.part.unwrap_or(0),
        need.trait_id.to_bits(),
    ));
    conditions
}

/// Gives `None` if a condition is on any other type, which only an impl can state.
pub(crate) fn on_parameters(item: &Item, conditions: &[Condition]) -> Option<Vec<(u32, ItemId)>> {
    let mut rule = Vec::with_capacity(conditions.len());
    for &(ty, need) in conditions {
        // A table starts with its parameters.
        if ty.index() as usize >= item.generics().parameters().len() || need.part.is_some() {
            return None;
        }
        rule.push((ty.index(), need.trait_id));
    }
    Some(rule)
}

#[derive(Clone, Copy)]
struct Walk<'a> {
    definitions: &'a Definitions,
    known: &'a Known<'a>,
    item: &'a Item,
}

impl<'a> Walk<'a> {
    /// Adds to `conditions`. It is false if no conditions would be enough.
    fn require_fields(&self, marker: ItemId, conditions: &mut Vec<Condition>) -> bool
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires conditions { HasFirsts self.now.item.now.table conditions.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table conditions.new }
    {
        if self.item.lang() == Some(LangItem::PhantomData) {
            return self.require_all(&parameters_of(self.item), marker, conditions);
        }

        let items = self.definitions.items();
        let is_unshared = self.item.lang() == Some(LangItem::UnsafeCell) || self.item.is_linked();
        if is_unshared && items.lang(LangItem::Sync) == Some(marker) {
            return false;
        }
        self.require_all(&fields_of(self.item), marker, conditions)
    }

    fn require_all(&self, types: &[Ty], trait_id: ItemId, conditions: &mut Vec<Condition>) -> bool
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { HasAll self.now.item.now.table types.now }
        requires conditions { HasFirsts self.now.item.now.table conditions.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table conditions.new }
    {
        for &field in types {
            if !self.require_field(field, trait_id, conditions) {
                return false;
            }
        }
        true
    }

    /// This walk can't follow all that an impl may ask, such as `T: 'static`, or every witness, such as a
    /// supertrait's. Then the whole field is a condition too, which the solver and the borrow checker test
    /// at each use.
    fn require_field(&self, field: Ty, trait_id: ItemId, conditions: &mut Vec<Condition>) -> bool
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table field }
        requires conditions { HasFirsts self.now.item.now.table conditions.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table conditions.new }
    {
        let whole = (field, Need::to_implement(trait_id));
        let (mut required, mut followed) = (Preorder::new(whole), Vec::new());
        while let Some((ty, need)) = required.next() {
            let is_replaced = self.follow(ty, need, &mut followed, &mut required);
            if !is_replaced && !self.require(ty, need, &mut required, conditions) {
                let is_pinned = unpin::is_pin_field(self.item, field);
                if !self.may_meet(ty, need, is_pinned) || self.has_marker_witness(field) {
                    return false;
                }
                if !conditions.contains(&whole) {
                    conditions.push(whole);
                }
            }
        }
        true
    }

    fn may_meet(&self, ty: Ty, need: Need, is_pinned: bool) -> bool
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table ty }
        requires traits { HasTraits self.now.definitions.now.items }
    {
        let (head, trait_id) = (self.item.own_table().head_at(ty), need.trait_id);
        match head {
            // An impl's value may have been followed in an earlier round. Keeping the conditions
            // from that would make the rule depend on the order of the rounds.
            _ if need.part.is_some() => !matches!(head, Head::Impl(_)),
            Head::Named(id) if let Some(rule) = rule_so_far(self.known, id, trait_id) => rule.holds,
            _ if automatic_trait(self.definitions.items(), trait_id).is_none() => true,
            _ => unpin::has_usable_impl(self.definitions, trait_id, head, is_pinned),
        }
    }

    /// Such a witness changes if the fields resolve again, so no derived impl may name it.
    fn has_marker_witness(&self, ty: Ty) -> bool
        requires { Has self.now.item.now.table ty }
    {
        let (items, table) = (self.definitions.items(), self.item.own_table());
        table.any_part(ty, |part| {
            matches!(table.head_at(part), Head::BuiltIn(id) if automatic_trait(items, id).is_some())
        })
    }

    /// Adds either a condition, or what is required in its place. Says whether that is enough.
    fn require(
        &self,
        ty: Ty,
        need: Need,
        required: &mut Preorder<Condition>,
        conditions: &mut Vec<Condition>,
    ) -> bool
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table ty }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires conditions { HasFirsts self.now.item.now.table conditions.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures required { HasFirsts self.now.item.now.table required.new }
        ensures conditions { HasFirsts self.now.item.now.table conditions.new }
    {
        match (self.item.own_table().head_at(ty), need.part) {
            (Head::Parameter(_), Some(_)) if is_for_all(self.item, ty) => false,
            (Head::Parameter(_), _) | (Head::Part(_), None) => {
                if !conditions.contains(&(ty, need)) {
                    conditions.push((ty, need));
                }
                true
            }
            (_, None) => self.require_parts(ty, need.trait_id, required),
            (_, Some(_)) => false,
        }
    }

    /// Adds what the type's parts have to implement. Says whether that is enough.
    fn require_parts(&self, ty: Ty, trait_id: ItemId, required: &mut Preorder<Condition>) -> bool
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table ty }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let items = self.definitions.items();
        let (lang, same) = (
            automatic_trait(items, trait_id),
            Need::to_implement(trait_id),
        );
        let (head, _lifetimes, parts) = open(self.item, ty);
        match head {
            Head::Named(id) => return self.require_named(id, parts, trait_id, required),
            _
                if !matches!(
                lang,
                Some(LangItem::Send | LangItem::Sync | LangItem::Unpin)
            ) => {
                return false;
            }

            Head::Reference(_) | Head::Pointer { .. } if lang == Some(LangItem::Unpin) => {}
            Head::Reference(Access::Shared) => match items.lang(LangItem::Sync) {
                Some(sync) => required.push((parts[0], Need::to_implement(sync))),
                None => return false,
            },
            Head::Reference(_) | Head::Array | Head::MaybeUninit => {
                required.push((parts[0], same))
            }
            Head::Tuple => required.enter_with(parts, same),
            Head::Pointer { .. } => return false,
            Head::Dyn => return self.has_bound(parts, trait_id),
            _ => {}
        }
        true
    }

    fn has_bound(&self, bounds: &[Ty], marker: ItemId) -> bool
        requires known { Knows self.now.definitions.now.items self.now.item.now.table }
        requires has { HasAll self.now.item.now.table bounds.now }
        requires traits { HasTraits self.now.definitions.now.items }
    {
        for &bound in bounds {
            if let Some(id) = trait_of(self.item.own_table().head_at(bound))
                && self.definitions.implies(id, marker)
            {
                return true;
            }
        }
        false
    }

    fn require_named(
        &self,
        id: ItemId,
        arguments: &[Ty],
        trait_id: ItemId,
        required: &mut Preorder<Condition>,
    ) -> bool
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { HasAll self.now.item.now.table arguments.now }
        requires is_type { HasData self.now.definitions.now.items id }
        requires takes { TakesParameters self.now.definitions.now.items id (length arguments.now) }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let item = data_item(self.definitions.items(), id);
        if let Some(rule) = rule_so_far(self.known, id, trait_id) {
            return rule.holds
                && self.require_conditions(item, arguments, &rule.conditions, required);
        }

        let (mut projected, mut is_all) = (Vec::new(), true);
        let Some(conditions) = settled_rule(
            self.definitions,
            item,
            trait_id,
            &mut projected,
            &mut is_all,
        ) else {
            return false;
        };
        for &(index, needed) in &conditions {
            required.push((arguments[index as usize], Need::to_implement(needed)));
        }
        self.require_each_projected(arguments, &projected, required) && is_all
    }

    fn require_each_projected(
        &self,
        arguments: &[Ty],
        all: &[Projected],
        required: &mut Preorder<Condition>,
    ) -> bool
        requires has { HasAll self.now.item.now.table arguments.now }
        requires required { HasFirsts self.now.item.now.table required.old }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        for &projected in all {
            if !self.require_projected(arguments, Some(projected), required) {
                return false;
            }
        }
        true
    }

    fn require_projected(
        &self,
        arguments: &[Ty],
        condition: Option<Projected>,
        required: &mut Preorder<Condition>,
    ) -> bool
        requires has { HasAll self.now.item.now.table arguments.now }
        requires required { HasFirsts self.now.item.now.table required.old }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let Some(projected) = condition else {
            return false;
        };
        if projected.position >= arguments.len() {
            return false;
        }
        required.push((arguments[projected.position], projected.need));
        true
    }

    /// A table starts with its parameters. A condition on an associated type holds if its trait
    /// says so, and otherwise passes to the argument that is its witness.
    fn require_conditions(
        &self,
        item: &Item,
        arguments: &[Ty],
        conditions: &[Condition],
        required: &mut Preorder<Condition>,
    ) -> bool
        requires has { HasAll self.now.item.now.table arguments.now }
        requires conditions { HasFirsts item.now.table conditions.now }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires traits {
            HasTraits self.now.definitions.now.items
            × HasItsTraits self.now.definitions.now.items item.now
        }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let mut is_all = true;
        for &(ty, need) in conditions {
            let needed = need.trait_id;
            if (ty.index() as usize) < arguments.len() {
                required.push((arguments[ty.index() as usize], need));
            } else if !is_declared(self.definitions, item, ty, needed)
                && !self.require_projected(arguments, on_own_witness(item, ty, needed), required)
            {
                is_all = false;
            }
        }
        is_all
    }
}

fn rule_so_far<'a>(known: &'a Known<'_>, id: ItemId, trait_id: ItemId) -> Option<&'a Rule>
    requires { IsOf known.now.earlier.now.items.now known.now }
    ensures {
        IfSome result (λ it. (item : _)
          → item_at known.now.earlier.now.items.now id ≡ Some item
          → HasFirsts item.table it.now.conditions)
    }
{
    for rule in &known.get(id)?.markers {
        if rule.marker == trait_id {
            return Some(rule);
        }
    }
    None
}

/// Each condition is on the parameter with that index.
fn settled_rule(
    definitions: &Definitions,
    item: &Item,
    trait_id: ItemId,
    projected: &mut Vec<Projected>,
    is_all: &mut bool,
) -> Option<Vec<(u32, ItemId)>>
    requires given { (sort_of item.now.kind ≡ Sort.Data) × IsWhole item.now }
    requires traits { HasTraits definitions.now.items }
    ensures { IfSome result (λ it. AreOnParameters item.now it) }
{
    for rule in definition_in(item).markers() {
        if rule.0 == trait_id {
            return Some(rule.1.as_slice().to_vec());
        }
    }

    let impls = definitions.impls(Some(trait_id), Head::Named(item.id()));
    let &[only] = impls.as_slice() else {
        return None;
    };
    let items = definitions.items();
    rule_of_impl(
        definitions,
        items.present(only),
        items.present_impl(only).self_ty(),
        item,
        projected,
        is_all,
    )
}

/// An impl has a rule if it is for every instance of its type. That is all that it asks, if each bound
/// is `T: Trait` or asks no more than the type itself does.
fn rule_of_impl(
    definitions: &Definitions,
    item: &Item,
    self_ty: Ty,
    definition: &Item,
    projected: &mut Vec<Projected>,
    is_all: &mut bool,
) -> Option<Vec<(u32, ItemId)>>
    requires given { Has item.now.table self_ty }
    requires traits {
        HasTraits definitions.now.items × HasItsTraits definitions.now.items item.now
    }
    ensures { IfSome result (λ it. AreOnParameters definition.now it) }
{
    let table = item.own_table();
    let arguments = table.children_at(self_ty);
    let lifetimes = table.lifetimes_at(self_ty);
    for index in 0..arguments.len() {
        if !matches!(table.head_at(arguments[index]), Head::Parameter(_))
            || arguments[..index].contains(&arguments[index])
        {
            return None;
        }
    }
    for index in 0..lifetimes.len() {
        if lifetimes[index] == Lifetime::Static || lifetimes[..index].contains(&lifetimes[index]) {
            return None;
        }
    }
    // A derived impl has only its type's own outlives bounds.
    let is_written = matches!(item.kind(), ItemKind::Impl(it) if it.origin() == Origin::Written);
    if is_written && !item.generics().outlives().is_empty() {
        *is_all = false;
    }

    let mut rule = Vec::new();
    let parameters = item.generics().parameters();
    for index in 0..parameters.len() {
        if let Parameter::Witness(bound) = parameters[index] {
            let witness = Ty::from_index(checked::to_u32(index));
            if let Some(position) = arguments.iter().position(|argument| *argument == witness) {
                let &Parameter::Witness(declared) = definition
                    .generics()
                    .parameters()
                    .get(position)?
                else {
                    return None;
                };
                if !is_implied(table, bound, self_ty, definition.own_table(), declared) {
                    return None;
                }
                continue;
            }
            if is_simds_own(table, bound, self_ty, definition) {
                continue;
            }

            let (&[subject], &[]) = (table.children_at(bound), table.lifetimes_at(bound)) else {
                *is_all = false;
                continue;
            };
            let needed = trait_of(table.head_at(bound))?;
            if !is_declared(definitions, item, subject, needed)
                && push_projected(table, arguments, subject, needed, projected).is_none()
                && push_condition(definition, arguments, subject, needed, &mut rule).is_none()
            {
                *is_all = false;
            }
        }
    }
    Some(rule)
}

/// Whether one of an item's types is an associated type that is declared with this bound.
fn is_declared(definitions: &Definitions, item: &Item, ty: Ty, needed: ItemId) -> bool
    requires given { Has item.now.table ty }
    requires traits {
        HasTraits definitions.now.items × HasItsTraits definitions.now.items item.now
    }
{
    let (items, head) = (definitions.items(), item.own_table().head_at(ty));
    let (Head::Part(_), &[witness]) = (head, item.own_table().children_at(ty)) else {
        return false;
    };
    let Some(declaring) = trait_shown_by(items, item, witness) else {
        return false;
    };

    let owner = items.present(declaring);
    let table = owner.table();
    for index in 0..items.present_trait(declaring).parts().len() {
        if let Some((id, bound)) = items.part_bound(owner, index)
            && let &[subject] = table.children_at(bound)
            && table.head_at(subject) == head
            && let &[own] = table.children_at(subject)
            && matches!(table.head_at(own), Head::Parameter(_))
            && definitions.implies(id, needed)
        {
            return true;
        }
    }
    false
}

/// For one of an item's own witnesses, or a part of one.
fn trait_shown_by(items: &Items, item: &Item, witness: Ty) -> Option<ItemId>
    requires given { Has item.now.table witness }
    requires traits { HasTraits items.now × HasItsTraits items.now item.now }
    ensures { IfSome result (HasTrait items.now) }
{
    let table = item.own_table();
    let (mut whole, mut path) = (witness, SmallVec::new());
    while let Head::Part(index) = table.head_at(whole) {
        path.push(index);
        whole = *table.children_at(whole).first()?;
    }

    let Head::Parameter(own) = table.head_at(whole) else {
        return None;
    };
    let mut shown = items.parameter_bound(item, own as usize)?.0;
    for &index in path.as_slice().iter().rev() {
        shown = items.part_bound(items.present(shown), index as usize)?.0;
    }
    Some(shown)
}

/// Whether an impl for `Simd` repeats one of its bounds, which hold wherever it is named. Another
/// type's may not, since a header's check of them ignores lifetimes.
fn is_simds_own(table: &Table, asked: Ty, self_ty: Ty, of: &Item) -> bool
    requires { Has table.now asked × Has table.now self_ty }
{
    let (Some(LangItem::Simd), ItemKind::Type(definition)) = (of.lang(), of.kind()) else {
        return false;
    };
    let from = of.own_table();
    for &declared in definition.bounds() {
        if is_implied(table, asked, self_ty, from, declared) {
            return true;
        }
    }
    false
}

/// Whether an impl's `asked` is a type's `declared` at the arguments of `self_ty`. A bound may leave
/// out bindings.
fn is_implied(table: &Table, asked: Ty, self_ty: Ty, from: &Table, declared: Ty) -> bool
    requires { Has table.now asked × Has table.now self_ty × Has from.now declared }
{
    let (wanted, given) = (table.children_at(asked), from.children_at(declared));
    for index in 0..wanted.len() {
        let is_binding = matches!(table.head_at(wanted[index]), Head::Binding(_));
        let mut is_given = false;
        for other in 0..given.len() {
            if (is_binding || other == index)
                && is_instance(table, wanted[index], self_ty, from, given[other])
            {
                is_given = true;
            }
        }
        if !is_given {
            return false;
        }
    }
    has_same_head(table, asked, self_ty, from, declared)
}

fn is_instance(table: &Table, ty: Ty, self_ty: Ty, from: &Table, declared: Ty) -> bool
    requires { Has table.now ty × Has table.now self_ty × Has from.now declared }
{
    let mut walk = Preorder::new((ty, declared));
    while let Some((part, pattern)) = walk.next() {
        if let Head::Parameter(index) = from.head_at(pattern) {
            if table.children_at(self_ty).get(index as usize).copied() != Some(part) {
                return false;
            }
            continue;
        }

        let (actual, written) = (table.children_at(part), from.children_at(pattern));
        if actual.len() != written.len() || !has_same_head(table, part, self_ty, from, pattern) {
            return false;
        }
        walk.enter_pairs(actual, written);
    }
    true
}

/// With the same lifetimes and binder.
fn has_same_head(table: &Table, ty: Ty, self_ty: Ty, from: &Table, declared: Ty) -> bool
    requires { Has table.now ty × Has table.now self_ty × Has from.now declared }
{
    let (actual, written) = (table.lifetimes_at(ty), from.lifetimes_at(declared));
    if table.head_at(ty) != from.head_at(declared) || actual.len() != written.len() {
        return false;
    }
    for index in 0..actual.len() {
        let expected = match written[index] {
            Lifetime::Declared(parameter) => table
                .lifetimes_at(self_ty)
                .get(parameter as usize)
                .copied(),
            other => Some(other),
        };
        if expected != Some(actual[index]) {
            return false;
        }
    }
    true
}

/// It is `None` unless `subject` is the argument for one of the type's parameters.
fn push_condition(
    definition: &Item,
    arguments: &[Ty],
    subject: Ty,
    needed: ItemId,
    rule: &mut Vec<(u32, ItemId)>,
) -> Option<()>
    requires { AreOnParameters definition.now rule.old }
    ensures { AreOnParameters definition.now rule.new }
{
    for index in 0..checked::to_u32(definition.generics().parameters().len()) {
        if arguments.get(index as usize).copied() == Some(subject) {
            rule.push((index, needed));
            return Some(());
        }
    }
    None
}

fn automatic_trait(items: &Items, id: ItemId) -> Option<LangItem> {
    for lang in [LangItem::Send, LangItem::Sync, LangItem::Unpin] {
        if items.lang(lang) == Some(id) {
            return Some(lang);
        }
    }
    None
}
