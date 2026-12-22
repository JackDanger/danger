// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking an associated type from a fact, and the lifetimes at which that is done under a `for<..>`.
//!
//! To find those lifetimes, each `for<..>` on the way to a witness is opened at the lifetimes of one
//! more binder, which is around the whole fact. What is written then gives them their values.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, HasTrait, IsFact };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::scope::witness::fixed_parts;
use crate::scope::{Fact, Scope};
use crate::terms::{
    Arguments, Rebinding, TraitBound, add_bound_lifetimes, out_of_binder, trait_arguments,
    under_binder,
};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Lifetime, Table, Ty};
use walk::Preorder;

/// A fact with no `for<..>` left, and the lifetimes at which its witness's parts are taken.
#[derive(Drop)]
pub(crate) struct Opened {
    pub(super) fact: Fact,
    pub(super) taken: SmallVec<Lifetime>,
}

impl Scope<'_> {
    pub(super) fn project(&mut self, types: &mut Inference, fact: Fact, index: u32) -> Ty
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        self.project_at(types, fact, &[], index)
    }

    /// The fact's bound is at these lifetimes of its witness's `for<..>`.
    pub(super) fn project_at(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        index: u32,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let Some(&value) = fixed_parts(types, fact.bound, index).as_slice().first() else {
            return self.part_of(types, fact.witness, taken, index);
        };

        let binds_nothing = matches!(types.head(fact.bound), Head::Bound { binds: 0, .. });
        if binds_nothing && (!taken.is_empty() || is_at_arguments(types, fact.witness)) {
            out_of_binder(types, value, 0)
        } else if binds_nothing || bound_lifetimes(types, value).is_empty() {
            value
        } else {
            self.part_of(types, fact.witness, taken, index)
        }
    }

    /// What `project` gives a header for another impl, with no copy of the impl's arguments.
    pub(super) fn value_in_impl(&self, types: &mut Inference, witness: Ty, index: u32) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        let Head::Impl(id) = types.head(witness) else {
            return None;
        };
        if self.is_body || self.assumed_bound(types, witness).is_some() {
            return None;
        }

        let item = self.items().find_known(id)?;
        let (table, (trait_id, bound)) = (item.table(), self.items().header_bound(item)?);
        if binds_of(table.head_at(bound)) > 0 || !self.is_type_part(trait_id, index) {
            return None;
        }
        let &value = table.children_at(binding_in(table, bound, index)?).first()?;
        Some(Arguments::of(types, witness).apply(types, table, value))
    }

    pub(super) fn part_of(
        &mut self,
        types: &mut Inference,
        witness: Ty,
        taken: &[Lifetime],
        index: u32,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        if !self.is_body {
            return types.make(Head::Part(index), taken, &[witness]);
        }

        let mut goals = std::mem::replace(&mut self.goals, Vec::new());
        let ty = types.part(witness, index, &mut goals);
        self.cover(types);
        self.goals = goals;
        ty
    }

    /// `<T as Trait<'a>>::Name`, where `written` is that bound, or else `T::Name`. A body's
    /// lifetimes are inferred.
    pub(super) fn project_as_written(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        written: Option<Ty>,
        index: u32,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        requires written { HasAny types.old.table written }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        if self.is_body {
            return Ok(self.project(types, fact, index));
        }
        let (witness, mut count) = (under_binder(types, fact.witness), 0);
        let Some(opened) = self.open(types, witness, &mut count) else {
            return Ok(self.normal_projection(types, fact, index));
        };

        let values = written_values(types, opened.fact.bound, written, count)?;
        let ty = self.project_at(types, opened.fact, opened.taken.as_slice(), index);
        with_values(types, ty, &values)
    }

    /// Opens each `for<..>` on the way to a witness, at lifetimes of the binder around it from
    /// `count` on. It is `None` if there is nothing to open.
    pub(super) fn open(&self, types: &mut Inference, witness: Ty, count: &mut u32) -> Option<Opened>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (λ it. IsFact (items_of self.now) types.new.table it.fact) }
    {
        let (mut route, mut whole) = (route_to(types, witness), root_of(types, witness));
        let mut has_opened = false;
        while let Some(part) = route.next() {
            whole = self.take_from(types, whole, part, count)?;
            has_opened |= types.lifetimes(whole).len() > types.lifetimes(part).len();
        }

        let closed = self.bound_of(types, whole)?;
        let taken = next_lifetimes(types, closed.ty, count);
        if !has_opened && taken.is_empty() {
            return None;
        }
        let fact = Fact::new(
            opened_at(self.items(), types, closed, taken.as_slice()),
            whole,
        );
        Some(Opened { fact, taken })
    }

    /// The same part of another witness, at the lifetimes that it names or else at the next ones.
    fn take_from(&self, types: &mut Inference, whole: Ty, part: Ty, count: &mut u32) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires has { HasBoth types.old.table whole part }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        let Head::Part(index) = types.head(part) else {
            return None;
        };
        let mut taken = SmallVec::from_slice(types.lifetimes(part));
        if taken.is_empty() {
            let bound = self.bound_of(types, whole)?;
            taken = next_lifetimes(types, bound.ty, count);
        }
        Some(types.make(Head::Part(index), taken.as_slice(), &[whole]))
    }

    /// Whether a trait's part is a witness under a `for<..>`.
    pub(super) fn takes_lifetimes(&self, trait_id: ItemId, index: u32) -> bool
        requires { HasTrait (items_of self.now) trait_id }
    {
        let item = self.items().present(trait_id);
        match self.items().part_bound(item, index as usize) {
            Some((_, bound)) => item.table().taken_at(bound) > 0,
            None => false,
        }
    }

    /// Whether a bound on the trait may have this binding. A binding is checked at one lifetime, so
    /// inside a supertrait's `for<..>` it may only repeat one that the trait has.
    pub(super) fn may_bind(&self, types: &Inference, trait_id: ItemId, binding: Ty) -> bool
        requires is_trait { HasTrait (items_of self.now) trait_id }
        requires has { Has types.now.table binding }
    {
        let (mut outer, mut rest) = (trait_id, binding);
        while let (Head::Binding(index), &[inner]) = (types.head(rest), types.children(rest)) {
            let Some(supertrait) = self.definitions.supertrait(outer, index) else {
                break;
            };
            if self.takes_lifetimes(outer, index) && !self.repeats(types, outer, index, inner) {
                return false;
            }
            (outer, rest) = (supertrait, inner);
        }
        true
    }

    /// Whether a trait's bound at this index fixes the type that the binding does.
    fn repeats(&self, types: &Inference, trait_id: ItemId, index: u32, binding: Ty) -> bool
        requires is_trait { HasTrait (items_of self.now) trait_id }
        requires has { Has types.now.table binding }
    {
        let item = self.items().present(trait_id);
        match self.items().part_bound(item, index as usize) {
            Some((_, bound)) => fixes_same_type(item.table(), bound, types, binding),
            None => false,
        }
    }
}

fn fixes_same_type(table: &Table, bound: Ty, types: &Inference, binding: Ty) -> bool
    requires declared { Has table.now bound }
    requires has { Has types.now.table binding }
{
    let (mut declared, mut written) = (bound, binding);
    while let (Head::Binding(index), &[inner, ..]) = (types.head(written), types.children(written))
    {
        let Some(same) = binding_in(table, declared, index) else {
            return false;
        };
        (declared, written) = (same, inner);
    }
    true
}

fn binding_in(table: &Table, bound: Ty, index: u32) -> Option<Ty>
    requires { Has table.now bound }
    ensures { HasAny table.now result }
{
    for &child in table.children_at(bound) {
        if table.head_at(child) == Head::Binding(index) {
            return Some(child);
        }
    }
    None
}

/// One for each lifetime that a bound's parts are taken at. Nothing depends on one that its
/// arguments don't have.
fn next_lifetimes(types: &Inference, bound: Ty, count: &mut u32) -> SmallVec<Lifetime>
    requires { Has types.now.table bound }
{
    let (mut next, taken) = (SmallVec::new(), types.table().taken_at(bound));
    if taken == 0 {
        return next;
    }

    let mut used = SmallVec::from_slice(types.lifetimes(bound));
    for &argument in trait_arguments(types, bound) {
        add_bound_lifetimes(types, argument, 0, true, &mut used);
    }
    for index in 0..taken {
        if used.as_slice().contains(&innermost(index)) {
            next.push(innermost(*count));
            *count = count.saturating_add(1);
        } else {
            next.push(Lifetime::Static);
        }
    }
    next
}

fn innermost(index: u32) -> Lifetime {
    Lifetime::HigherRanked { depth: 0, index }
}

pub(super) fn binds_of(bound: Head) -> u32 {
    match bound {
        Head::Bound { binds, .. } => binds,
        _ => 0,
    }
}

/// A bound with these lifetimes for those of its `for<..>`.
pub(super) fn opened_at(
    items: &types::Items,
    types: &mut Inference,
    bound: TraitBound,
    taken: &[Lifetime],
) -> TraitBound
    requires { Has types.old.table bound.ty }
    ensures keeps { Adds items.now types.old types.new }
    ensures has { Has types.new.table result.ty }
    ensures is { result.trait_id ≡ bound.trait_id }
{
    if taken.is_empty() {
        return bound;
    }
    let inside = Arguments::of(types, bound.ty).make(types, Head::Tuple);
    let outside = Rebinding::Remove(taken).apply(types, inside, 0);
    Arguments::of(types, outside).make_bound(items, types, bound.trait_id, true)
}

/// What a written bound gives for each of the `count` lifetimes that `opened` is at.
fn written_values(
    types: &mut Inference,
    opened: Ty,
    written: Option<Ty>,
    count: u32,
) -> Result<Vec<Lifetime>, Error>
    requires has { Has types.old.table opened }
    requires written { HasAny types.old.table written }
    ensures { AddsNothing types.old.table types.new.table }
{
    let mut values = vec![Lifetime::Inferred; count as usize];
    if let Some(bound) = written
        && matches!(types.head(bound), Head::Bound { binds: 0, .. })
    {
        let wanted = under_binder(types, bound);
        if !capture(types, opened, wanted, &mut values) {
            return Err(Error::UnmetBound);
        }
    }
    Ok(values)
}

/// Takes a type out of the binder around it. Each lifetime of that binder that it has needs a value.
fn with_values(types: &mut Inference, ty: Ty, values: &[Lifetime]) -> Result<Ty, Error>
    requires { Has types.old.table ty }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { IfOk result (Has types.new.table) }
{
    let (remove, needed) = (Rebinding::Remove(values), bound_lifetimes(types, ty));
    let given = remove.apply_to_lifetimes(needed.as_slice(), 0);
    if given.as_slice().contains(&Lifetime::Inferred) {
        return Err(Error::UnnamedBoundLifetime);
    }
    Ok(remove.apply(types, ty, 0))
}

/// Whether a bound on the same type holds at every lifetime of the `for<..>` around `subject`.
pub(super) fn holds_for_all(
    items: &types::Items,
    types: &mut Inference,
    bound: TraitBound,
    subject: Ty,
) -> bool
    requires { HasBoth types.old.table bound.ty subject }
    ensures { Grows types.old.table types.new.table }
{
    let mut all = Vec::new();
    for index in 0..binds_of(types.head(bound.ty)) {
        all.push(innermost(index));
    }
    let pattern = opened_at(items, types, bound, &all);

    let mut arguments = Arguments::new();
    arguments.push(subject);
    let plain = arguments.make_bound(items, types, bound.trait_id, true);
    let wanted = under_binder(types, plain.ty);
    let mut values = vec![Lifetime::Inferred; all.len()];
    capture(types, pattern.ty, wanted, &mut values)
}

/// Gives the lifetimes of the binder around two bounds the values that make the first into the second.
fn capture(types: &Inference, pattern: Ty, wanted: Ty, values: &mut Vec<Lifetime>) -> bool
    requires { HasBoth types.now.table pattern wanted }
{
    let mut walk = Preorder::new((pattern, wanted, 0u32));
    while let Some((left, right, outside)) = walk.next() {
        let inside = outside.saturating_add(types.head(left).binds_lifetimes() as u32);
        if !capture_all(
            types.lifetimes(left),
            types.lifetimes(right),
            inside,
            values,
        ) {
            return false;
        }
        let (parts, others) = (types.children(left), types.children(right));
        for index in 0..parts.len() {
            if index < others.len()
                && !matches!(types.head(parts[index]), Head::Binding(_) | Head::Impl(_))
            {
                walk.push((parts[index], others[index], inside));
            }
        }
    }
    true
}

/// Both lists are under `inside` binders of their own.
fn capture_all(
    patterns: &[Lifetime],
    written: &[Lifetime],
    inside: u32,
    values: &mut Vec<Lifetime>,
) -> bool {
    if patterns.len() != written.len() {
        return false;
    }
    for index in 0..patterns.len() {
        if !capture_one(patterns[index], written[index], inside, values) {
            return false;
        }
    }
    true
}

fn capture_one(
    pattern: Lifetime,
    written: Lifetime,
    inside: u32,
    values: &mut Vec<Lifetime>,
) -> bool {
    let position = match pattern {
        Lifetime::HigherRanked { depth, index } if depth == inside => index as usize,
        _ => return pattern == written,
    };
    let value = match written {
        Lifetime::HigherRanked { depth, index } if depth > inside => Lifetime::HigherRanked {
            depth: depth - inside - 1,
            index,
        },
        Lifetime::HigherRanked { .. } => return false,
        free => free,
    };

    if position >= values.len() {
        return false;
    }
    if values[position] == Lifetime::Inferred {
        values[position] = value;
    }
    values[position] == value
}

/// Whether a part, or any that it is a part of, is taken at lifetimes.
pub(super) fn is_taken(types: &Inference, part: Ty) -> bool
    requires { Has types.now.table part }
{
    let mut next = part;
    while let (Head::Part(_), &[whole]) = (types.head(next), types.children(next)) {
        if !types.lifetimes(next).is_empty() {
            return true;
        }
        next = whole;
    }
    false
}

/// Whether a witness has arguments, which may have the lifetimes of a binder around it.
pub(super) fn is_at_arguments(types: &Inference, witness: Ty) -> bool
    requires { Has types.now.table witness }
{
    let root = root_of(types, witness);
    matches!(types.head(root), Head::Apply(_) | Head::Impl(_) | Head::BuiltIn(_))
        || is_taken(types, witness)
}

/// The first witness on the way that is no part of another.
pub(super) fn root_of(types: &Inference, witness: Ty) -> Ty
    requires { Has types.now.table witness }
    ensures { Has types.now.table result }
{
    let mut next = witness;
    while let (Head::Part(_), &[whole]) = (types.head(next), types.children(next)) {
        next = whole;
    }
    next
}

/// The parts on the way from that root.
fn route_to(types: &Inference, witness: Ty) -> Preorder<Ty>
    requires { Has types.now.table witness }
    ensures { HasAll types.now.table result }
{
    let (mut route, mut next) = (Preorder::empty(), witness);
    while let (Head::Part(_), &[whole]) = (types.head(next), types.children(next)) {
        route.push(next);
        next = whole;
    }
    route
}

/// Those of the binder around the type.
fn bound_lifetimes(types: &Inference, ty: Ty) -> SmallVec<Lifetime>
    requires { Has types.now.table ty }
{
    let mut found = SmallVec::new();
    add_bound_lifetimes(types, ty, 0, true, &mut found);
    found
}
