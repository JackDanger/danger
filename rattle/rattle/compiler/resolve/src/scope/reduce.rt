// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replacing the projections whose values are known, as a step of the search. An impl's condition
//! such as `I::Item: Clone` has one once `I` has its witness.
//!
//! The search takes a binding such as `Item = u8` on trust. The trait solver checks it later if the
//! header keeps the witness, and otherwise it is checked here.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, items_of };
ghost { from Rattle.resolve.specs.Steps.Search use IsNext };
ghost { from Rattle.resolve.specs.Terms use Adds, HasFact, IsBound, IsFact };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::projection::is_at_arguments;
use super::search::{Frame, Next, Task, Wanted, met_by};
use super::witness::{fixed_parts, is_generic, is_same_bound};
use crate::Error;
use crate::scope::{Fact, Scope};
use crate::terms::{Arguments, TraitBound, are_same, out_of_binder};
use types::proved::Inference;
use types::{Head, Item, ItemKind, Ty};
use walk::{Postorder, Preorder, Seen, Step};

impl<'a> Scope<'a> {
    /// Only the bound of the fact that it gives means anything.
    pub(super) fn reduce(&self, types: &mut Inference, wanted: Wanted) -> Next<'a>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsNext (items_of self.now) types.new.table result }
    {
        if !types.is_too_large(wanted.bound.ty, self.items().limits()) {
            let mut walk = Preorder::new(wanted.bound.ty);
            while let Some(part) = walk.next() {
                if let Some(next) = self.reduce_part(types, wanted, part) {
                    return next;
                }
                walk.enter(types.children(part));
            }
        }
        met_by(Fact::new(wanted.bound, wanted.bound.ty))
    }

    fn reduce_part(&self, types: &mut Inference, wanted: Wanted, part: Ty) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires part { Has types.old.table part }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let Head::Part(index) = types.head(part) else {
            return None;
        };
        if !types.lifetimes(part).is_empty() {
            return None;
        }

        let witness = types.child(part, 0);
        let whole = Fact::new(self.bound_of(types, witness)?, witness);
        if self.is_type_part(whole.trait_id, index) {
            let value = fixed_value(types, whole, index)?;
            return Some(self.reduce_further(types, wanted, part, value));
        }

        let inner = self.part_fact(types, whole, index)?;
        if !matches!(types.head(inner.bound), Head::Bound { binds: 0, .. }) {
            return None;
        }
        let task = self.part_impl(types, whole, index, inner.shown())?;
        Some(stack::Step::Call(task, Frame::Projected(wanted, part)))
    }

    pub(super) fn after_projected(
        &self,
        types: &mut Inference,
        wanted: Wanted,
        part: Ty,
        found: Option<Fact>,
    ) -> Next<'a>
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsNext (items_of self.now) types.new.table result }
    {
        match found {
            Some(fact) => self.reduce_further(types, wanted, part, fact.witness),
            None => met_by(Fact::new(wanted.bound, wanted.bound.ty)),
        }
    }

    fn reduce_further(&self, types: &mut Inference, wanted: Wanted, part: Ty, value: Ty) -> Next<'a>
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires value { Has types.old.table value }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsNext (items_of self.now) types.new.table result }
    {
        let ty = replaced(types, wanted.bound.ty, part, value);
        // A bound may give a projection as its own value. Any other replacement makes types.
        if ty == wanted.bound.ty {
            return met_by(Fact::new(wanted.bound, ty));
        }
        stack::Step::Tail(Task::Reduce(Wanted::new(wanted.bound.like(ty))))
    }
}

impl Scope<'_> {
    /// One of the item's witnesses. An alias may not keep it.
    pub(super) fn require_for(
        &mut self,
        types: &mut Inference,
        item: &Item,
        bound: TraitBound,
    ) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        match item.kind() {
            ItemKind::Alias(_) => self.require_checked(types, bound),
            // An impl may have a parameter that isn't written, which one of its bindings decides.
            ItemKind::Impl(_) if types.has_unknown(bound.ty) => self.require_checked(types, bound),
            _ => self.require(types, bound),
        }
    }

    /// For a witness that the header may not keep.
    pub(super) fn require_checked(
        &mut self,
        types: &mut Inference,
        bound: TraitBound,
    ) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        let is_left_to_uses = self.assumes_needs && is_generic(types, bound.ty);
        let fact = self.require(types, bound)?;
        if !self.is_body && !is_left_to_uses {
            self.check_bindings(types, bound.ty, fact.witness)?;
            self.check_within(types, fact.witness)?;
        }
        Ok(fact)
    }

    fn check_within(&mut self, types: &mut Inference, witness: Ty) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table witness }
        ensures { Continues self.old self.new types.old types.new }
    {
        let (mut walk, mut seen) = (Preorder::new(witness), Seen::new());
        while let Some(part) = walk.next() {
            if seen.is_new(part) {
                walk.enter(types.children(part));
                self.check_conditions(types, part)?;
            }
        }
        Ok(())
    }

    /// Those of an impl or a type, at the arguments that the term has.
    fn check_conditions(&mut self, types: &mut Inference, term: Ty) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table term }
        ensures { Continues self.old self.new types.old types.new }
    {
        for index in 0..types.children(term).len() {
            if let Some(bound) = self.condition_with_binding(types, term, index) {
                let witness = types.child(term, index);
                self.check_bindings(types, bound, witness)?;
            }
        }
        Ok(())
    }

    fn condition_with_binding(&self, types: &mut Inference, term: Ty, index: usize) -> Option<Ty>
        requires { Has types.old.table term }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        let (Head::Impl(id) | Head::Named(id)) = types.head(term) else {
            return None;
        };
        let item = self.items().find_known(id)?;
        let declared = self.items().parameter_bound(item, index)?;
        if !traits::proved::has_binding(item.table(), declared.1) {
            return None;
        }
        Some(
            Arguments::of(types, term)
                .apply_bound(types, item.table(), declared)
                .ty,
        )
    }

    fn check_bindings(&mut self, types: &mut Inference, bound: Ty, witness: Ty) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires has { HasBoth types.old.table bound witness }
        ensures { Continues self.old self.new types.old types.new }
    {
        let mut walk = Preorder::empty();
        walk.enter_with(types.children(bound), witness);
        while let Some((binding, whole)) = walk.next() {
            if let Some(inner) = self.check_binding(types, binding, whole)? {
                walk.enter_with(types.children(binding), inner);
            }
        }
        Ok(())
    }

    /// If the binding is of a supertrait, this gives that witness.
    fn check_binding(
        &mut self,
        types: &mut Inference,
        binding: Ty,
        whole: Ty,
    ) -> Result<Option<Ty>, Error>
        requires ready { IsReady self.old types.old }
        requires has { HasBoth types.old.table binding whole }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (HasAny types.new.table) }
    {
        let Head::Binding(index) = types.head(binding) else {
            return Ok(None);
        };
        let Some(shown) = self.trait_shown(types, whole) else {
            return Ok(None);
        };
        if !self.is_type_part(shown.trait_id, index) {
            return self.part_witness(types, Fact::new(shown, whole), index);
        }

        let written = types.child(binding, 0);
        let part = self.part_of(types, whole, &[], index);
        self.check_equal(types, written, part)?;
        Ok(None)
    }

    fn part_witness(
        &self,
        types: &mut Inference,
        whole: Fact,
        index: u32,
    ) -> Result<Option<Ty>, Error>
        requires ready { IsReady self.now types.old }
        requires whole { IsFact (items_of self.now) types.old.table whole }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (HasAny types.new.table) }
    {
        let Some(part) = self.part_fact(types, whole, index) else {
            return Ok(None);
        };
        match self.part_impl(types, whole, index, part.shown()) {
            Some(by_impl) => Ok(Some(self.search_or(types, by_impl, part)?.witness)),
            None => Ok(Some(part.witness)),
        }
    }

    fn check_equal(&mut self, types: &mut Inference, written: Ty, part: Ty) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires has { HasBoth types.old.table written part }
        ensures { Continues self.old self.new types.old types.new }
    {
        let expected = self.normalize_fully(types, written)?;
        let found = self.normalize_fully(types, part)?;
        if types.has_unknown(expected) {
            types.unify(expected, found);
        }
        if self.differ(types, expected, found)? {
            return Err(Error::UnmetBound);
        }
        Ok(())
    }

    /// A value that a trait's own bound gives may not be normal.
    fn normalize_fully(&mut self, types: &mut Inference, written: Ty) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table written }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let mut ty = written;
        for _ in 0..self.items().limits().search_depth() {
            let next = self.normalize(types, ty);
            if types.is_too_large(next, self.items().limits()) {
                return Err(Error::TypeTooLarge);
            } else if are_same(types, next, ty) {
                return Ok(next);
            }
            ty = next;
        }
        Err(Error::Reached(limits::Limit::SearchDepth))
    }

    fn differ(&self, types: &mut Inference, a: Ty, b: Ty) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires has { HasBoth types.old.table a b }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        let mut walk = Preorder::new((a, b));
        while let Some((left, right)) = walk.next() {
            if left != right && self.is_settled(types, left)? && self.is_settled(types, right)? {
                if !have_same_shape(types, left, right) {
                    return Ok(true);
                }
                walk.enter_pairs(types.children(left), types.children(right));
            }
        }
        Ok(false)
    }

    /// Whether the trait solver would leave this head as it is.
    fn is_settled(&self, types: &mut Inference, ty: Ty) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table ty }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        match types.head(ty) {
            Head::Part(_) if !is_at_arguments(types, ty) => {
                let witness = types.child(ty, 0);
                self.is_sole_assumption(types, witness)
            }
            Head::Part(_) | Head::BuiltIn(_) | Head::Uncomputed(..) | Head::Error => Ok(false),
            _ => Ok(true),
        }
    }

    /// Whether it is under no `for<..>`, and no other bound in scope could fix its types.
    fn is_sole_assumption(&self, types: &mut Inference, witness: Ty) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        if self.open(types, witness, &mut 0).is_some() {
            return Ok(false);
        }
        let Some(bound) = self.bound_of(types, witness) else {
            return Ok(false);
        };
        let (known, subject) = (self.facts_where(types, false), types.child(bound.ty, 0));
        let about = self.facts_about(types, known.as_slice(), subject)?;
        Ok(!has_rival(types, about.as_slice(), Fact::new(bound, witness)))
    }
}

fn has_rival(types: &Inference, facts: &[Fact], fact: Fact) -> bool
    requires { All (HasFact types.now.table) facts.now × HasFact types.now.table fact }
{
    for &other in facts {
        if is_same_bound(types, other.shown(), fact.shown())
            && !are_same(types, other.witness, fact.witness)
        {
            return true;
        }
    }
    false
}

/// Lifetimes don't count, and so nor does how many a head binds.
fn have_same_shape(types: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth types.now.table a b }
{
    types.children(a).len() == types.children(b).len()
        && match (types.head(a), types.head(b)) {
            (
                Head::Function { is_unsafe, .. },
                Head::Function {
                    is_unsafe: other,
                    ..
                },
            ) => is_unsafe == other,
            (
                Head::Bound { trait_id, .. },
                Head::Bound {
                    trait_id: other,
                    ..
                },
            ) => trait_id == other,
            (left, right) => left == right,
        }
}

/// An associated type, if the fact's bound gives it and has no `for<..>`.
fn fixed_value(types: &mut Inference, fact: Fact, index: u32) -> Option<Ty>
    requires { Has types.old.table fact.bound × Has types.old.table fact.witness }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAny types.new.table result }
{
    let value = *fixed_parts(types, fact.bound, index).as_slice().first()?;
    if !matches!(types.head(fact.bound), Head::Bound { binds: 0, .. }) {
        None
    } else if is_at_arguments(types, fact.witness) {
        Some(out_of_binder(types, value, 0))
    } else {
        Some(value)
    }
}

fn replaced(types: &mut Inference, ty: Ty, projection: Ty, value: Ty) -> Ty
    requires has { Has types.old.table ty }
    requires value { Has types.old.table value }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let mut walk = Postorder::new(ty);
    loop {
        match walk.step() {
            Step::Enter(part) if part == projection => walk.finish(value),
            Step::Enter(part) if types.children(part).is_empty() => walk.finish(part),
            Step::Enter(part) => walk.open(part, types.children(part)),
            Step::Leave(part) => walk.finish(rebuilt(types, part, walk.results())),
            Step::Done => return walk.result(),
        }
    }
}

fn rebuilt(types: &mut Inference, ty: Ty, children: &[Ty]) -> Ty
    requires has { Has types.old.table ty }
    requires children { HasAll types.old.table children.now }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let (head, old) = types.node(ty);
    if children.len() == old.len() && children != old {
        types.with_children(ty, head, children)
    } else {
        ty
    }
}
