// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that an impl's method gets from its trait's.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use HasSubject, HasSubjects, HasTrait, IsFact };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::scope::{Bounds, Elision, Fact, Scope, Subject};
use crate::terms::{Arguments, TraitBound, are_same};
use base::checked;
use syntax::Bound;
use types::proved::Inference;
use types::{Head, Item, LangItem, Lifetime, Outlives, Table, Ty};

impl<'a> Scope<'a> {
    /// A caller passes the witnesses that the trait lists, so this takes those in place of the written
    /// bounds. It gives `None` unless each written one is among them.
    pub(crate) fn assume_from_trait(
        &mut self,
        types: &mut Inference,
        declared: &'a Item,
        written: &Bounds<'a>,
    ) -> Option<()>
        requires ready { IsReady self.old types.old }
        requires written { HasSubjects types.old.table written.now }
        requires names { HasItsTraits (items_of self.old) declared.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        let mut arguments = self.arguments_in_trait(types, declared)?;
        self.take_parameters_of(types, declared, &mut arguments);

        let mut named = Vec::new();
        for &(subject, bound) in written.as_slice() {
            self.find_written(types, subject, bound, &mut named)?;
        }
        self.note_unwritten(types, &named);
        Some(())
    }

    /// Up to the method's own witnesses. The borrow checker reports any lifetime that is wrong.
    fn arguments_in_trait(&self, types: &mut Inference, declared: &Item) -> Option<Arguments>
        requires { IsReady self.now types.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (λ it. HasAll types.new.table it.terms) }
    {
        let mut arguments = self.arguments_for_trait(types)?;
        let count = declared.generics().lifetimes().len();
        arguments
            .lifetimes
            .extend_from_slice(&vec![Lifetime::Static; count]);
        if arguments.terms.len() == declared.generics().written_count().saturating_add(1) {
            Some(arguments)
        } else {
            None
        }
    }

    /// In an impl's method, its parameters so far as the trait's method takes them.
    pub(crate) fn arguments_for_trait(&self, types: &mut Inference) -> Option<Arguments>
        requires { IsReady self.now types.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (λ it. HasAll types.new.table it.terms) }
    {
        let outer = *self.facts_where(types, true).as_slice().first()?;
        let of_impl = types.lifetimes(outer.witness).len();
        let own = self
            .own_arguments(types)
            .after(of_impl, self.inherited as usize);

        let mut arguments = Arguments::of_trait(types, outer.bound, outer.witness);
        arguments.extend(own.terms.as_slice());
        arguments
            .lifetimes
            .extend_from_slice(own.lifetimes.as_slice());
        Some(arguments)
    }

    /// Assumes the witnesses that `arguments` lacks.
    fn take_parameters_of(
        &mut self,
        types: &mut Inference,
        declared: &'a Item,
        arguments: &mut Arguments,
    )
        requires ready { IsReady self.old types.old }
        requires arguments { HasAll types.old.table arguments.old.terms }
        requires names { HasItsTraits (items_of self.old) declared.now }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
    {
        let parameters = declared.generics().parameters();
        for index in arguments.terms.len()..parameters.len() {
            if let Some(bound) = self.items().parameter_bound(declared, index) {
                self.assume_instance(types, declared.table(), bound, arguments);
            }
        }
    }

    /// Assumes that what each of these references points to outlives it.
    pub(crate) fn assume_borrows(&mut self, types: &mut Inference, inputs: &[Ty])
        requires ready { IsReady self.old types.old }
        requires inputs { HasAll types.old.table inputs.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        for &input in inputs {
            if self.is_reference(types.head(input))
                && let &[lifetime] = types.lifetimes(input)
            {
                let target = types.child(input, 0);
                self.cover(types);
                self.outlives.push(Outlives::Type(target, lifetime));
            }
        }
    }

    fn is_reference(&self, head: Head) -> bool {
        match head {
            Head::Named(id) => {
                let items = self.items();
                Some(id) == items.lang(LangItem::RefSlice)
                    || Some(id) == items.lang(LangItem::MutSlice)
            }
            _ => matches!(head, Head::Reference(_)),
        }
    }

    fn assume_instance(
        &mut self,
        types: &mut Inference,
        from: &Table,
        declared: (base::ItemId, Ty),
        arguments: &mut Arguments,
    )
        requires ready { IsReady self.old types.old }
        requires arguments { HasAll types.old.table arguments.old.terms }
        requires own { HasTrait (items_of self.old) declared.0 × Has from.now declared.1 }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
    {
        let ty = self.copy_type(types, arguments, from, declared.1);
        let bound = TraitBound {
            trait_id: declared.0,
            ty,
        };
        arguments.push(types.leaf(Head::Parameter(checked::to_u32(self.parameters.len()))));
        self.assume(types, bound);
    }

    /// Adds the parameter that shows a written bound. One that a supertrait shows would let the body
    /// use more than it wrote.
    fn find_written(
        &mut self,
        types: &mut Inference,
        subject: Subject<'a>,
        written: Bound<'a>,
        named: &mut Vec<u32>,
    ) -> Option<()>
        requires ready { IsReady self.old types.old }
        requires subject { HasSubject types.old.table subject }
        ensures { Declares self.old self.new types.old types.new }
    {
        let Bound::Trait {
            is_optional: false,
            lifetimes,
            path,
        } = written
        else {
            return self.assume_bound(types, subject, written).ok();
        };

        self.recover(Elision::Forbidden);
        let bound = self
            .trait_bound(types, subject, path, Some(lifetimes))
            .ok()?;
        let fact = self.exact_fact(types, bound)?;
        match types.head(fact.witness) {
            Head::Parameter(index) => named.push(index),
            Head::Part(_) => return None,
            _ => {}
        }
        Some(())
    }

    fn note_unwritten(&mut self, types: &Inference, named: &[u32])
        requires { IsReady self.old types.now }
        ensures { Stays self.old self.new }
    {
        let mut unwritten = Vec::new();
        for index in self.inherited..checked::to_u32(self.parameters.len()) {
            if let Some(fact) = self.fact_of_parameter(types, index)
                && !named.contains(&index)
                && !self.is_implicit(types, fact, &unwritten)
                && !self.is_clone_of_copy(types, fact, named)
            {
                unwritten.push(index);
            }
        }
        self.unwritten = unwritten;
    }

    /// Whether the settings add this bound to a written `Copy`.
    fn is_clone_of_copy(&self, types: &Inference, fact: Fact, named: &[u32]) -> bool
        requires ready { IsReady self.now types.now }
        requires fact { IsFact (items_of self.now) types.now.table fact }
    {
        let shown = Some(fact.trait_id);
        if self.implicit_clone() != shown && self.drop_of_copy() != shown {
            return false;
        }
        for &index in named {
            if let Some(other) = self.fact_of_parameter(types, index)
                && self.items().lang(LangItem::Copy) == Some(other.trait_id)
                && are_same(
                    types,
                    types.child(other.bound, 0),
                    types.child(fact.bound, 0),
                )
            {
                return true;
            }
        }
        false
    }

    /// Whether the settings give a bound, though the body lacks the `unwritten` witnesses.
    fn is_implicit(&self, types: &Inference, fact: Fact, unwritten: &[u32]) -> bool
        requires { IsFact (items_of self.now) types.now.table fact }
    {
        for &index in unwritten {
            if types.contains(fact.bound, Head::Parameter(index)) {
                return false;
            }
        }

        let (id, subject) = (Some(fact.trait_id), types.child(fact.bound, 0));
        (id == self.implicit_drop() || id == self.implicit_unconditional())
            && matches!(types.head(subject), Head::Parameter(_) | Head::Part(_))
    }

    /// Apart from their lifetimes.
    pub(crate) fn has_same_bounds(&self, types: &Inference, other: &Scope<'a>) -> bool
        requires { IsReady self.now types.now × IsReady other.now types.now }
    {
        let (own, others) = (self.facts(), other.facts());
        if own.len() != others.len() {
            return false;
        }
        for index in 0..own.len() {
            if !are_same(types, own[index].bound, others[index].bound) {
                return false;
            }
        }
        true
    }
}

/// How many parameters a member adds to its trait's or its impl's.
pub(crate) fn own_count(member: &Item) -> usize {
    let generics = member.generics();
    generics
        .parameters()
        .len()
        .saturating_sub(generics.inherited() as usize)
}
