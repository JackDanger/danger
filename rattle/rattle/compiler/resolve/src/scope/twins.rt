// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls that a trait's `dyn` derives, of the twins of the library's traits that it has.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost {
  from Rattle.resolve.specs.Terms use
    AreBounds, AreFacts, HasTrait, HaveTheirTraits, IsBound, IsFact
};
ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::object::HIDDEN;
use super::witness::fixed_parts;
use crate::scope::{Fact, Generic, Scope, with_bindings_sorted};
use crate::steps::derive::unwritten_impl_at;
use crate::steps::is_derivable;
use crate::terms::{Arguments, TraitBound, add_items, trait_arguments};
use base::{ItemId, checked};
use types::proved::Inference;
use types::{FullName, Head, Item, LangItem, Lifetime, Origin, Parameter, Part, Sort, Ty};

// The bits of a set of markers.
const SEND: u32 = 1;
const SYNC: u32 = 2;
const UNPIN: u32 = 4;
const NO_DROP: u32 = 8;

impl<'a> Scope<'a> {
    /// Each impl and then its methods, with and without each marker. The scope starts empty.
    pub(crate) fn derive_twins(&mut self, types: &mut Inference, id: ItemId) -> Vec<Item>
        requires { IsReady self.old types.old }
        ensures { HaveTheirTraits (items_of self.old) result }
    {
        let mut derived = Vec::new();
        if !self.items().has(id, Sort::Trait) || !self.wants_twins(id) {
            return derived;
        }
        let path = self.items().present(id).path();
        let Some(bound) = self.declare_dyn_bound(types, id) else {
            return derived;
        };

        let lifetime = self.add_lifetime("_");

        // The dialect's `dyn` always has `Drop`.
        let count: u32 = if self.settings().implicit_twins {
            8
        } else {
            16
        };
        for markers in 0..count {
            if let Some(listed) = self.with_markers(types, bound, markers) {
                self.push_twins(types, path, &listed, lifetime, &mut derived);
            }
        }
        derived
    }

    /// A generic associated type is a trait too, but no `dyn` can list it.
    fn wants_twins(&self, id: ItemId) -> bool {
        (self.settings().implicit_twins || self.items().twin_of(id).is_some())
            && self.items().as_family(id).is_none()
    }

    /// The trait's bound without `Self`, with a parameter for each argument and each open type.
    fn declare_dyn_bound(&mut self, types: &mut Inference, id: ItemId) -> Option<TraitBound>
        requires ready { IsReady self.old types.old }
        requires is_trait { HasTrait (items_of self.old) id }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.old) types.new.table) }
    {
        let hidden = types.leaf(HIDDEN);
        let mut arguments = self.declare_arguments(types, self.items().present(id), hidden);
        let open = Fact::new(arguments.make_bound(self.items(), types, id, true), hidden);
        let facts = self.facts_about(types, &[open], hidden).ok()?;

        for &name in &self.open_names(types, facts.as_slice())? {
            arguments.push(self.declare_binding(types, id, name)?);
        }
        arguments.terms = with_bindings_sorted(types, arguments.terms.as_slice());
        Some(
            arguments
                .after(0, 1)
                .make_bound(self.items(), types, id, false),
        )
    }

    fn declare_arguments(&mut self, types: &mut Inference, item: &'a Item, hidden: Ty) -> Arguments
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table hidden }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { HasAll types.new.table result.terms }
    {
        let mut arguments = Arguments::new();
        arguments.push(hidden);
        for name in item.generics().lifetimes() {
            arguments.lifetimes.push(self.add_lifetime(name.as_str()));
        }

        let parameters = item.generics().parameters();
        for index in 1..parameters.len() {
            match &parameters[index] {
                Parameter::Type(name) => {
                    arguments.push(self.add_parameter(types, Generic::Type(name.as_str())))
                }
                Parameter::Const(name) => {
                    let ty = item.generics().const_type(index);
                    arguments.push(self.add_parameter(types, Generic::Const(name.as_str(), ty)))
                }
                Parameter::Witness(_) => {}
            }
        }
        arguments
    }

    fn declare_binding(&mut self, types: &mut Inference, id: ItemId, name: &'a str) -> Option<Ty>
        requires ready { IsReady self.old types.old }
        requires is_trait { HasTrait (items_of self.old) id }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfSome result (Has types.new.table) }
    {
        if self.parameter_named(name).is_some() {
            return None;
        }
        let value = self.add_parameter(types, Generic::Type(name));
        self.fix(types, id, name, value).ok()
    }

    /// The associated types that aren't fixed. It gives `None` for traits that are rarely a `dyn`'s.
    fn open_names(&self, types: &Inference, facts: &[Fact]) -> Option<Vec<&'a str>>
        requires { AreFacts (items_of self.now) types.now.table facts.now }
    {
        let (mut names, mut has_twin) = (Vec::new(), false);
        for &fact in facts {
            has_twin |= self.items().twin_of(fact.trait_id).is_some();
            self.push_open_names(types, fact, &mut names)?;
        }
        if has_twin { Some(names) } else { None }
    }

    fn push_open_names(&self, types: &Inference, fact: Fact, names: &mut Vec<&'a str>) -> Option<()>
        requires { IsFact (items_of self.now) types.now.table fact }
    {
        let declared = self.items().present_trait(fact.trait_id);
        let lang = self.items().present(fact.trait_id).lang();
        if !declared.constants().is_empty()
            || (is_derivable(lang)
                && lang != Some(LangItem::Drop)
                && is_about_self(types, fact.bound))
        {
            return None;
        }

        let parts = declared.parts();
        for index in 1..checked::to_u32(parts.len()) {
            match parts.get(index as usize) {
                Some(Part::Family(_)) => return None,
                Some(Part::Type(name)) if fixed_parts(types, fact.bound, index).is_empty() => {
                    names.push(name.as_str())
                }
                _ => {}
            }
        }
        Some(())
    }

    /// What the `dyn` lists, unless it has one of these markers already.
    fn with_markers(
        &self,
        types: &mut Inference,
        bound: TraitBound,
        markers: u32,
    ) -> Option<Vec<TraitBound>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (λ it. AreBounds (items_of self.now) types.new.table it) }
    {
        let mut listed = Vec::new();
        self.add_dyn_bound(types, bound, &mut listed).ok()?;
        self.list_drop(types, markers & NO_DROP == 0, &mut listed)?;
        if markers & SEND != 0 && !self.list_lang(types, LangItem::Send, &mut listed) {
            return None;
        }
        if markers & SYNC != 0 && !self.list_lang(types, LangItem::Sync, &mut listed) {
            return None;
        }
        if markers & UNPIN != 0 && !self.list_lang(types, LangItem::Unpin, &mut listed) {
            return None;
        }
        Some(listed)
    }

    /// It fails if the `dyn` is to lack `Drop`, but its trait implies that.
    fn list_drop(
        &self,
        types: &mut Inference,
        is_dropped: bool,
        listed: &mut Vec<TraitBound>,
    ) -> Option<()>
        requires listed { AreBounds (items_of self.now) types.old.table listed.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures listed { AreBounds (items_of self.now) types.new.table listed.new }
    {
        if is_dropped {
            self.list_lang(types, LangItem::Drop, listed);
            return Some(());
        }
        let drop = self.lang_trait(LangItem::Drop)?;
        if count_of(listed.as_slice(), drop) == 0 {
            Some(())
        } else {
            None
        }
    }

    /// Says whether it is new.
    fn list_lang(&self, types: &mut Inference, lang: LangItem, listed: &mut Vec<TraitBound>) -> bool
        requires listed { AreBounds (items_of self.now) types.old.table listed.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures listed { AreBounds (items_of self.now) types.new.table listed.new }
    {
        let Some(trait_id) = self.lang_trait(lang) else {
            return false;
        };
        if count_of(listed.as_slice(), trait_id) > 0 {
            return false;
        }
        listed.push(TraitBound::listed(self.items(), types, trait_id));
        true
    }

    fn push_twins(
        &self,
        types: &mut Inference,
        owner: &FullName,
        listed: &[TraitBound],
        lifetime: Lifetime,
        derived: &mut Vec<Item>,
    )
        requires ready { IsReady self.now types.old }
        requires listed { AreBounds (items_of self.now) types.old.table listed.now }
        requires derived { HaveTheirTraits (items_of self.now) derived.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures derived { HaveTheirTraits (items_of self.now) derived.new }
    {
        let Ok(object) = self.listing(types, listed.to_vec(), lifetime) else {
            return;
        };
        for &bound in listed {
            if count_of(listed, bound.trait_id) == 1
                && let Some(twin) = self.twin_bound(types, object, bound, listed)
            {
                let name = format!("impl-dyn-{}", derived.len());
                let path = owner.child(name.as_str());
                if let Ok(items) = unwritten_impl_at(self, types, path, twin, Origin::Derived, false) {
                    add_items(derived, items);
                }
            }
        }
    }

    fn twin_bound(
        &self,
        types: &mut Inference,
        object: Ty,
        bound: TraitBound,
        listed: &[TraitBound],
    ) -> Option<TraitBound>
        requires has { Has types.old.table object }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        requires listed { AreBounds (items_of self.now) types.old.table listed.now }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        let twin = self.items().twin_of(bound.trait_id)?;
        if !self.items().has(twin, Sort::Trait)
            || !matches!(types.head(bound.ty), Head::Bound { binds: 0, .. })
        {
            return None;
        }

        let mut arguments = Arguments::new();
        arguments.push(object);
        let parts = self.items().present_trait(twin).parts();
        for index in 1..checked::to_u32(parts.len()) {
            if let Some(Part::Type(name)) = parts.get(index as usize) {
                let value = self.listed_type(types, bound.trait_id, name.as_str(), listed)?;
                arguments.push(types.make(Head::Binding(index), &[], &[value]));
            }
        }
        Some(arguments.make_bound(self.items(), types, twin, true))
    }

    /// What a `dyn` fixes an associated type to, which this trait declares or inherits.
    fn listed_type(
        &self,
        types: &Inference,
        trait_id: ItemId,
        name: &str,
        listed: &[TraitBound],
    ) -> Option<Ty>
        requires is_trait { HasTrait (items_of self.now) trait_id }
        requires listed { AreBounds (items_of self.now) types.now.table listed.now }
        ensures { IfSome result (Has types.now.table) }
    {
        for &bound in listed {
            if self.definitions.implies(trait_id, bound.trait_id)
                && let Some(index) = self.definitions.part_named(bound.trait_id, name)
                && matches!(types.head(bound.ty), Head::Bound { binds: 0, .. })
            {
                let fixed = fixed_parts(types, bound.ty, index);
                return fixed.as_slice().first().copied();
            }
        }
        None
    }
}

/// Whether the bound is like `Clone` or `PartialEq`, and unlike `PartialEq<u8>`.
fn is_about_self(types: &Inference, bound: Ty) -> bool
    requires { Has types.now.table bound }
{
    matches!(trait_arguments(types, bound).last(), Some(&it) if types.head(it) == HIDDEN)
}

fn count_of(listed: &[TraitBound], trait_id: ItemId) -> usize {
    listed.iter().filter(|it| it.trait_id == trait_id).count()
}
