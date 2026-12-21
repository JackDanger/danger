// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that each table is for its whole bound, and not just for its trait.

ghost { from Rattle.body.specs.Internal.Structuring use lang_of };
ghost { use Rattle.body.specs.Layouts as spec };
ghost { from Rattle.body.specs.Ranges use HasType, HasVariable };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Closure.Mentions use bound_of, parts_of, witness_of };
ghost { from RattleLemmas.Options use and_then as option_and_then };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_elem? as slice_get };

use super::layouts::is_this;
use super::shapes::agree;
use crate::ranged::typing;
use crate::{Ranged, Variable};
use types::{Head, In, Item, ItemKind, LangItem, Parameter, Part, Ty, View, parts_of, trait_in};

pub(super) fn meets_bounds(view: View<'_>, of: Ranged<'_>, witness: Ty, x: Variable) -> bool
    requires witness { HasType (read of) witness }
    requires x { HasVariable (read of) x }
    ensures {
        result ≡ spec.meets_bounds (seen view) (lang_of view) (read of) witness x
    }
{
    let table = of.table();
    match *table.children_at(of.declaration(x).ty) {
        [own, object, ..] => are_for(
            view,
            of,
            own,
            &typing::tables_in(view, of, witness),
            &table_bounds(view, of, table.children_at(object)),
        ),
        _ => true,
    }
}

fn table_bounds(view: View<'_>, of: Ranged<'_>, bounds: &[Ty]) -> Vec<Ty>
    requires { All (HasType (read of)) bounds.now }
    ensures value {
        result ≡ spec.table_bounds
          (seen view)
          (lang_of view)
          (read of)
          bounds.now
    }
    ensures has { All (HasType (read of)) result }
{
    let mut ordered = Vec::new();
    for &bound in bounds {
        let shown = trait_in(of.table(), bound);
        if let Some(trait_id) = shown
            && !view.is_marker_trait(shown)
        {
            if is_this(view.lang(LangItem::Drop), trait_id) {
                ordered.insert(0, bound);
            } else {
                ordered.push(bound);
            }
        }
    }
    ordered
}

fn are_for(view: View<'_>, of: Ranged<'_>, own: Ty, witnesses: &[Ty], bounds: &[Ty]) -> bool
    requires own { HasType (read of) own }
    requires witnesses { All (HasType (read of)) witnesses.now }
    requires bounds { All (HasType (read of)) bounds.now }
    ensures {
        result ≡ spec.are_for
          (seen view)
          (lang_of view)
          (read of)
          own witnesses.now bounds.now
    }
{
    for index in 0..witnesses.len().min(bounds.len()) {
        let wanted = with_self(view, of, own, of.table().children_at(bounds[index]));
        if !is_for(view, of, witnesses[index], &wanted) {
            return false;
        }
    }
    true
}

/// `Self`, and then the arguments that come before the bindings.
fn with_self(_view: View<'_>, of: Ranged<'_>, own: Ty, arguments: &[Ty]) -> Vec<Ty>
    requires own { HasType (read of) own }
    requires arguments { All (HasType (read of)) arguments.now }
    ensures value {
        result ≡ own
          ∷ spec.before_bindings
              (seen _view)
              (lang_of _view)
              (read of)
              arguments.now
    }
    ensures has { All (HasType (read of)) result }
{
    let mut all = vec![own];
    for &argument in arguments {
        if matches!(of.table().head_at(argument), Head::Binding(_)) {
            return all;
        }
        all.push(argument);
    }
    all
}

fn is_for(view: View<'_>, of: Ranged<'_>, witness: Ty, wanted: &[Ty]) -> bool
    requires witness { HasType (read of) witness }
    requires wanted { All (HasType (read of)) wanted.now }
    ensures {
        result ≡ spec.is_for
          (seen view)
          (lang_of view)
          (read of)
          witness wanted.now
    }
{
    let table = of.table();
    let given = table.children_at(witness);
    match table.head_at(witness) {
        Head::Parameter(index) => match asked_by(of, index as usize) {
            Some(bound) if table.has(bound) => {
                agree(table, table, &[], true, table.children_at(bound), wanted)
            }
            _ => true,
        },
        Head::BuiltIn(_) => agree(table, table, &[], true, given, wanted),
        Head::Impl(id) => {
            if let Some(item) = view.find(id)
                && let ItemKind::Impl(it) = item.kind()
            {
                return agree_in(view, of, item, given, it.implements(), wanted);
            }
            true
        }
        Head::Part(index) => {
            if let Some(whole) = given.first()
                && let Some(id) = In::new(view, table, of.generics()).shows(*whole)
                && let Some(item) = view.find(id)
            {
                return agree_in(view, of, item, &[], supertrait_at(item, index), wanted);
            }
            true
        }
        _ => true,
    }
}

/// A type that the item's table lacks has no arguments.
fn agree_in(
    _view: View<'_>,
    of: Ranged<'_>,
    item: &Item,
    arguments: &[Ty],
    bound: Option<Ty>,
    wanted: &[Ty],
) -> bool
    requires arguments { All (HasType (read of)) arguments.now }
    requires wanted { All (HasType (read of)) wanted.now }
    ensures {
        result ≡ spec.agree_in
          (seen _view)
          (lang_of _view)
          (read of)
          item.now arguments.now bound wanted.now
    }
{
    match bound {
        Some(bound) if item.table().has(bound) => agree(
            of.table(),
            item.table(),
            arguments,
            false,
            item.table().children_at(bound),
            wanted,
        ),
        _ => true,
    }
}

fn supertrait_at(item: &Item, index: u32) -> Option<Ty>
    ensures { result ≡ option_and_then witness_of (slice_get (parts_of item.now.kind) index) }
{
    match parts_of(item).get(index as usize)? {
        Part::Witness(bound) => Some(*bound),
        _ => None,
    }
}

fn asked_by(of: Ranged<'_>, parameter: usize) -> Option<Ty>
    ensures {
        result ≡ option_and_then bound_of (slice_get (read of).generics.parameters parameter)
    }
{
    match of.generics().parameters().get(parameter)? {
        Parameter::Witness(bound) => Some(*bound),
        _ => None,
    }
}

pub(super) fn are_asked_after(
    view: View<'_>,
    of: Ranged<'_>,
    hidden: Ty,
    index: u32,
    bounds: &[Ty],
) -> bool
    requires has { All (HasType (read of)) bounds.now }
    requires few { length bounds.now ≤ 4294967295 }
    ensures {
        result ≡ spec.are_asked_from
          (seen view)
          (lang_of view)
          (read of)
          hidden
          (index + 1)
          bounds.now
    }
{
    let mut parameter = index as usize;
    for &bound in bounds {
        parameter += 1;
        if !is_asked(view, of, hidden, parameter, bound) {
            return false;
        }
    }
    true
}

/// A type that the table lacks has no arguments.
fn is_asked(view: View<'_>, of: Ranged<'_>, hidden: Ty, parameter: usize, bound: Ty) -> bool
    requires { HasType (read of) bound }
    ensures {
        result ≡ spec.is_asked
          (seen view)
          (lang_of view)
          (read of)
          hidden parameter bound
    }
{
    let table = of.table();
    let Some(asked) = asked_by(of, parameter) else {
        return false;
    };
    if !table.has(asked) {
        return false;
    }
    let Some((own, arguments)) = table.children_at(asked).split_first() else {
        return false;
    };
    adds_self(view, of, table.head_at(asked), table.head_at(bound))
        && own.index() == hidden.index()
        && are_same(view, of, arguments, table.children_at(bound))
}

fn adds_self(_view: View<'_>, _of: Ranged<'_>, asked: Head, bound: Head) -> bool
    ensures {
        result ≡ spec.adds_self
          (seen _view)
          (lang_of _view)
          (read _of)
          asked bound
    }
{
    if let Head::Bound {
        has_self: true,
        binds,
        trait_id,
    } = asked
        && let Head::Bound {
            has_self: false,
            binds: its_binds,
            trait_id: its_trait,
        } = bound
    {
        return binds == its_binds && trait_id == its_trait;
    }
    false
}

fn are_same(_view: View<'_>, _of: Ranged<'_>, these: &[Ty], those: &[Ty]) -> bool
    ensures {
        result ≡ spec.are_same
          (seen _view)
          (lang_of _view)
          (read _of)
          these.now those.now
    }
{
    if these.len() != those.len() {
        return false;
    }
    for index in 0..these.len() {
        if these[index].index() != those[index].index() {
            return false;
        }
    }
    true
}
