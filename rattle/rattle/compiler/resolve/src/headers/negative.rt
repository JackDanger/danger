// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A negative impl withholds its trait from every instance of a type, so it can't have a condition.

ghost { from Rattle.types.specs.Ranges use Grows, HasAll };
ghost { from Rattle.types.specs.Table use Has };

use crate::scope::identity;
use crate::terms::{Arguments, are_same, trait_of};
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, LangItem, Lifetime, Parameter, Ty};

/// Whether the impl is for every instance of the type `of`, with no bound but that type's own.
pub(crate) fn is_unconditional(items: &Items, header: &Item, of: &Item) -> bool {
    let ItemKind::Impl(it) = header.kind() else {
        return false;
    };
    let (table, generics) = (header.own_table(), header.generics());

    let mut types = Inference::new();
    let own = identity(
        &mut types,
        generics.lifetimes().len(),
        generics.levels().len(),
        generics.parameters().len(),
    );
    let self_ty = own.apply(&mut types, table, it.self_ty());
    let arguments = Arguments::of(&types, self_ty);
    let heads = heads_of(&types, arguments.terms.as_slice());
    if !generics.outlives().is_empty()
        || !are_general_lifetimes(arguments.lifetimes.as_slice())
        || !are_general_types(&heads, of.generics().parameters())
    {
        return false;
    }

    for parameter in generics.parameters() {
        if let Parameter::Witness(written) = parameter {
            let bound = own.apply(&mut types, table, *written);
            if !is_implicit(items, types.head(bound))
                && !is_declared(&mut types, of, &arguments, bound)
            {
                return false;
            }
        }
    }
    true
}

fn heads_of(types: &Inference, terms: &[Ty]) -> Vec<Head>
    requires { HasAll types.now.table terms.now }
{
    let mut heads = Vec::new();
    for &term in terms {
        heads.push(types.head(term));
    }
    heads
}

fn are_general_lifetimes(lifetimes: &[Lifetime]) -> bool {
    for index in 0..lifetimes.len() {
        if lifetimes[index] == Lifetime::Static || lifetimes[..index].contains(&lifetimes[index]) {
            return false;
        }
    }
    true
}

/// Whether each argument but the witnesses is a parameter, and no two are the same.
fn are_general_types(heads: &[Head], declared: &[Parameter]) -> bool {
    for index in 0..heads.len() {
        let is_general = matches!(heads[index], Head::Parameter(_))
            && !heads[..index].contains(&heads[index]);
        if !is_general && !matches!(declared.get(index), Some(Parameter::Witness(_))) {
            return false;
        }
    }
    true
}

/// A dialect can give every impl these bounds.
fn is_implicit(items: &Items, bound: Head) -> bool {
    let id = trait_of(bound);
    id == items.lang(LangItem::Drop) || id == items.lang(LangItem::Unconditional)
}

fn is_declared(types: &mut Inference, of: &Item, arguments: &Arguments, bound: Ty) -> bool
    requires arguments { HasAll types.old.table arguments.now.terms }
    requires bound { Has types.old.table bound }
    ensures { Grows types.old.table types.new.table }
{
    let ItemKind::Type(definition) = of.kind() else {
        return false;
    };
    let table = of.own_table();
    for parameter in of.generics().parameters() {
        if let Parameter::Witness(written) = parameter {
            let declared = arguments.apply(types, table, *written);
            if are_same(types, declared, bound) {
                return true;
            }
        }
    }
    for &written in definition.bounds() {
        let declared = arguments.apply(types, table, written);
        if are_same(types, declared, bound) {
            return true;
        }
    }
    false
}
