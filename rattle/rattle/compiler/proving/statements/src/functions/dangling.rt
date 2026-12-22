// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function asks no token for a type parameter that it or its impl marks `#[may_dangle]`, nor does the default
//! of a supplied method.

use crate::{Located, Summaries};
use base::{Name, checked};
use std::collections::BTreeMap;
use syntax::ItemKind;
use types::{KindRef, OwnerRef, Parameter};

pub(crate) fn note_marks(all: &[Located<'_>], summaries: &mut Summaries) {
    let mut of_impls = BTreeMap::new();
    for located in all {
        if let KindRef::Impl(_) = located.item.kind() {
            of_impls.insert(located.item.id(), marked_in(located.syntax));
        }
    }

    for located in all {
        let KindRef::Function(function) = located.item.kind() else {
            continue;
        };
        let mut marked = marked_in(located.syntax);
        if let OwnerRef::Impl(owner) = function.owner()
            && let Some(inherited) = of_impls.get(&owner.id())
        {
            marked.extend_from_slice(inherited);
        }

        // The default of a supplied method looks at no value.
        let ignores_all = matches!(function.owner(), OwnerRef::Trait(..)) && function.is_supplied();

        for (index, parameter) in located.item.generics().parameters().iter().enumerate() {
            if matches!(parameter, Parameter::Type(name) if ignores_all || marked.contains(name)) {
                summaries.insert_dangling(function.id(), checked::to_u32(index));
            }
        }
    }
}

fn marked_in(item: syntax::Item<'_>) -> Vec<Name> {
    let mut marked = Vec::new();
    let generics = match item.kind() {
        ItemKind::Function(it) => it.generics(),
        ItemKind::Impl(it) => it.generics(),
        _ => return marked,
    };

    for index in 0..generics.len() {
        let generic = generics.element(index);
        for position in 0..generic.attributes().len() {
            if generic.attributes().element(position).name().as_str() == "may_dangle" {
                marked.push(Name::new(generic.name().as_str()));
            }
        }
    }
    marked
}
