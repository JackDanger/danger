// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the crate defines of other crates' `extern "Rattle"` blocks.

use crate::Plan;
use antt::Term;
use base::ItemId;
use statements::{Binding, Library, Terms, logic, quote_bool};
use std::collections::BTreeMap;
use types::{Items, KindRef};

/// Each linked item, with the one that defines it.
pub(crate) fn find_all(items: &Items) -> BTreeMap<ItemId, ItemId> {
    let mut found = BTreeMap::new();
    for item in items.added() {
        if let Some(linked) = item.defines() {
            found.insert(linked, item.id());
        }
    }
    found
}

impl<'a> Plan<'a> {
    /// The item whose source has this one's code.
    pub fn written_as(&self, id: ItemId) -> ItemId {
        self.definitions.get(&id).copied().unwrap_or(id)
    }

    /// A linked type owns what the alias that defines it does.
    pub(crate) fn linked_ownership(&self, id: ItemId) -> Option<Term> {
        let owned = self.at_definition(id, "owned_as")?;
        Some(
            logic("ownership")
                .apply(quote::quote_id(id))
                .apply(Term::lambda("D", Term::lambda("_", owned))),
        )
    }

    /// Whether it is a linked type that another crate defines.
    pub(crate) fn is_defined_elsewhere(&self, id: ItemId) -> bool {
        matches!(self.items().find(id), Some(item) if item.is_linked_type()) && !self.is_own(id)
    }

    /// A linked type is `Send`, which the crate that defines it proves.
    pub(crate) fn linked_rule(&self, id: ItemId) -> Option<Term> {
        self.items().find(id).filter(|it| it.is_linked_type())?;
        Some(
            logic("listed_rule")
                .apply(quote::quote_id(id))
                .apply(quote_bool(false)),
        )
    }

    pub(crate) fn linked_rule_proof(&self, id: ItemId) -> Option<Term> {
        Some(Term::lambda("D", self.at_definition(id, "owned_anywhere")?))
    }

    /// An item of the declaring crate's specs, at the alias's type. Its one variable is the declarations.
    fn at_definition(&self, id: ItemId, spec: &str) -> Option<Term> {
        let alias = self.closed().find(*self.definitions.get(&id)?)?;
        let KindRef::Alias(ty) = alias.kind() else {
            return None;
        };
        let mut terms = Terms::new(alias).ok()?;
        terms.binding = Binding::Record(0);
        terms.declarations = 0;

        let own = terms.scope.own();
        let value = terms.scope.evaluate(ty, &own).ok()?;
        let name = Term::project(terms.source(&value).ok()?, "name");
        let specs = Library::Specs.path(self.items().find(id)?.krate());
        Some(Term::global(&specs, spec).apply(name))
    }
}
