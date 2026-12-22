// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals that have a destructor. `library/access` has the lemmas that their proofs cite.

use crate::{Library, Plan};
use antt::Term;
use base::{ItemId, ItemPath};
use statements::{Binding, Error, Named, Terms};
use types::{Head, ItemRef, KindRef, LangItem, TypeRef};

/// A module of that crate's specs.
pub fn access_module(name: &str) -> ItemPath {
    statements::Library::Specs.path("access").child(name)
}

impl<'a> Plan<'a> {
    /// A function that names it is an accessor, and shows that a value may be dropped when its thread ends.
    pub fn is_destroy(&self, id: ItemId) -> bool {
        matches!(self.items().find(id), Some(item) if item.path().as_str() == "os::thread_local::destroy")
    }

    /// A function that names it is the accessor that lends a value.
    pub fn is_lend(&self, id: ItemId) -> bool {
        matches!(self.items().find(id), Some(item) if item.path().as_str() == "os::thread_local::lend")
    }

    /// For a thread local of type `ThreadLocal<T>`, that `T`.
    pub fn held_locally(&self, id: ItemId) -> Option<TypeRef<'a>> {
        if let KindRef::ThreadLocal(ty) = self.closed().find(id)?.kind()
            && ty.head() == Head::Named(self.items().lang(LangItem::Local)?)
        {
            return ty.only_child();
        }
        None
    }

    /// The logic's `ThreadLocalItem`.
    pub fn local_item(&self, id: ItemId, name: &str) -> Term {
        if self.has_default_item(id) {
            Library::Goals.cite(self.krate(), &format!("{name}-item"))
        } else {
            Library::Invariants.cite(self.krate(), name)
        }
    }

    /// The definition of a default one.
    pub fn define_item(&self, id: ItemId) -> Result<Option<Term>, Error> {
        match (self.closed().find(id), self.held_locally(id)) {
            (Some(item), Some(held)) => Ok(Some(default_item(item, held)?)),
            _ => Ok(None),
        }
    }
}

fn default_item<'a>(item: ItemRef<'a>, held: TypeRef<'a>) -> Result<Term, Error> {
    let mut terms = Terms::new(item)?;
    terms.binding = Binding::Record(0);
    terms.declarations = 1;

    let own = terms.scope.own();
    let held = terms.scope.evaluate(held, &own)?;
    let name = Term::project(terms.source(&held)?, "name");

    let exit = access_module("Exit");
    Ok(
        Named::new()
            .with("generics", statements::logic("no_generics"))
            .into_lets(
                Term::global(&exit, "a_local_of")
                    .apply(Term::lambda("D", name))
                    .apply(statements::stage_of(item.path())),
            ),
    )
}
