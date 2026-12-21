// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NAME-value` is what the compiler computed for a constant or a static. Only proofs can name it.

use crate::names::{Library, Named, logic};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Summaries};
use antt::Term;
use types::{Item, ItemRef, TypeRef};

/// Its statement may take nothing that the value's type depends on.
pub fn can_state_value(item: ItemRef<'_>) -> bool {
    let Ok(terms) = Terms::new(item) else {
        return false;
    };
    terms.scope.slots().is_empty()
}

pub fn state_value(
    ty: TypeRef<'_>,
    model: Term,
    summaries: &Summaries,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (item, mut terms) = (ty.item(), Terms::new(ty.item())?);
    let own = terms.scope.own();
    let ty = terms.scope.evaluate(ty, &own)?;
    let value_type = terms.value_type(&ty)?;

    // The declarations are variable 0.
    terms.bind(Selection::All, 1)?;
    let source = Term::lambda("this-declarations", terms.source(&ty)?);

    Written::unwritten(summaries, item).define(
        stated,
        Library::PrivateContracts,
        "value",
        Named::new(),
        value_type,
        logic("constant_value").apply(source).apply(model),
    );
    Ok(())
}

pub fn cite_value(item: &Item) -> Term {
    Library::PrivateContracts.cite(item.path(), "value")
}
