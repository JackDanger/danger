// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A header's witnesses mustn't mix a named impl with another, any more than a body's.
//!
//! They are those that its types hold, and an impl's for its trait's bounds.

ghost { from Rattle.types.specs.Known use IsIn };
ghost { from Rattle.types.specs.Table use Has };

use crate::bounds::own_parameters;
use crate::families::solver_for_header;
use crate::{Error, Impls, Mixing};
use types::proved::Inference;
use types::{Head, Item, Items, Table, Ty};

/// `inference` is only scratch space.
pub(crate) fn check_unmixed(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    if !has_named_impl(items, item.table()) {
        return Ok(());
    }
    for index in 0..item.table().len() {
        if let Some(mixing) = mixing_at(items, impls, inference, item, Ty::from_index(index)) {
            return Err(Error::Mixed(mixing));
        }
    }
    Ok(())
}

fn has_named_impl(items: &Items, table: &Table) -> bool {
    for index in 0..table.len() {
        if let Head::Impl(id) = table.head_at(Ty::from_index(index))
            && matches!(items.find(id), Some(item) if item.is_named_impl())
        {
            return true;
        }
    }
    false
}

fn mixing_at(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    written: Ty,
) -> Option<Mixing>
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
{
    if !matches!(item.table().head_at(written), Head::Impl(_)) {
        return None;
    }
    let solver = solver_for_header(items, impls, inference, item)?;
    let (parameters, mut goals) = (own_parameters(inference, item), inference.take_goals());
    let witness = inference.instantiate(item.table(), written, parameters.as_slice(), &mut goals);
    if !solver.solve_fully(inference, goals) {
        return None;
    }
    solver.mixing_in_impl(inference, witness)
}
