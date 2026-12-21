// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the signatures that a piece's code will assume. A mistake here only makes a later step fail.

use crate::convention::Callee;
use crate::unit::find;
use crate::{BuildError, Declarations, Header, Named, Unit, without_body};
use base::ItemId;
use layout::Missing;

/// What a unit may know of its own crate and of the crate's dependencies.
pub trait Neighbors {
    /// Every declaration that the unit may lay out, its own included.
    fn declarations(&self) -> &Declarations;

    /// The generic functions that this unit calls directly.
    fn callees(&self, unit: &Unit) -> &[ItemId];

    fn header(&self, id: ItemId) -> Option<&Header>;
}

/// The headers of the callees that only the unit knows, such as closures.
#[never_panics]
pub(crate) fn own_headers<N: Neighbors>(
    unit: &Unit,
    ids: &[ItemId],
    declarations: &Declarations,
    neighbors: &N,
) -> Result<Vec<Header>, BuildError> {
    let mut headers = Vec::new();
    for &id in ids {
        if neighbors.header(id).is_none() {
            headers.push(own_header(unit, id, declarations)?);
        }
    }
    Ok(headers)
}

#[never_panics]
fn own_header(unit: &Unit, id: ItemId, declarations: &Declarations) -> Result<Header, BuildError> {
    let Some(own) = find(unit.functions(), id) else {
        return Err(BuildError::Missing(id));
    };

    let function = Named::new(id, own.name().clone(), without_body(own.item()));
    let mut items = declarations;
    match Header::new(function, &mut items) {
        Ok(header) => Ok(header),
        Err(Missing(missing)) => Err(BuildError::Missing(missing)),
    }
}

#[never_panics]
pub(crate) fn all_callees<'a, N: Neighbors>(
    ids: &[ItemId],
    own: &'a [Header],
    neighbors: &'a N,
) -> Vec<Callee<'a>> {
    let mut callees = Vec::with_capacity(ids.len());
    for &id in ids {
        if let Some(header) = neighbors.header(id) {
            callees.push(header.as_callee());
        }
    }
    for header in own {
        callees.push(header.as_callee());
    }
    callees
}
