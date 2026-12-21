// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers what needs no body.

use base::ItemId;
use known::admit_item;
use lower::{Context, Error, Scratch};
use mir::PackedFunction;
use types::{ItemKind, Tested};

/// The item, or one that it leads to, is ill formed.
#[derive(Clone, Copy)]
pub(crate) struct IllFormed;

/// `None` if the item has no header, or if it exceeds a limit or lacks an item, which is reported
/// where the function is lowered or called. One with a hidden type has none until that is revealed.
pub(crate) fn checked_header(
    tested: &mut Tested<'_>,
    id: ItemId,
    scratch: &mut Scratch,
) -> Result<Option<PackedFunction>, IllFormed> {
    let Some(item) = tested.items().find(id) else {
        return Ok(None);
    };
    if !matches!(item.kind(), ItemKind::Function(_) | ItemKind::Const(_))
        || tested.items().hides_in(item.table())
    {
        return Ok(None);
    }
    let mut marks = tested.marks();
    let declared = admit_item(tested, &mut marks, id).ok_or(IllFormed)?;
    match Context::header(declared, scratch) {
        Ok(header) => Ok(header),
        Err(Error::IncompleteImpl) => Err(IllFormed),
        Err(_) => Ok(None),
    }
}
