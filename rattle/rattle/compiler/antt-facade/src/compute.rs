// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the bytes that a definition computes to.

use antt_elab::items::Datum;
use antt_elab::items::KernelItems;

/// The definition has the type `Option (List ℕ)`. Gives `None` unless it computes to some bytes.
pub(crate) fn bytes_of(items: KernelItems<'_>, name: &str) -> Option<Vec<u8>> {
    let mut nodes = items.value(name).ok()?.into_iter();
    let Datum::Constructor { fields: 1, .. } = nodes.next()? else {
        return None;
    };

    let mut bytes = Vec::new();
    while let Datum::Constructor { fields: 2, .. } = nodes.next()? {
        bytes.push(next_byte(&mut nodes)?);
    }
    Some(bytes)
}

/// A number may be `suc`s around `zero` or a literal.
fn next_byte(nodes: &mut impl Iterator<Item = Datum>) -> Option<u8> {
    let mut added = 0u8;
    loop {
        match nodes.next()? {
            Datum::Constructor { fields: 1, .. } => added = added.checked_add(1)?,
            Datum::Constructor { fields: 0, .. } => return Some(added),
            Datum::Literal { bytes, .. } if bytes.len() <= 1 => {
                return added.checked_add(bytes.first().copied().unwrap_or(0));
            }
            _ => return None,
        }
    }
}
