// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which types have values that depend on a call's `ends`, though they may have no lifetime.
//!
//! Such a type's reader can't be hidden from other crates. No statement depends on this.

use crate::Summaries;
use crate::data::markers::is_its_fields;
use crate::data::{described_type, heads_in_fields};
use crate::stating::Located;
use crate::traits::ghost_members;
use base::ItemId;
use types::{DataRef, HeadRef, KindRef};

/// Those of a crate's types that say `reads_ends`, or that hold one which does.
pub(crate) fn find_readers(all: &[Located<'_>], summaries: &mut Summaries) -> Vec<ItemId> {
    let (mut found, mut has_grown) = (Vec::new(), true);
    while has_grown {
        has_grown = false;
        for located in all {
            if let Some(ty) = reader_in(*located, summaries)
                && !found.contains(&ty.id())
            {
                summaries.insert_reader_of_ends(ty.id());
                found.push(ty.id());
                has_grown = true;
            }
        }
    }
    found
}

fn reader_in<'a>(located: Located<'a>, summaries: &Summaries) -> Option<DataRef<'a>> {
    match located.item.kind() {
        KindRef::Impl(it) => {
            let ty = described_type(it)?;
            for member in &ghost_members(Some(located.syntax)) {
                if member.name == "reads_ends" {
                    return Some(ty);
                }
            }
        }
        KindRef::Type(ty) if is_its_fields(ty) => {
            for head in &heads_in_fields(ty) {
                if let HeadRef::Named(held) = head
                    && summaries.reads_ends(held.id())
                {
                    return Some(ty);
                }
            }
        }
        _ => {}
    }
    None
}
