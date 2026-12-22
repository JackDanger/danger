// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Once every name is bound, each macro's path has to mean what it did when its call was expanded.

use super::finder::Finder;
use super::{Expansion, Found, Site, SiteKind};
use crate::Definitions;
use crate::collect::FileId;
use crate::collect::blocks::covers;
use crate::names::{Names, Namespace};
use base::{ItemId, Span};
use std::collections::HashMap;

/// For each site's index, the blocks with items that it led to, and where they are in its own file. One
/// that a call wrote is at that call. `first` is the number of the first site's expansion.
pub(super) fn blocks_by_site(
    blocks: &[(ItemId, usize, Span)],
    first: usize,
    sites: &[(Site<'_>, Vec<Found>)],
    expansions: &[Expansion],
) -> HashMap<usize, Vec<(ItemId, Span)>> {
    let mut by_site: HashMap<usize, Vec<(ItemId, Span)>> = HashMap::new();
    for &(block, innermost, written) in blocks {
        let (mut file, mut span) = (innermost, written);
        while let Some(index) = file.checked_sub(first)
            && let (Some((site, _)), Some(expansion)) = (sites.get(index), expansions.get(index))
            && !matches!(site.kind, SiteKind::Hoisted { .. })
        {
            (file, span) = (site.file.index, expansion.place(span));
            let mut list = by_site.remove(&index).unwrap_or(Vec::new());
            list.push((block, span));
            by_site.insert(index, list);
        }
    }
    by_site
}

/// A block's imports weren't resolved while the calls in it, or those that wrote it, were expanded.
pub(super) fn first_mistaken(
    definitions: &Definitions,
    mut by_site: HashMap<usize, Vec<(ItemId, Span)>>,
    sites: &[(Site<'_>, Vec<Found>)],
) -> Option<(FileId, Span)> {
    for index in 0..sites.len() {
        let ((site, all), blocks) = (&sites[index], by_site.remove(&index).unwrap_or(Vec::new()));
        for found in all {
            if !is_right(definitions, site, &blocks, found) {
                return Some((site.file, site.item.span()));
            }
        }
    }
    None
}

/// The path has to lead to the same macro from the block around its call, and from each block that the
/// call wrote and that has the path's first name.
fn is_right(
    definitions: &Definitions,
    site: &Site<'_>,
    blocks: &[(ItemId, Span)],
    found: &Found,
) -> bool {
    let (mut around, mut latest) = (site.module.id(), 0);
    for &(block, span) in blocks {
        if span.start() == found.call {
            if has_first(definitions.names(), block, found)
                && !leads_there(definitions, site, block, found)
            {
                return false;
            }
        } else if covers(span, found.call) && span.start() >= latest {
            (around, latest) = (block, span.start());
        }
    }
    leads_there(definitions, site, around, found)
}

fn leads_there(definitions: &Definitions, site: &Site<'_>, module: ItemId, found: &Found) -> bool {
    Finder::new(definitions, module, Some(site.place()), &[], &[]).follow(&found.path)
        == Ok(found.id)
}

fn has_first(names: &Names, block: ItemId, found: &Found) -> bool {
    let Some((first, _)) = found.path.first() else {
        return false;
    };
    let namespace = if found.path.len() == 1 {
        Namespace::Macros
    } else {
        Namespace::Types
    };
    !matches!(names.member(block, first.as_str(), namespace), Ok(None))
}
