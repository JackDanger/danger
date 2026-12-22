// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Resolving the same sources again. No number in a header changes what a macro writes.

use super::rounds::{Rounds, Written};
use super::{Expanded, Expansion, Site, SiteKind, drop_optional};
use crate::Error;
use crate::resolver::Resolver;

/// What the macros wrote, the last time.
#[derive(Clone, Drop)]
pub struct Transcript {
    expansions: Vec<Expansion>,
    tries: Tries,
}

#[derive(Clone, Drop)]
pub(super) struct Tries {
    /// Whether each try to expand a site succeeded, in order.
    pub(super) succeeded: Vec<bool>,
    pub(super) with_lines: std::collections::HashSet<base::ItemId>,
    /// It has the names and the macros that the expansions looked up.
    pub(super) header_reads: base::KeyFilter,
}

impl Transcript {
    /// Both are from resolving with no error.
    pub fn of(rounds: &[Rounds], expansions: &[Expansion]) -> Option<Self> {
        Some(Transcript {
            expansions: expansions.to_vec(),
            tries: rounds.first()?.tries.get()?.clone(),
        })
    }
}

impl<'s> Resolver<'s> {
    /// The paths of these sites' macros were checked the last time, too.
    pub(super) fn repeat_round(
        &mut self,
        earlier: &Transcript,
        waiting: &mut Vec<Site<'s>>,
        expanded: &mut Expanded<'s>,
    ) -> Vec<Written> {
        let mut files = Vec::new();
        for site in std::mem::replace(waiting, Vec::new()) {
            let succeeds = earlier.tries.succeeded.get(expanded.succeeded.len()) == Some(&true);
            expanded.succeeded.push(succeeds);
            match earlier.expansions.get(expanded.expansions.len()) {
                Some(next) if succeeds => {
                    expanded.has_called |= !matches!(site.kind, SiteKind::Hoisted { .. });
                    files.push((next.id, site.module.clone(), next.file.clone()));
                    expanded.expansions.push(next.clone());
                    expanded.sites.push((site, Vec::new()));
                }
                _ => waiting.push(site),
            }
        }

        self.definitions.with_lines = earlier.tries.with_lines.clone();
        self.definitions.header_reads = earlier.tries.header_reads.clone();
        if files.is_empty() {
            drop_optional(waiting);
            if let Some(site) = waiting.first() {
                self.report(site.file, Err((site.item.span(), Error::Internal)));
            }
        }
        files
    }
}
