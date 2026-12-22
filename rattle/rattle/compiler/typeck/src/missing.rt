// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields or the variants that were left out, in a form that an error can hold.

use base::{ItemId, checked};
use types::{ItemKind, Items};

/// A message names this many, and counts the rest.
const SHOWN: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Missing {
    /// The struct or the enum.
    owner: ItemId,
    /// The variant that they are fields of, unless they are variants.
    variant: Option<u32>,
    first: [Option<u32>; SHOWN],
    others: u32,
}

impl Missing {
    pub fn variants(owner: ItemId, indices: &[u32]) -> Self {
        let mut first = [None; SHOWN];
        for position in 0..SHOWN {
            first[position] = indices.get(position).copied();
        }
        Missing {
            owner,
            variant: None,
            first,
            others: checked::to_u32(indices.len().saturating_sub(SHOWN)),
        }
    }

    pub(crate) fn fields(owner: ItemId, variant: u32, indices: &[u32]) -> Self {
        Missing {
            variant: Some(variant),
            ..Missing::variants(owner, indices)
        }
    }

    /// Such as "`x`, `y`, `z` and 2 more".
    pub fn words(self, items: &Items) -> String {
        let mut words = Vec::new();
        for position in 0..SHOWN {
            if let Some(index) = self.first[position]
                && let Some(name) = self.name(items, index as usize)
            {
                words.push(name);
            }
        }
        if self.others > 0 {
            words.push(format!("{} more", self.others));
        }

        let last = words.pop().unwrap_or(String::new());
        if words.is_empty() {
            last
        } else {
            format!("{} and {last}", words.join(", "))
        }
    }

    fn name(self, items: &Items, index: usize) -> Option<String> {
        let item = items.find(self.owner)?;
        let ItemKind::Type(definition) = item.kind() else {
            return None;
        };
        let variants = definition.variants();
        Some(match self.variant {
            Some(variant) =>
                format!("`{}`", variants.get(variant as usize)?.fields().get(index)?.name()),
            None => format!("`{}::{}`", item.name(), variants.get(index)?.name()),
        })
    }
}
