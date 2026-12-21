// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the order of imports can matter.

use super::follow::has_bound;
use super::{Progress, binds};
use crate::names::{Names, Namespace, Target};
use base::ItemId;
use std::collections::HashSet;

/// Where a path starts with a crate's name that its module also has.
pub(super) fn contested_starts<'s>(
    names: &Names,
    imports: &[Progress<'_, 's>],
) -> Vec<(ItemId, &'s str)> {
    let (mut starts, mut latest) = (Vec::new(), None);
    for progress in imports {
        let import = progress.import;
        let start = (import.module, import.first_name());
        if latest == Some(start) {
            continue;
        }
        if is_contested(names, progress) {
            starts.push(start);
        }
        latest = (!binds(import, start.1)).then_some(start);
    }
    starts
}

/// Whether the modules had these names before the imports bound those from `earlier` on. Then it
/// doesn't matter which import went first in a round that makes no guess.
pub(super) fn were_declared(names: &Names, earlier: usize, starts: &[(ItemId, &str)]) -> bool {
    let mut imported = HashSet::new();
    for binding in names.added().iter().skip(earlier) {
        if binding.namespace == Namespace::Types {
            imported.insert(binding.parent.child(binding.name.as_str()));
        }
    }
    starts.iter().all(|&(module, first)| {
        names.get(module, first, Namespace::Types).is_some()
            && !imported.contains(&module.child(first))
    })
}

fn is_contested(names: &Names, progress: &Progress<'_, '_>) -> bool {
    let (import, types) = (progress.import, Namespace::Types);
    let (module, first) = (import.module, import.first_name());
    matches!(
        names.fallback(module, first, types),
        Some(Target::Module(_))
    ) && (!matches!(names.through_globs(module, first, types), Ok(None))
        || (names.get(module, first, types).is_some() && !has_bound(progress, first, types)))
}
