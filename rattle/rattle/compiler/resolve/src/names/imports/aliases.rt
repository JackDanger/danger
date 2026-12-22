// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names that an import can't give.

use super::Progress;
use crate::Error;
use crate::error::Outcome;
use crate::macros::is_built_in;
use crate::names::Target;
use types::{ItemKind, Items};

/// A built-in derive or macro never looks at imports. So an import can't give its name to a macro, or
/// to one of `core`'s traits.
pub(super) fn check_alias(items: &Items, progress: &Progress<'_, '_>) -> Outcome<()> {
    if let Some(alias) = progress.import.name
        && is_built_in(alias.as_str())
        && alias.as_str() != progress.import.last_name()
        && (progress.as_macro.is_some() || may_be_derivable(items, progress.as_type))
    {
        return Err((alias.span(), Error::DuplicateName));
    }
    Ok(())
}

fn may_be_derivable(items: &Items, target: Option<Target>) -> bool {
    let Some(Target::Item(id)) = target else {
        return false;
    };
    items.find(id).is_some_and(|it| matches!(it.kind(), ItemKind::Trait(_)) && it.krate() == "core")
}
