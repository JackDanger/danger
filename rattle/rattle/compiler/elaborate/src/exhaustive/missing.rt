// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says which variants a `match` doesn't cover.

ghost { from Rattle.elaborate.specs.Internal.Trees use Agree, HasSplit };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends };
ghost { from RattleLemmas.Quantifiers use All };

use super::{Case, Split, has_empty_field, is_named, is_reference};
use crate::Error;
use crate::context::Context;
use typeck::{ClosedTree, Missing};
use types::Head;

/// `path` has the splits that lead to a value which no row matches.
#[cold]
pub(super) fn error_at(cx: &mut Context<'_>, tree: &ClosedTree<'_>, path: &[Split]) -> Error
    requires known { Agree cx.old.types tree.now × All (HasSplit cx.old.types tree.now) path.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let mut is_nested = false;
    for split in path {
        let has_parts = !is_reference(cx, split.ty);

        // A part that no row tests isn't at fault.
        if (!is_nested || is_tested(split))
            && let Some(missing) = unnamed_variants(cx, tree, split)
        {
            return Error::MissingVariants { missing, is_nested };
        }
        is_nested |= has_parts;
    }
    Error::NotExhaustive
}

fn is_tested(split: &Split) -> bool {
    split.rows.iter().any(|row| row.next.is_some())
}

fn unnamed_variants(cx: &mut Context<'_>, tree: &ClosedTree<'_>, split: &Split) -> Option<Missing>
    requires known { Agree cx.old.types tree.now × HasSplit cx.old.types tree.now split.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (Head::Named(id), count @ 2..) = (cx.types.head(split.ty), cx.variant_count(split.ty))
    else {
        return None;
    };

    let mut unnamed = Vec::new();
    for variant in 0..count {
        let case = Case::Variant(variant);
        if !is_named(cx, tree, &split.rows, case) && !has_empty_field(cx, split.ty, case) {
            unnamed.push(variant);
        }
    }
    if unnamed.is_empty() {
        None
    } else {
        Some(Missing::variants(id, &unnamed))
    }
}
