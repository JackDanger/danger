// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct of one integer with an `impl Owns` can be in a constant if its crate's `specs/` export `X-integers`.
//! `logic/generated/src/Statics/Integers.antt` has what it then owns.

use super::scalars::{named_in_specs, words_in};
use crate::Contracts;
use antt::File;
use base::ItemId;
use resolve::Definitions;
use statements::{Summaries, part_name};
use types::{ItemKind, ProofView};

/// A theorem step that is given its crate's contracts lacks `specs`, so it goes by those.
#[never_panics]
pub fn find(
    definitions: &Definitions,
    specs: &[File],
    known: &[Contracts],
    summaries: &mut Summaries,
) {
    let (words, exported) = (words_in(specs), named_in_specs(known));
    for item in definitions.items().all() {
        if matches!(item.kind(), ItemKind::Type(it) if it.proof_view() == ProofView::Custom) {
            let name = part_name(item.path(), "integers");
            if exported.contains(&ItemId::root(item.krate()).child(&name))
                || item.krate() == definitions.krate() && words.contains(&name)
            {
                summaries.insert_one_integer(item.id());
            }
        }
    }
}
