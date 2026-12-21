// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's advice on a tactic that lacks its lemmas is to import them, which source can't do.

use crate::{Crate, Error};

#[never_panics]
pub fn explain(errors: Vec<Error>, source: &Crate<'_>) -> Vec<Error> {
    let (mut explained, mut told) = (Vec::new(), Vec::new());
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = &error
            && location.file() < source.file_count()
            && (message.contains("use Prim.Native.Nat.Arith")
                || message.contains("from Prim.Native.Nat.Arith"))
        {
            if !told.contains(location) {
                let advice =
                    "this tactic doesn't work in source; cite a lemma from specs/, or leave an impl's member out and prove it in proofs/Impls.antt";
                told.push(*location);
                explained.push(Error::NoRule(*location, String::from(advice)));
            }
        } else {
            explained.push(error);
        }
    }
    explained
}
