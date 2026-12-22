// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says what to write where a type, a claim or a `mod` line doesn't fit its place. Only antt can tell.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

use crate::Error;

#[never_panics]
pub fn explain(errors: Vec<Error>) -> Vec<Error> {
    let (mut explained, mut told) = (Vec::new(), Vec::new());
    for error in errors {
        if let Error::Antt(
            antt::Error::Rejected { location, message }
            | antt::Error::Undefined { location, message },
        ) = &error
            && let Some(advice) = reworded(message)
        {
            if !told.contains(location) {
                told.push(*location);
                explained.push(Error::NoRule(*location, advice));
            }
        } else {
            explained.push(error);
        }
    }
    explained
}

#[never_panics]
fn reworded(message: &str) -> Option<String> {
    if let Some((_, missing)) = message.split_once(".contracts` doesn't export `")
        && let Some((name, _)) = missing.split_once("-agrees`")
    {
        return Some(format!(
            "proofs can't yet recur through `{}`; recur through `Box`, `Vec`, `Rc`, `Arc`, `Option`, `Result`, a map, an array, a pair, or a type of this crate that holds its parameters only in those",
            name.replace("-", "::")
        ));
    }
    Some(String::from(advice_for(message)?))
}

#[never_panics]
fn advice_for(message: &str) -> Option<&'static str> {
    // It looks for an instance that the author can't give.
    if message.contains("of type `RattleGenerated.Logic.Members.Keeps ") {
        return Some(
            "each ghost member of an `unsafe trait` has to be a `Name`, a `Model` or a `Model → Model`; a `Model` can hold numbers",
        );
    }
    if message.contains("{Ghosts} of `DataAndLaws`") {
        return Some(
            "each ghost member of a bound on a trait's generic method has to be data or a law; give a predicate as a function to `Bool`, move the parameter to the trait, or write `final fn` if the method has a body that no impl replaces",
        );
    }
    if message.contains("Clones.IsKnown ") && message.contains("impl-Clone-for-") {
        return Some(
            "this clones a collection whose key has no `ghost exact`, or has `None` for it",
        );
    }
    if message.contains(" ⊔ 𝓁` and `𝓁` cannot be made equal")
        || message.contains("which does not fit in the record's `Type ")
    {
        return Some(
            "this is in a universe above the logic's level, so bound that level, as in `fn f<level l>() where l >= 1, logic l` for a claim in `Type 1`; no claim can be above `Type l`",
        );
    }
    // A clause may be in several definitions, and each of them says so.
    if message.contains("leaves a universe level open") {
        return Some(
            "the antt text here leaves a universe level open, so write it, as in `Unit {0}`",
        );
    }
    if message.contains(".crate.proofs.Invariants`: there is no such module")
        || message.contains(".crate.proofs.Impls`: there is no such module")
    {
        return Some(
            "`Invariants.antt` and `Impls.antt` are checked before the rest of proofs/, so they take no `mod` line; the first is imported as `Rattle.CRATE.crate.invariants`",
        );
    }
    None
}
