// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` and a `dyn` also have their traits' supertraits, which the header doesn't show. So
//! one of those never takes a name that another bound wants, as with `drafts::Naming`.

use crate::generics::Generics;
use crate::implicit::{Mention, subjects_of};
use crate::positions::texts_of;
use crate::{Error, Written};
use types::{Head, HeadRef, PartRef, TraitRef, TypeRef};

/// `result-Trait` has to mean one of a returned type's traits. The header may write a trait under another name,
/// so its text doesn't tell two of one name apart.
pub fn check_result_name(of: TraitRef<'_>, all: &[TraitRef<'_>]) -> Result<(), Error> {
    let (name, mut is_taken) = (of.item().name(), false);
    for other in all {
        if other.item().name() == name {
            if is_taken {
                return Err(Error::Namesakes);
            }
            is_taken = true;
        }
    }
    Ok(())
}

/// `dyn-Trait`, `dyn-Trait-2` and so on go in the header's order. So this refuses those names if a supertrait
/// comes before another bound that wants them.
pub fn check_dyn_names(written: Written<'_>) -> Result<(), Error> {
    let mentioned = mentioned_dyn_bounds(written);
    if mentioned.len() < 2 {
        return Ok(());
    }

    let (mut generics, mut unwritten) = (Generics::new(written.item, &[])?, Vec::new());
    let own = generics.own.clone();
    for &(bound, of) in &mentioned {
        let (name, value) = (of.item().name(), generics.values.evaluate(bound, &own)?);
        for (earlier, other) in &unwritten {
            if *earlier == name && !generics.values.is_same_type(other, &value) {
                return Err(Error::Namesakes);
            }
        }
        if !is_written_in_a_dyn(bound, of) {
            unwritten.push((name, value));
        }
    }
    Ok(())
}

fn mentioned_dyn_bounds<'a>(written: Written<'a>) -> Vec<(TypeRef<'a>, TraitRef<'a>)> {
    let (texts, mut found) = (texts_of(written), Vec::new());
    for &mention in &subjects_of(written.item) {
        if let Mention::Written(bound) = mention
            && let HeadRef::Bound { of, .. } = bound.head_ref()
            && any_contains(&texts, &format!("dyn-{}", of.item().name()))
        {
            found.push((bound, of));
        }
    }
    found
}

fn any_contains(texts: &[String], name: &str) -> bool {
    for text in texts {
        if text.as_str().contains(name) {
            return true;
        }
    }
    false
}

fn is_written_in_a_dyn(bound: TypeRef<'_>, of: TraitRef<'_>) -> bool {
    for ty in bound.item().types() {
        if matches!(ty.head(), Head::Dyn) {
            let (mut all, mut has_bound) = (Vec::new(), false);
            for child in ty.children() {
                has_bound = has_bound || child.get() == bound.get();
                if let HeadRef::Bound { of: other, .. } = child.head_ref() {
                    all.push(other);
                }
            }
            if has_bound && !is_a_supertrait(of, &all) {
                return true;
            }
        }
    }
    false
}

/// `all` has the supertraits of each of its traits.
fn is_a_supertrait(of: TraitRef<'_>, all: &[TraitRef<'_>]) -> bool {
    for other in all {
        for part in other.parts() {
            if let PartRef::Witness(bound) = part
                && matches!(bound.subject.head(), Head::Parameter(0))
                && bound.of.id() == of.id()
            {
                return true;
            }
        }
    }
    false
}
