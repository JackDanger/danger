// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ghost members that an impl has from `specs/Impls.antt` or `proofs/Impls.antt`.

use crate::terms::{generated, name_of};
use crate::traits::at_own_variables;
use crate::{Error, Written};
use antt::Term;
use base::Name;

/// `specs/Impls.antt` gives it, or else a proof does, through a definition that the prover makes opaque.
pub fn owed_member(written: Written<'_>, name: &str) -> Result<Term, Error> {
    let specified = generated(written.item, &["crate", "impls"], name);
    let sealed = generated(written.item, &["contracts"], &format!("{name}-in-proofs"));
    Ok(Term::OrElse(
        Box::new(at_own_variables(written, specified)?),
        Box::new(Term::project(at_own_variables(written, sealed)?, "it")),
    ))
}

/// Those of an impl's members that `specs/Impls.antt` gives.
pub fn specified_members(written: Written<'_>) -> Vec<Name> {
    let (prefix, mut members) = (format!("{}-", name_of(written.item.get())), Vec::new());
    for name in written.specified.iter() {
        if let Some(member) = name.as_str().strip_prefix(prefix.as_str())
            && !member.contains("-")
        {
            members.push(Name::new(member));
        }
    }
    members
}
