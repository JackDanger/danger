// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two antt modules that a crate's descriptions make.

use crate::claims::{Claim, Definition};
use crate::terms::signature_of;
use antt::{Module, Term};
use base::ItemPath;

/// It goes at `library`, and is exported.
pub fn module_of_definitions(krate: &str, definitions: Vec<Definition>) -> Module {
    let mut generated = module_for_clauses(krate);
    for Definition {
        location,
        name,
        ty,
        body,
        signature,
        ..
    } in definitions {
        generated.set_signature(signature);
        generated.define(&name, ty, body, Some(location));
    }
    generated
}

/// Each claim with a proof, which needn't be trusted.
pub fn module_of_claims(krate: &str, claims: Vec<(Claim<'_>, Term)>) -> Module {
    let mut generated = module_for_clauses(krate);
    generated.use_module(ItemPath::root("Rattle").child(krate).child("contracts"));

    for (claim, proof) in claims {
        let Claim {
            item,
            location,
            kind,
            statement,
        } = claim;
        generated.set_signature(signature_of(item));
        generated.define_opaque(
            &format!("{}-{}", kind.name(), item.id().to_bits()),
            statement,
            proof,
            Some(location),
        );
    }
    generated
}

/// Only the prelude is open, so nothing that an author exports can change how a clause is read.
pub fn module_for_clauses(krate: &str) -> Module {
    let mut generated = Module::new();
    generated.take_level();
    generated.take_instance(
        ItemPath::root("RattleGenerated").child("Prelude"),
        "ThisTarget",
    );
    generated.open(ItemPath::root("RattleGenerated").child("Prelude"));

    for library in ["types", "specs"] {
        generated.use_module(ItemPath::root("Rattle").child(krate).child(library));
    }
    generated
}
