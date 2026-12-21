// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instances that a descriptor may lead to, each with a description of its callee.

ghost { from Rattle.backend.specs.Internal use ids_of };
ghost { from Rattle.rewrite.specs.Internal.Applied use all_exposed };

use base::ItemId;
use codegen::{Named, Unit, Usable};
use limits::CompilationConfig;
use mir::PackedFunction;
use rewrite::Rewrite;
use std::collections::HashSet;
use std::sync::Arc;

pub(crate) fn all(rewrites: &[Rewrite]) -> Vec<Named<PackedFunction>>
    ensures { result ≡ all_exposed rewrites.now }
{
    let mut found = Vec::new();
    for run in rewrites {
        let mut more = cloned(run.exposed());
        found.append(&mut more);
    }
    found
}

fn cloned(exposed: &[Named<PackedFunction>]) -> Vec<Named<PackedFunction>>
    ensures { result ≡ exposed.now }
{
    let mut all = Vec::with_capacity(exposed.len());
    for it in exposed {
        all.push(Named::new(it.id(), it.name().clone(), it.item().clone()));
    }
    all
}

pub(crate) fn ids(exposed: &[Named<PackedFunction>]) -> Vec<ItemId>
    ensures { result ≡ ids_of exposed.now }
{
    let mut found = Vec::with_capacity(exposed.len());
    for it in exposed {
        found.push(it.id());
    }
    found
}

/// Those whose code is among the parts.
pub(crate) fn usable(
    copies: &[Named<PackedFunction>],
    parts: &[Arc<Unit>],
    limits: CompilationConfig,
) -> Usable {
    let mut ids = HashSet::new();
    'parts: for part in parts {
        'functions: for it in part.functions() {
            ids.insert(it.id().to_bits());
        }
    }
    let mut present = Vec::new();
    'copies: for it in copies {
        if ids.contains(&it.id().to_bits()) {
            present.push(it);
        }
    }
    Usable::new(&present, limits)
}
