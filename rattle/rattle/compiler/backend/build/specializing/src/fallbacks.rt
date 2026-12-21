// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions that a build left less optimized than the rest.

use crate::backend::Flat;
use crate::share::Share;
use base::Name;
use codegen::{Named, Unit};
use fallback::{Cause, Fallback, Loss};
use mir::PackedFunction;
use specializer::{Library, causes};
use std::collections::{HashMap, HashSet};
use x64_backend::generic_callees;

/// `units` has what was compiled from MIR. Shared generic code is reported where other code calls
/// it.
pub(crate) fn of(
    units: &[Unit],
    share: &Share,
    library: &Library<'_, '_>,
    backends: &[Flat],
) -> Vec<Fallback> {
    let (changed, declined) = (changed_in(share), Flat::causes_of(backends));
    let mut all = Vec::new();
    'units: for unit in units {
        'functions: for named in unit.functions() {
            add_function(named, &changed, &declined, library, &mut all);
        }
    }
    all
}

fn changed_in(share: &Share) -> HashSet<u64> {
    let mut ids = HashSet::new();
    for version in share.versions() {
        ids.insert(version.shown().id().to_bits());
    }
    ids
}

fn add_function(
    named: &Named<PackedFunction>,
    changed: &HashSet<u64>,
    declined: &HashMap<u64, Cause>,
    library: &Library<'_, '_>,
    out: &mut Vec<Fallback>,
) {
    let (id, function) = (named.id().to_bits(), named.item().get());
    if function.generics.parameter_count > 0 {
        return;
    }
    if let Some(cause) = declined.get(&id) {
        add(named.name(), Loss::OnePass, *cause, out);
    }
    if !changed.contains(&id) {
        let cause = causes::unspecialized(&function);
        return add(named.name(), Loss::Unspecialized, cause, out);
    }
    for callee in generic_callees(&function) {
        if let Some(it) = library.function(callee) {
            let caller = named.name().clone();
            add(it.name, Loss::Shared { caller }, causes::NOT_COPIED, out);
        }
    }
}

fn add(function: &Name, loss: Loss, cause: Cause, out: &mut Vec<Fallback>) {
    out.push(Fallback {
        function: function.clone(),
        loss,
        cause,
    });
}
