// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists functions' proofs. A crate's go in batches, since antt allows a definition only so many steps.

use super::{at_all_picked, at_each_setting, crate_proofs, ranked_proofs, stubs};
use crate::instances::{Own, as_linked};
use crate::select::Selected;
use crate::verdict::staged::list_type;
use antt::{Module, Term};
use base::ItemPath;
use goals::{Instance, Library, Opaque, Plan, linking};
use quote::quote_index;
use statements::list;

const PROOFS_IN_A_BATCH: usize = 128;

/// What every proof in a crate's theorem is under.
#[derive(Clone, Copy)]
pub struct Batches<'p> {
    pub library: &'p ItemPath,
    /// The crate's own opaque types, and those that it imports.
    pub opaque: &'p [Opaque],
    pub imported: &'p [Opaque],
}

impl Batches<'_> {
    /// A list of these `RankedFunction`s. Each full batch is a definition, so antt checks them side by side.
    #[never_panics]
    fn list(
        self,
        plan: &Plan<'_>,
        name: &str,
        mut proofs: Vec<Term>,
        generated: &mut Module,
    ) -> Term {
        let (mut batch, mut later, mut count) = (Vec::new(), quote::nil(), 0usize);
        while let Some(proof) = proofs.pop() {
            batch.push(proof);
            count = count.saturating_add(1);
            if count % PROOFS_IN_A_BATCH == 0 {
                let full = onto(&mut batch, quote::nil());
                let full = self.define(plan, &format!("last-{count}-{name}"), full, generated);
                later = quote::cite("std", "List", "◌++◌").apply(full).apply(later);
            }
        }
        onto(&mut batch, later)
    }

    #[never_panics]
    fn define(self, plan: &Plan<'_>, name: &str, batch: Term, generated: &mut Module) -> Term {
        let ty = plan.for_any(self.imported, list_type(linking("RankedFunction")));
        let body = at_all_picked(plan, self.library, self.opaque, batch);
        generated.define(name, ty, body, None);
        Term::global(self.library, name)
    }
}

/// It takes them all, and the last comes first.
#[never_panics]
fn onto(backward: &mut Vec<Term>, mut list: Term) -> Term {
    for it in std::mem::replace(backward, Vec::new()) {
        list = quote::cons(it, list);
    }
    list
}

/// Defines `proofs`, which has those of a whole crate.
#[never_panics]
pub fn define_proofs(
    plan: &Plan<'_>,
    batches: Batches<'_>,
    selected: &Selected<'_, '_>,
    instances: &Own,
    generated: &mut Module,
) {
    let (library, depth) = (batches.library, batches.opaque.len());
    let (first, more, height) = ranked_functions(plan, selected, instances, depth);
    let functions = batches.list(plan, "functions", first, generated);
    let more_specs = batches.list(plan, "more_specs", more, generated);
    let ranked = (functions, more_specs, height);
    let all = crate_proofs(plan, library, selected, instances, depth, ranked);
    generated.define(
        "proofs",
        plan.for_any(batches.imported, linking("CrateProofs")),
        at_all_picked(plan, library, batches.opaque, all),
        None,
    );
}

/// The logic's `CrateProofs` for a few items.
#[never_panics]
pub fn proofs(
    plan: &Plan<'_>,
    library: &ItemPath,
    selected: &Selected<'_, '_>,
    instances: &Own,
    depth: usize,
) -> Term {
    let (first, more, height) = ranked_functions(plan, selected, instances, depth);
    let ranked = (list(first), list(more), height);
    crate_proofs(plan, library, selected, instances, depth, ranked)
}

/// Each function's first `RankedFunction`, all the others, and a number above every rank.
#[never_panics]
fn ranked_functions(
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    instances: &Own,
    depth: usize,
) -> (Vec<Term>, Vec<Term>, u32) {
    let (mut first_specs, mut more_specs, mut height) = (Vec::new(), Vec::new(), 0u32);

    for it in &selected.functions {
        let (function, id) = (it.function, it.function.id());
        height = height.max(function.rank().saturating_add(1));

        let mut all = if stubs::has_stub(plan.items(), &selected.mir, id) {
            let proof = at_each_setting(function.cite(Library::Stubs, ""), depth);
            vec![stubs::ranked(it).apply(proof)]
        } else if plan.level_count(id) > 0 {
            instances.proofs(id)
        } else {
            ranked_proofs(plan, it, depth)
                .into_iter()
                .map(|proof| as_linked(proof, function.asked(), Instance::LOGIC))
                .collect()
        };
        more_specs.append(&mut all.split_off(all.len().min(1)));
        first_specs.append(&mut all);
    }
    for (function, method) in &selected.pointer_methods {
        height = height.max(function.rank().saturating_add(1));
        first_specs.push(
            linking("ranked")
                .apply(quote_index(function.rank()))
                .apply(function.cite(Library::Gathered, "uses"))
                .apply(function.cite(Library::Src, ""))
                .apply(method.claim())
                .apply(at_each_setting(function.cite(Library::Gathered, ""), depth)),
        );
    }
    (first_specs, more_specs, height)
}
