// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which functions the optimizing generator is offered: the library's, where they don't depend on
//! the program. No proof relies on the choice.

use base::{ItemId, Name};
use codegen::Unit;
use limits::{MAX_INLINED_FLOAT_STATEMENTS, MAX_INLINED_LIBRARY_STATEMENTS};
use mir::{Declaration, Function, PackedFunction, Preorder, Statement, Term, Ty};
use specializer::Hint;
use std::collections::HashSet;

const LIBRARY: [&str; 7] = ["core", "os", "access", "heap", "global", "alloc", "std"];

#[derive(Drop)]
pub(crate) struct Offers {
    functions: HashSet<u64>,
    /// The types and impls of the program's own crates, and the impls that order values.
    others: HashSet<u64>,
}

impl Offers {
    pub(crate) fn none() -> Offers {
        Offers {
            functions: HashSet::new(),
            others: HashSet::new(),
        }
    }

    pub(crate) fn of_library(crates: &[Unit]) -> Offers {
        let mut offers = Offers::none();
        'units: for unit in crates {
            'functions: for it in unit.functions() {
                if is_of_library(it.name()) {
                    offers.functions.insert(it.id().to_bits());
                }
            }
            'declarations: for it in unit.declarations() {
                let is_own = it.name().as_str().contains("::") && !is_of_library(it.name());
                if is_own || orders(it.item().get()) {
                    offers.others.insert(it.id().to_bits());
                }
            }
        }
        offers
    }

    /// An instance has a description, which names its arguments.
    pub(crate) fn has(&self, origin: ItemId, description: Option<&PackedFunction>) -> bool {
        if !self.functions.contains(&origin.to_bits()) {
            return false;
        }
        let Some(call) = description else {
            return true;
        };
        for term in call.get().generics.terms {
            if let Term::Named(id, _) | Term::Impl(id, _) = term
                && self.others.contains(&id.to_bits())
            {
                return false;
            }
        }
        true
    }

    /// A later hint replaces an earlier one.
    pub(crate) fn add_hints(&self, crates: &[Unit], hints: &mut Vec<(ItemId, Hint)>) {
        let mut marked = HashSet::new();
        'hints: for &(id, hint) in hints.as_slice() {
            if hint != Hint::Unmarked {
                marked.insert(id.to_bits());
            }
        }
        'units: for unit in crates {
            'functions: for it in unit.functions() {
                let id = it.id().to_bits();
                if self.functions.contains(&id) && !marked.contains(&id) && stays(it.item().get()) {
                    hints.push((it.id(), Hint::Never));
                }
            }
        }
    }
}

pub fn is_of_library(name: &Name) -> bool {
    match name.as_str().split_once("::") {
        Some((first, _)) => LIBRARY.contains(&first),
        None => false,
    }
}

/// The quick generator branches on a comparison at once. The other leaves that to the MIR optimizer,
/// which the specializer's instances don't pass through.
fn orders(declaration: Declaration<'_>) -> bool {
    let Declaration::Impl(it) = declaration else {
        return false;
    };
    let module = ItemId::root("core").child("cmp");
    it.trait_id == module.child("Ord") || it.trait_id == module.child("PartialOrd")
}

fn has_floats(function: &Function<'_>) -> bool {
    let mut types = function
        .parameters
        .clone()
        .chain(function.variables.clone());
    types.any(|ty| matches!(ty, Ty::Float(_)))
}

/// Whether a plain function stays a call, so that it gets the better code.
fn stays(function: Function<'_>) -> bool {
    if function.generics.parameter_count > 0 {
        return false;
    }
    let most = if has_floats(&function) {
        MAX_INLINED_FLOAT_STATEMENTS
    } else {
        MAX_INLINED_LIBRARY_STATEMENTS
    };
    let (mut walk, mut count) = (Preorder::new(function.body, ()), 0usize);
    while let Some((statement, ())) = walk.next() {
        count = count.saturating_add(1);
        if count > most || matches!(statement, Statement::Loop(_)) {
            return true;
        }
        if let Statement::WithStorage(..)
        | Statement::Cond(..)
        | Statement::Switch(..)
        | Statement::Block(_) = statement
        {
            walk.enter(&statement, ());
        }
    }
    false
}
