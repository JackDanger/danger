// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lends a crate's MIR to the specializer.

use base::{ItemId, Name};
use mir_library::Bodies;
use pool::Pool;
use specializer::{Declared, Defined, Loan, Shelf};

pub fn of_one<'a>(bodies: &'a Bodies) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    shelf.extend(vec![lend(bodies)]);
    shelf
}

/// The crates below these, and the linked functions that none of them defines.
pub fn below<'a>(mut all: Vec<&'a Bodies>, below: &'a [Bodies]) -> Shelf<'a> {
    let mut loans = Vec::new();
    for bodies in below {
        loans.push(lend(bodies));
        all.push(bodies);
    }
    loans.push(lend_undefined(&all));

    let mut shelf = Shelf::new();
    shelf.extend(loans);
    shelf
}

/// The crates that are compiled together.
#[derive(Drop)]
pub struct Shelved<'a> {
    pub(crate) crates: &'a [Bodies],
    pub(crate) shelf: Shelf<'a>,
    /// The functions that another crate may define too, which the linker reports.
    pub(crate) linked: Vec<ItemId>,
}

impl<'a> Shelved<'a> {
    pub fn new(crates: &'a [Bodies], pool: &Pool) -> Self {
        let each: Vec<&'a Bodies> = crates.iter().collect();
        let (mut loans, mut linked) = (Vec::new(), Vec::new());
        for (loan, mut found) in pool.map(&each, |bodies| (lend(*bodies), linked_in(bodies))) {
            loans.push(loan);
            linked.append(&mut found);
        }

        let mut shelf = Shelf::new();
        shelf.extend(loans);
        Shelved {
            crates,
            shelf,
            linked,
        }
    }
}

fn linked_in(bodies: &Bodies) -> Vec<ItemId> {
    let mut linked = Vec::new();
    for function in bodies.functions() {
        if is_linked(&function.name) {
            linked.push(function.id);
        }
    }
    linked
}

pub(crate) fn is_linked(function: &Name) -> bool {
    let parts = function.as_str().rsplit_once("::");
    matches!(parts, Some((_, last)) if last.starts_with("extern-"))
}

fn lend<'a>(bodies: &'a Bodies) -> Loan<'a> {
    let mut loan = Loan::new();
    'functions: for function in bodies.functions() {
        loan.define(function.id, lent(function));
    }
    'declarations: for it in bodies.declarations() {
        loan.declare(
            it.id,
            Declared {
                name: &it.name,
                declaration: &it.declaration,
            },
        );
    }
    loan
}

fn lend_undefined<'a>(crates: &[&'a Bodies]) -> Loan<'a> {
    let mut loan = Loan::new();
    'crates: for &bodies in crates {
        'linked: for function in bodies.linked() {
            if !crates.iter().any(|it| defines(it, function.id)) {
                loan.define(function.id, lent(function));
            }
        }
    }
    loan
}

fn defines(bodies: &Bodies, id: ItemId) -> bool {
    bodies.functions().iter().any(|it| it.id == id)
}

fn lent<'a>(function: &'a mir_library::Defined) -> Defined<'a> {
    let body = match &function.source {
        Some(source) => Some(&source.function),
        None => None,
    };
    Defined {
        name: &function.name,
        header: function.header.as_ref(),
        body,
        hint: backend::hint_of(function),
        is_generic: is_generic(function),
    }
}

fn is_generic(function: &mir_library::Defined) -> bool {
    match function.signature() {
        Some(signature) => signature.get().generics.parameter_count > 0,
        None => false,
    }
}
