// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls that a function lists but passes nowhere, as when it calls one's method directly.

use super::in_body;
use crate::shared::shared_call;
use base::ItemId;
use mir::{
    AllStatements, Function, FunctionRef, GenericArg, Generics, List, Rvalue, Statement, Term,
};
use std::collections::BTreeSet;
use types::Items;

/// Adds all else that it names to `found`.
pub fn split_idle_impls(
    items: &Items,
    function: Function<'_>,
    found: &mut Vec<ItemId>,
) -> Vec<ItemId> {
    let Function { generics, body, .. } = function;
    let (parameter_count, terms) = (generics.parameter_count, generics.terms.clone());

    let mut used = BTreeSet::new();
    used_by_terms(terms.clone(), &mut used);
    for statement in AllStatements::new(body.clone()) {
        used_by_statement(items, &generics, statement, &mut used);
    }

    let (mut index, mut idle) = (parameter_count, Vec::new());
    for term in terms {
        match term {
            Term::Impl(id, _) if !used.contains(&index) => idle.push(id),
            Term::Named(id, _) | Term::Impl(id, _) => found.push(id),
            _ => {}
        }
        index = index.saturating_add(1);
    }
    in_body(body, found);
    idle
}

fn used_by_terms<'a>(terms: List<'a, Term<'a>>, used: &mut BTreeSet<u32>) {
    for term in terms {
        if let Term::Part(witness, _) | Term::Apply(witness, _) = term {
            used.insert(witness);
        }
        if let Term::Named(_, all) | Term::Impl(_, all) | Term::Apply(_, all) = term {
            for argument in all {
                used.insert(argument);
            }
        }
    }
}

fn used_by_statement(
    items: &Items,
    generics: &Generics<'_>,
    statement: Statement<'_>,
    used: &mut BTreeSet<u32>,
) {
    match statement {
        Statement::Call(_, callee, _) | Statement::Assign(_, Rvalue::FunctionPointer(callee)) => {
            // A call of an inherited default needs only that method, though it goes through the table.
            if let FunctionRef::Method(witness, _, _, _) = &callee
                && shared_call(items, generics, &callee).is_none()
            {
                used_by_argument(*witness, used);
            }
            used_by_callee(callee, used)
        }
        Statement::ReadConstant(_, it, _, _)
        | Statement::Assign(_, Rvalue::SizeFrom(it) | Rvalue::AlignFrom(it)) => {
            used_by_argument(it, used)
        }
        Statement::Assign(_, Rvalue::IsSame(one, other)) => {
            used_by_argument(one, used);
            used_by_argument(other, used);
        }
        Statement::Assign(_, Rvalue::TablePointer(witness)) => {
            used.insert(witness);
        }
        Statement::WithWitness(_, _, terms, _, _) => used_by_terms(terms, used),
        _ => {}
    }
}

fn used_by_callee(callee: FunctionRef<'_>, used: &mut BTreeSet<u32>) {
    if let FunctionRef::Function(_, all) | FunctionRef::Method(_, _, _, all) = callee {
        for argument in all {
            used_by_argument(argument, used);
        }
    }
}

fn used_by_argument(argument: GenericArg, used: &mut BTreeSet<u32>) {
    if let GenericArg::Known(index) = argument {
        used.insert(index);
    }
}
