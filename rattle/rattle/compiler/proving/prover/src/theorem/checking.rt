// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Has antt check a crate's theorem, and words its refusals for the author.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::assembly::{Assembly, Code};
use super::claims::Claims;
use super::{notes, parametric, remove_missing, sizes};
use crate::constants::{cells, shapes};
use crate::contracts::owed::Debts;
use crate::generated::answers::Answers;
use crate::generated::{Debt, explain, explain_confined, generators_part};
use crate::headers::Headers;
use crate::hiding::Hiding;
use crate::select::Selected;
use crate::theorem::laws;
use crate::{Crate, Error, Interfaces, Prover, link};
use antt::{Interface, Project};
use base::Name;
use goals::{Declared, Plan};
use pool::Pool;
use statements::Law;

/// The interface of the check, and the machine code that the proofs are about.
pub(super) fn check_and_assemble(
    prover: &Prover,
    project: Project,
    source: &Crate<'_>,
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    headers: &Headers,
    hiding: &Hiding,
    laws: &[Law],
    debts: &[Debt],
    owed: &Debts,
    claims: &Claims,
    assembly: &Assembly,
    below: &Interfaces,
    answers: &mut Answers,
    is_trial: bool,
    pool: &Pool,
) -> Result<(Interface, Vec<Code>), Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let checked = match prover.check_on(project, pool) {
        Ok(it) => it,
        Err(errors) => {
            let errors = crate::contracts::tactics::explain(errors, source);
            let errors = crate::contracts::unkept::explain(errors);
            let errors = crate::target::explain(errors, source);
            let errors = crate::theorem::hidden_errors::explain_needless(errors, source);
            let errors = crate::theorem::hidden_errors::explain(errors, plan, hiding);
            let errors = answers.explain(owed.explain(assembly.explain(errors)));
            let mut errors = explain_all(errors, plan, selected, headers, hiding, laws, debts);
            answers.add_skeletons(&mut errors, plan, hiding);
            notes::add(&mut errors, source);
            return Err(claims.explain(errors));
        }
    };
    claims.check()?;
    if is_trial {
        return Ok((checked, Vec::new()));
    }

    let machine_code = assembly.assemble(prover, &checked, below)?;
    Ok((checked, machine_code))
}

#[never_panics]
fn explain_all(
    errors: Vec<Error>,
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    headers: &Headers,
    hiding: &Hiding,
    laws: &[Law],
    debts: &[Debt],
) -> Vec<Error> {
    // Every proof about such a type fails too.
    let misread = crate::theorem::hidden_errors::explain_ends(&errors, headers);
    if !misread.is_empty() {
        return misread;
    }

    let errors = crate::constants::scalars::explain(errors, headers);
    let errors = crate::contracts::names::explain(errors, headers.definitions.items());
    let errors = sizes::explain_missing(errors, plan, selected, headers, debts);
    let mut errors = explain_missing(errors, plan, selected, headers);
    explain_other_types(
        &mut errors,
        &link::described_statics(plan, selected),
        headers,
    );
    explain_other_types(&mut errors, &selected.thread_locals, headers);

    let mut asked = Vec::new();
    let errors = parametric::explain_missing(errors, plan, headers, hiding, &mut asked);
    let errors = explain(laws::explain_missing(errors, laws), debts);
    let errors = crate::generated::parametric::explain_uses(errors, plan, hiding, debts, asked);
    explain_confined(errors, plan)
}

#[never_panics]
fn explain_other_types(errors: &mut Vec<Error>, described: &[Declared], headers: &Headers) {
    for it in described {
        if let Some(location) = headers.locations.get(&it.id()).copied()
            && cells::remove_rejections(errors, generators_part(location))
        {
            let text =
                "Invariants.antt has to describe this at the type that is written here, which can't have ghost parameters";
            errors.push(Error::NoRule(location, String::from(text)));
        }
    }
}

/// Turns antt's reports of what a static, a thread local or a spec lacks into what its author has to write.
#[never_panics]
fn explain_missing(
    mut errors: Vec<Error>,
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    headers: &Headers,
) -> Vec<Error> {
    shapes::explain(&mut errors, plan, &selected.mir, headers);
    for it in &link::described_statics(plan, selected) {
        let name = it.name();
        let Some(location) = headers.locations.get(&it.id()).copied() else {
            continue;
        };

        if plan.has_cells(it.id()) {
            cells::explain(&mut errors, it, location);
        } else if remove_missing(&mut errors, "proofs", &format!("{name}-by_hand")) {
            errors.push(Error::Unsupported(location, Name::new(name), "a static's first value"));
        }
    }

    for it in &selected.thread_locals {
        let name = it.name();
        if let Some(location) = headers.locations.get(&it.id()).copied()
            && remove_missing(&mut errors, "invariants", name)
        {
            errors.push(Error::UndescribedThreadLocal(location, Name::new(name)));
        }
    }

    for it in &selected.functions {
        let written = plan.written_as(it.function.id());
        let name = format!("{}-spec-by_hand", it.function.name());
        if let Some(location) = headers.locations.get(&written).copied()
            && remove_missing(&mut errors, "proofs", &name)
        {
            let text =
                format!("this spec has more than triples; prove the rest as `{name}` in proofs/");
            errors.push(Error::NoRule(location, text));
        }
    }
    errors
}
