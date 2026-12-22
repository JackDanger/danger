// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets a theorem step check its crate's contracts too, which saves loading the crates below it twice.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::owed::{Debts, Written};
use super::{Contracts, define_declarations, header_declarations, shown_of};
use crate::Error;
use crate::constants::scalars;
use crate::headers::Headers;
use crate::headers::validating::Validation;
use crate::hiding::{Hiding, Private};
use antt::{File, Module, Project};
use base::{IdVec, Name};
use codegen::Unit;
use pool::Pool;
use statements::{Library, Stated};
use std::mem::replace;

/// The libraries that the contracts step would have checked.
#[derive(Drop)]
pub struct Unchecked {
    mir: Module,
    values: Module,
    written: Written,
    contracts: Module,
    descriptions: Module,
}

impl Unchecked {
    /// The crate's own contracts join `known`, unless they are there and up to date.
    pub fn unless_known(
        krate: &str,
        headers: &Headers,
        private: &Private,
        whole: &Unit,
        specs: Vec<File>,
        stated: &mut Stated,
        validation: &mut Validation,
        known: &mut Vec<Contracts>,
        pool: &Pool,
    ) -> Result<(Option<Unchecked>, Debts), Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        if !known.iter().any(|it| it.krate() == krate) {
            let (libraries, own, owed) = Self::take(
                headers, private, whole, specs, stated, validation,
            )?;
            known.push(own);
            return Ok((Some(libraries), owed));
        }
        for it in known.as_slice() {
            if it.krate() == krate {
                scalars::state_for_specs(it.in_specs(), headers, &mut stated.values);
            }
        }
        if !known.iter().any(
            |it|
                panics_only_if { AnttMayPanic }
            { it.are_of(krate, stated, validation, pool) && headers.valued.are_shown_in(it) },
        ) {
            return Err(vec![Error::StaleContracts]);
        }

        // Nothing reads them again, and antt needs the memory.
        parallel::drop_all(pool, stated.values.take_definitions());
        parallel::drop_all(pool, stated.contracts.take_definitions());
        parallel::drop_all(pool, validation.descriptions.take_definitions());
        Ok((None, Debts::none()))
    }

    /// Also returns as much of the crate's `Contracts` as its own theorem reads.
    fn take(
        headers: &Headers,
        private: &Private,
        whole: &Unit,
        specs: Vec<File>,
        stated: &mut Stated,
        validation: &mut Validation,
    ) -> Result<(Unchecked, Contracts, Debts), Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        let declared = header_declarations(headers, whole, &[])?;
        let declarations = shown_of(&declared, headers, &private.types, &[]);

        let in_specs = scalars::named_in(&specs, headers);
        scalars::state_for_specs(&in_specs, headers, &mut stated.values);
        let written = Written::new(specs);
        let owed = replace(&mut stated.owed, Vec::new());
        let debts = Debts::new(owed, &written)?;

        let unchecked = Unchecked {
            mir: define_declarations(&declarations),
            values: replace(&mut stated.values, Module::new()),
            written,
            contracts: replace(&mut stated.contracts, Module::new()),
            descriptions: replace(&mut validation.descriptions, Module::new()),
        };
        let own = Contracts {
            krate: Name::new(headers.definitions.krate()),
            fingerprints: IdVec::new(),
            declarations,
            summaries: IdVec::new(),
            unstated: IdVec::new(),
            hidden_types: IdVec::new(),
            hidden_parts: IdVec::from_vec(private.parts.clone()),
            taking: IdVec::new(),
            definitions: IdVec::new(),
            passers: IdVec::new(),
            kinds: validation.kinds.clone(),
            private_fields: IdVec::new(),
            unvarying: IdVec::new(),
            rules: IdVec::new(),
            in_specs: IdVec::from_vec(in_specs),
            returned: IdVec::new(),
            for_tests: IdVec::new(),
            claimed: IdVec::new(),
            specified: IdVec::new(),
        };
        Ok((unchecked, own, debts))
    }

    /// `hiding` must not have revealed the crate yet.
    pub fn add_to(self, project: &mut Project, hiding: &mut Hiding, krate: &str, pool: &Pool)
        panics_only_if { AnttMayPanic }
    {
        let Unchecked {
            mir,
            values,
            written,
            mut contracts,
            descriptions: described,
        } = self;

        project.add_module(goals::Library::Mir.path(krate), mir);
        let values = crate::target::where_needed(krate, values);
        project.add_module(Library::Values.path(krate), values);
        hiding.rewrite_on(&Library::Contracts.path(krate), &mut contracts, pool);
        written.add_to(project, krate, contracts, pool);
        project.report_alone(&Library::Impls.path(krate));
        project.report_alone(&Library::ImplProofs.path(krate));
        hiding.add_on(project, descriptions::library(krate), described, pool);

        // The facade may rename an unexported module's items, and other crates' theorems cite these.
        project.export(&goals::Library::Mir.path(krate));
        for library in [Library::Values, Library::Specs, Library::Contracts] {
            project.export(&library.path(krate));
            project.report_alone(&library.path(krate));
        }
    }
}
