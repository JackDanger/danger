// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The author's `proofs/`, as the theorem step divides it. The contracts have `Impls.antt` already.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::homes::Homes;
use super::imported::Imported;
use super::words::Words;
use crate::Error;
use crate::contracts::owed::{check_proof_paths, path_in_impls};
use crate::generated::answers::Answers;
use crate::headers::Headers;
use crate::prover::FOR_TESTS;
use crate::select::{Selection, words_to_state};
use antt::{File, Project};
use goals::Library;
use std::collections::BTreeSet;

#[derive(Drop)]
pub(super) struct Authored {
    /// `Invariants.antt` and the files below it, as a library of their own.
    pub(super) invariants: Vec<File>,
    imported: Imported,
    /// All the others, imported or not.
    proofs: Vec<File>,
}

impl Authored {
    pub(super) fn new(krate: &str, files: Vec<File>) -> Result<Self, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        check_proof_paths(&files)?;
        let (mut invariants, mut proofs) = (Vec::new(), Vec::new());
        for file in files {
            let path = String::from(file.path());
            if path.as_str() == "Invariants.antt" {
                invariants.push(file.at("Lib.antt"));
            } else if let Some(below) = path.strip_prefix("Invariants/") {
                invariants.push(file.at(below));
            } else if path_in_impls(&path).is_none() {
                proofs.push(file);
            }
        }

        let imported = Imported::by(krate, &invariants, &proofs)?;
        Ok(Authored {
            invariants,
            imported,
            proofs,
        })
    }

    /// What the invariants' roots themselves export. No other file can change what is asked.
    pub(super) fn declared(&self) -> Vec<String>
        panics_only_if { AnttMayPanic }
    {
        let mut names = Vec::new();
        for file in &self.invariants {
            if file.path() == "Lib.antt" || file.path_in(FOR_TESTS) == Some("Lib.antt") {
                names.append(&mut file.public_functions());
            }
        }
        names
    }

    /// In any of the invariants' files, since the root may export it from another. `f.x` is a field that
    /// `f` gives.
    pub(super) fn mentioned(&self) -> Vec<String>
        panics_only_if { AnttMayPanic }
    {
        let mut names = Vec::new();
        for file in &self.invariants {
            names.append(&mut file.public_functions());
            names.append(&mut file.given_fields());
        }
        names
    }

    /// Those of the other files.
    pub(super) fn public_functions(&self) -> BTreeSet<String>
        panics_only_if { AnttMayPanic }
    {
        let mut names = BTreeSet::new();
        for file in &self.proofs {
            names.extend(file.public_functions());
        }
        names
    }

    /// The names in all the files that end so. A file writes each name that it exports.
    #[never_panics]
    pub(super) fn names_ending_in(&self, end: &str) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        for file in self.invariants.iter().chain(self.proofs.iter()) {
            for word in file.text().split(ends_a_name) {
                if word.ends_with(end) {
                    names.insert(String::from(word));
                }
            }
        }
        names
    }

    #[never_panics]
    pub(super) fn words_to_state(&self, selection: Selection<'_>) -> Words {
        words_to_state(selection, &self.invariants, &self.proofs)
    }

    pub(super) fn answers(&self, krate: &str, headers: &Headers) -> Answers
        panics_only_if { AnttMayPanic }
    {
        Answers::new(krate, &self.proofs, &headers.locations)
    }

    pub(super) fn homes(&self, krate: &str) -> Homes
        panics_only_if { AnttMayPanic }
    {
        Homes::new(krate, &self.proofs)
    }

    /// Adds them after what they import, and gives the files that are left.
    pub(super) fn add_invariants(self, krate: &str, project: &mut Project) -> Vec<File>
        panics_only_if { AnttMayPanic }
    {
        let Authored {
            invariants,
            imported,
            mut proofs,
        } = self;
        imported.move_to(project, krate, &mut proofs);

        let (library, given) = (Library::Invariants.path(krate), Library::Given.path(krate));
        project.type_by(&library, &given, "-given");
        project.type_by(&library.child(FOR_TESTS), &given, "-given");
        project.add_files(library, invariants);
        proofs
    }
}

#[never_panics]
fn ends_a_name(c: char) -> bool {
    c.is_whitespace() || "(){}⦃⦄.;,@\"«»".contains(c)
}
