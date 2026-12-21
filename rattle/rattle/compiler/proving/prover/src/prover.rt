// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What every step shares.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.antt.specs.Project use Accepted, libraries_of };
ghost { from Rattle.encoding.specs.Format use Reads };
ghost { from Rattle.encoding.specs.Primitives use byte_string };
ghost { from RattleLemmas.Results use IfOk, result_ok };

use crate::error::{Error, from_antt};
use antt::{Interface, Project};
use base::{IdVec, Name};
use encoding::{DecodeError, Decoder};
use pool::Pool;

/// Beside the root of each of the author's libraries, this module is a second root, for the crate's tests.
pub(crate) const FOR_TESTS: &str = "ForTests";

/// Whether an antt file is that module or is below it, so that an ordinary build mustn't read it.
#[never_panics]
pub fn is_for_tests(path: &str) -> bool {
    let module = path.strip_suffix(".antt").unwrap_or(path);
    module.split('/').any(|name| name == FOR_TESTS)
}

/// The logic's libraries, each in a folder, and the axioms that proofs may use.
#[derive(Drop)]
pub struct Logic {
    /// Each library's name, folder, paths and bytes.
    folders: Vec<(String, String, String, Vec<u8>)>,
    axioms: Vec<String>,
    checked: Option<String>,
}

impl Logic {
    /// `checked` is the cache of [`Prover::check_logic`].
    #[never_panics]
    pub fn new(checked: Option<&str>) -> Self {
        Logic {
            folders: Vec::new(),
            axioms: Vec::new(),
            checked: checked.map(|path| String::from(path)),
        }
    }

    /// A library may import those that were added before it. See [`Project::hold_folder`] for its files.
    #[never_panics]
    pub fn add(&mut self, library: &str, folder: &str, paths: String, bytes: Vec<u8>) {
        self.folders.push((String::from(library), String::from(folder), paths, bytes));
    }

    /// See [`Project::accept_axiom`].
    #[never_panics]
    pub fn accept_axiom(&mut self, name: &str) {
        self.axioms.push(String::from(name));
    }
}

#[derive(Drop)]
pub struct Prover {
    logic: Logic,
    cache: String,
    threads: usize,
    /// The standard library's crates.
    pub(crate) library: Vec<Name>,
}

impl Prover {
    /// Only one step may use the folder `cache` at a time.
    #[never_panics]
    pub fn new(logic: Logic, cache: &str, threads: usize) -> Self {
        Prover {
            logic,
            cache: String::from(cache),
            threads,
            library: Vec::new(),
        }
    }

    /// No crate passes on this one's contracts, so each step above it has to be given them.
    #[never_panics]
    pub fn add_library_crate(&mut self, name: &str) {
        self.library.push(Name::new(name));
    }

    /// Checks the logic into the cache, for the other steps to share.
    pub fn check_logic(&self) -> Result<(), Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        let mut project = self.project();
        for (library, ..) in &self.logic.folders {
            // antt's own are checked only as far as they are imported, since parts rest on axioms.
            if !matches!(
                library.as_str(),
                "std" | "native" | "seplogic" | "reals"
            ) {
                project.check_whole(library);
            }
        }
        self.check(project).map(|_| ())
    }

    /// See [`Project::describe_axioms`].
    pub fn describe_axioms(&self, names: &[String]) -> Result<Vec<String>, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        self.project()
            .describe_axioms(names, &self.cache, self.threads)
            .map_err(from_antt)
    }

    pub(crate) fn project<level l>(&self) -> Project
        logic l
        ensures { (libraries_of {l}) result ≡ [] }
        panics_only_if { AnttMayPanic }
    {
        let mut project = Project::new();
        for (library, folder, paths, bytes) in &self.logic.folders {
            project.add_folder(library, folder);
            project.hold_folder(library, paths, bytes);
        }
        for name in &self.logic.axioms {
            project.accept_axiom(name);
        }
        let types = base::ItemPath::root("RattleDescriptions").child("DataType");
        project.number_greater_level_by(&types, "level_number_max");
        if let Some(checked) = &self.logic.checked {
            project.add_cache(checked);
        }
        project
    }

    pub(crate) fn check(&self, mut project: Project) -> Result<Interface, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        project.split_off(FOR_TESTS);
        project.check(&self.cache, self.threads).map_err(from_antt)
    }

    pub(crate) fn check_on(
        &self,
        mut project: Project,
        pool: &Pool,
    ) -> Result<Interface, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        project.split_off(FOR_TESTS);
        project
            .check_on(&self.cache, self.threads, pool)
            .map_err(from_antt)
    }

    pub(crate) fn bytes_of(&self, project: Project) -> Result<Vec<Vec<u8>>, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        project
            .into_bytes(&self.cache, self.threads)
            .map_err(from_antt)
    }

    /// The last check of a build. Its project has no author's files, so there is nothing to split off.
    pub(crate) fn check_generated<level l>(
        &self,
        project: Project,
    ) -> Result<Vec<String>, Vec<Error>>
        logic l
        ensures { IfOk result λ axioms. (Accepted {l}) axioms ((libraries_of {l}) project) }
        panics_only_if { AnttMayPanic }
    {
        project
            .check_last(&self.cache, self.threads)
            .map_err(from_antt)
    }
}

#[total]
pub fn read_bytes(input: &mut Decoder<'_>) -> Result<IdVec<(), u8>, DecodeError>
    ensures { Reads byte_string (result_ok result) input.old input.new }
{
    let bytes = input.read_bytes()?;
    Ok(IdVec::from_vec(bytes.to_vec()))
}
