// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `specs/Impls.antt` and `proofs/Impls.antt`, which give the ghost members that impls leave out.
//!
//! The contracts cite both, so their step checks both. The second is untrusted. So it comes after every spec,
//! isn't exported, and is cited only in opaque bodies. Whatever is proved then holds for any answer of the
//! same type.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

use crate::constants::scalars::{ends_a_name, without_comments};
use crate::prover::FOR_TESTS;
use crate::theorem::remove_missing;
use crate::{Contracts, Error};
use antt::{Definition, File, Location, Module, Project, Subterms, Term};
use base::{IdVec, ItemPath, Name, Span};
use goals::linking;
use pool::Pool;
use quote::{cite, quote_index};
use statements::{Library, Located, Owed, list};
use std::collections::{BTreeMap, BTreeSet};

/// The contracts step is given the second by its path from `specs/`.
const FROM_SPECS: &str = "../proofs/";

/// The limits of a crate's functions.
pub const TABLE: &str = "Allows.antt";

const MISREAD: &str =
    "the entries in this file aren't those of `allowances`; write them all in one list, `abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})`";

/// Tells a member from the other names that the contracts keep of `specs/`.
const IN_IMPLS: &str = "impls.";

/// The same for a function of `specs/Lib.antt`.
const IN_SPECS: &str = "specs.";

const RENAMING: &str =
    ". If a method's proof needs a contract on a helper or a closure, rename a .rs file to .rt";

/// A file's path in the library, if it is `Impls.antt` or below it.
#[never_panics]
pub fn path_in_impls(path: &str) -> Option<&str> {
    if path == "Impls.antt" {
        Some("Lib.antt")
    } else {
        path.strip_prefix("Impls/")
    }
}

/// Whether a file that came with the specs is from `proofs/`.
#[never_panics]
pub fn is_of_proofs(file: &File) -> bool {
    file.path().starts_with(FROM_SPECS)
}

/// Some files are found by their paths. So this refuses any other path that antt reads as one of their modules.
#[never_panics]
pub fn check_spec_paths(files: &[File]) -> Result<(), Vec<Error>> {
    for file in files {
        let path = file.path();
        if path != TABLE {
            check_is_no_table(file)?;
        }
        let is_clear = match path.strip_prefix(FROM_SPECS) {
            Some(in_proofs) => is_plain(in_proofs) && path_in_impls(in_proofs).is_some(),
            None => is_plain(path),
        };
        if !is_clear {
            return Err(unclear(file));
        }
    }
    Ok(())
}

#[never_panics]
pub fn check_proof_paths(files: &[File]) -> Result<(), Vec<Error>> {
    for file in files {
        check_is_no_table(file)?;
        if !is_plain(file.path()) {
            return Err(unclear(file));
        }
    }
    Ok(())
}

#[never_panics]
fn check_is_no_table(file: &File) -> Result<(), Vec<Error>> {
    let module = file.path().strip_suffix(".antt").unwrap_or(file.path());
    if module.split('/').any(|name| name == "Allows") {
        let text = "the table of limits has to be specs/Allows.antt, with no file below it";
        return Err(vec![Error::NoRule(file.location(), String::from(text))]);
    }
    Ok(())
}

#[never_panics]
pub fn check_listed_paths(specs: &[File], own: &[Located<'_>]) -> Result<(), Vec<Error>> {
    if let Some(file) = specs.iter().find(|it| it.path() == TABLE)
        && let Some(table) = statements::read_allowances(file.text())
        && let Some(path) = statements::find_misleading(&table, own)
    {
        let text = format!(
            "`{path}` has no function to limit, or is a type, or misses an impl of the same name such as `impl-Name-2`, which needs its own line; a type's methods are under paths like `impl-Name` and `Name::impl-Drop`"
        );
        return Err(vec![Error::NoRule(file.location(), text)]);
    }
    Ok(())
}

/// antt reads a `.` as it reads a `/`.
#[never_panics]
fn is_plain(path: &str) -> bool {
    let Some(module) = path.strip_suffix(".antt") else {
        return false;
    };
    module
        .split('/')
        .all(|name| !name.is_empty() && !name.contains('.'))
}

#[never_panics]
fn unclear(file: &File) -> Vec<Error> {
    let text = format!(
        "`{}` isn't a module's path; write names with no `.`, then `.antt`, as in `Lists/Sorted.antt`",
        file.path()
    );
    vec![Error::NoRule(file.location(), text)]
}

/// The ghost members that `specs/Impls.antt` gives. The theorem step has them from the crate's own contracts.
#[never_panics]
pub fn specified(krate: &str, specs: &[File], known: &[Contracts]) -> BTreeSet<Name> {
    names_after(IN_IMPLS, list_members(specs), krate, known)
}

/// The same for the public functions that `specs/` declares, by their paths.
pub fn functions_of_specs(krate: &str, specs: &[File], known: &[Contracts]) -> BTreeSet<Name>
    panics_only_if { AnttMayPanic }
{
    names_after(IN_SPECS, list_functions(specs), krate, known)
}

/// What follows `prefix` in these names, and in those that the crate's own contracts keep.
#[never_panics]
fn names_after(
    prefix: &str,
    mut listed: Vec<Name>,
    krate: &str,
    known: &[Contracts],
) -> BTreeSet<Name> {
    for contracts in known {
        if contracts.krate() == krate {
            listed.append(&mut contracts.in_specs().to_vec());
        }
    }

    let mut names = BTreeSet::new();
    for name in &listed {
        if let Some(rest) = name.as_str().strip_prefix(prefix) {
            names.insert(Name::new(rest));
        }
    }
    names
}

/// The functions of `specs/Lib.antt`, as the contracts list them. It also has those of each module that
/// the file names, if they are named like a constructor.
pub fn list_functions(specs: &[File]) -> Vec<Name>
    panics_only_if { AnttMayPanic }
{
    let (mut listed, aliases) = (Vec::new(), module_aliases(specs));
    for file in specs {
        let is_root = file.path() == "Lib.antt";
        let module = file.path().trim_end_matches(".antt").replace("/", ".");
        if !is_root && !aliases.iter().any(|it| it.1 == module) {
            continue;
        }
        for name in &file.public_functions() {
            if is_root {
                listed.push(Name::new(&format!("{IN_SPECS}{name}")));
            } else if name == "make" || name.starts_with(|it: char| it.is_uppercase()) {
                add_paths(&module, name, &aliases, &mut listed);
            }
        }
    }
    listed
}

#[never_panics]
fn add_paths(module: &str, name: &str, aliases: &[(&str, &str)], listed: &mut Vec<Name>) {
    for &(alias, named) in aliases {
        if named == module {
            listed.push(Name::new(&format!("{IN_SPECS}{alias}.{name}")));
        }
    }
}

/// Each `pub use Rattle.app.specs.Module as alias` of `specs/Lib.antt`, as its alias and its module.
#[never_panics]
fn module_aliases(specs: &[File]) -> Vec<(&str, &str)> {
    let mut aliases = Vec::new();
    for file in specs.iter().filter(|it| it.path() == "Lib.antt") {
        for line in file.text().lines() {
            aliases.extend(alias_in(line));
        }
    }
    aliases
}

#[never_panics]
fn alias_in(line: &str) -> Option<(&str, &str)> {
    let (path, alias) = line.strip_prefix("pub use ")?.split_once(" as ")?;
    let (_, module) = path.split_once(".specs.")?;
    Some((alias.trim(), module.split(' ').next()?))
}

/// The members of `specs/Impls.antt`, as the contracts list them. Any word counts, even in a comment, so none
/// is missed. If one would replace a default but isn't exported, antt refuses the contracts.
#[never_panics]
pub fn list_members(specs: &[File]) -> Vec<Name> {
    let mut listed = BTreeSet::new();
    for file in specs {
        if path_in_impls(file.path()).is_some() {
            for word in file.text().split(|it: char| ends_a_name(it)) {
                if is_member(word) {
                    listed.insert(Name::new(&format!("{IN_IMPLS}{word}")));
                }
            }
        }
    }
    listed.into_iter().collect()
}

#[never_panics]
fn is_member(word: &str) -> bool {
    word.starts_with("impl-") || word.contains("-impl-")
}

/// A library that has files for tests, with the functions that only those declare.
pub type ForTests = (ItemPath, IdVec<(), Name>);

/// The author's files that a crate's contracts cite.
#[derive(Drop)]
pub struct Written {
    specs: Vec<File>,
    members: Vec<File>,
    answers: Vec<File>,
}

impl Written {
    #[never_panics]
    pub fn new(files: Vec<File>) -> Self {
        let (mut specs, mut members, mut answers) = (Vec::new(), Vec::new(), Vec::new());
        for file in files {
            let path = String::from(file.path());
            if let Some(in_proofs) = path.strip_prefix(FROM_SPECS)
                && let Some(inside) = path_in_impls(in_proofs)
            {
                answers.push(file.at(inside));
            } else if let Some(inside) = path_in_impls(&path) {
                members.push(file.at(inside));
            } else {
                specs.push(file);
            }
        }
        Written {
            specs,
            members,
            answers,
        }
    }

    /// It leaves out `proofs/Impls.antt`, which no later step may cite.
    pub fn for_tests(&self, krate: &str) -> Vec<ForTests>
        panics_only_if { AnttMayPanic }
    {
        let mut found = Vec::new();
        for (library, files) in [
            (Library::Specs, &self.specs),
            (Library::Impls, &self.members),
        ] {
            if files.iter().any(|it| it.path_in(FOR_TESTS).is_some()) {
                let moved = antt::moved_by_split(files, FOR_TESTS);
                found.push((
                    library.path(krate),
                    IdVec::from_vec(moved.into_iter().collect()),
                ));
            }
        }
        found
    }

    /// Adds them and then the contracts. Members need some of the contracts' names, so each trait's
    /// `Members` and each type's `Value` move to `crate.declarations`, and the contracts pass those on.
    pub fn add_to(self, project: &mut Project, krate: &str, mut contracts: Module, pool: &Pool)
        panics_only_if { AnttMayPanic }
    {
        let Written {
            specs,
            members,
            answers,
        } = self;
        let reading = check_of_table(krate, &specs);
        project.add_files(Library::Specs.path(krate), specs);
        if let Some(check) = reading {
            let library = ItemPath::root("Rattle").child(krate).child("crate");
            project.add_module(library.child("allowances"), check);
        }

        let (impls, proofs) = (Library::Impls.path(krate), Library::ImplProofs.path(krate));
        seal(krate, &mut contracts, pool);
        let declarations = leave_out_target(krate, &mut contracts);
        if !members.is_empty() || !answers.is_empty() {
            let early = ItemPath::root("Rattle")
                .child(krate)
                .child("crate")
                .child("declarations");
            project.add_module(
                early.clone(),
                take_declarations(krate, &mut contracts, &early, &declarations, pool),
            );
            project.export(&early);
            project.export(&impls);
        }
        project.add_files(impls, members);
        project.add_files(proofs, answers);
        project.add_module(Library::Contracts.path(krate), contracts);
    }
}

/// That `allowances` is the list which the compiler read from the table's text.
#[never_panics]
fn check_of_table(krate: &str, specs: &[File]) -> Option<Module> {
    let file = specs.iter().find(|it| it.path() == TABLE)?;
    let mut entries = Vec::new();
    for entry in &statements::read_allowances(file.text())?.wordings {
        entries.push(Term::pair(
            quote_string(entry.part.as_str()),
            statements::quote_allowance(entry.text.as_str()),
        ));
    }

    let written = Term::global(&Library::Specs.path(krate).child("Allows"), "allowances");
    let is_read = cite("std", "Path", "◌≡◌")
        .apply(written)
        .apply(list(entries));
    let mut check = Module::new();
    check.take_level();
    check.define_opaque("are_read", is_read, linking("refl"), Some(whole_of(file)));
    Some(check)
}

#[never_panics]
fn quote_string(text: &str) -> Term {
    let codes = text.chars().map(|it| quote_index(it as u32)).collect();
    cite("RattleGenerated", "Terms", "string_of").apply(list(codes))
}

/// No error within the file has this location.
#[never_panics]
fn whole_of(file: &File) -> Location {
    Location::new(file.location().file(), Span::new(0, u32::MAX))
}

/// Makes opaque each definition that cites `proofs/Impls.antt`, or that a description takes for an answer. One
/// whose type cites it is left out, which fails whatever uses it.
#[never_panics]
pub fn seal(krate: &str, contracts: &mut Module, pool: &Pool) {
    let (library, definitions) = (
        &Library::ImplProofs.path(krate),
        contracts.take_definitions(),
    );
    let citing = pool.map(&definitions, |it| {
        (cites(&it.ty, library), cites(&it.body, library))
    });

    for (mut definition, (in_type, in_body)) in definitions.into_iter().zip(citing) {
        if in_body || definition.name.as_str().ends_with("-in-proofs") {
            definition.is_opaque = true;
        }
        if !in_type {
            contracts.add(definition);
        }
    }
}

#[never_panics]
fn cites(term: &Term, library: &ItemPath) -> bool {
    let mut names = Vec::new();
    add_cited(term, library, &mut names);
    !names.is_empty()
}

/// A trait's `Members` and a type's `Value` take no target, since a later crate's `types` cites them and has none.
/// This returns those that it changed.
#[never_panics]
fn leave_out_target(krate: &str, contracts: &mut Module) -> BTreeSet<Name> {
    let definitions = contracts.take_definitions();
    let found = find_declarations(&Library::Contracts.path(krate), &definitions);
    for mut definition in definitions {
        if found.contains(&definition.name) {
            definition.signature.leave_out_instance();
        }
        contracts.add(definition);
    }
    found
}

#[never_panics]
fn take_declarations(
    krate: &str,
    contracts: &mut Module,
    early: &ItemPath,
    moved: &BTreeSet<Name>,
    pool: &Pool,
) -> Module {
    contracts.follow_moves(&Library::Contracts.path(krate), early, moved, pool);

    let mut declarations = statements::module_for_clauses(krate);
    for definition in contracts.take_definitions() {
        if moved.contains(&definition.name) {
            declarations.add(definition);
        } else {
            contracts.add(definition);
        }
    }
    for name in moved.iter() {
        contracts.pass_on(early, name);
    }
    declarations
}

/// After these words comes the name of a variant, a member or a type, which may be `Value` too.
const BEFORE_A_NAME: [&str; 9] = [
    "make",
    "invariant",
    "steps",
    "layer",
    "ghost",
    "default",
    "before",
    "for",
    "impl",
];

#[never_panics]
pub(crate) fn is_declaration(name: &Name) -> bool {
    let Some((owner, part)) = name.as_str().rsplit_once("-") else {
        return false;
    };
    let last = owner.rsplit_once("-").map_or(owner, |(_, last)| last);
    (part == "Members" || part == "Value") && !BEFORE_A_NAME.contains(&last)
}

/// An impl for a type such as `Box<Value>` has a declaration's name too.
#[never_panics]
fn gives_a_type(mut ty: &Term) -> bool {
    while let Term::Pi(_, _, result) | Term::InstancePi(_, _, result) = ty {
        ty = result;
    }
    matches!(
        ty,
        Term::Universe(_)
            | Term::UniverseAboveLevel(_)
            | Term::UniverseAt(_)
            | Term::UniverseOfBody
            | Term::OwnUniverse
            | Term::UniverseAboveBothLevels
    )
}

/// Their names, with all that they cite.
#[never_panics]
fn find_declarations(library: &ItemPath, definitions: &[Definition]) -> BTreeSet<Name> {
    let (mut unread, mut pending) = (BTreeMap::new(), Vec::new());
    for definition in definitions {
        if is_declaration(&definition.name) && gives_a_type(&definition.ty) {
            pending.push(definition.name.clone());
        }
        unread.insert(definition.name.clone(), definition);
    }

    let mut found = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if let Some(definition) = unread.remove(&name) {
            add_cited(&definition.ty, library, &mut pending);
            add_cited(&definition.body, library, &mut pending);
        }
        found.insert(name);
    }
    found
}

#[never_panics]
fn add_cited(term: &Term, library: &ItemPath, names: &mut Vec<Name>) {
    for subterm in Subterms::of(term) {
        if let Term::Global(path, name) | Term::GlobalAt(path, name, _) = subterm
            && *path == *library
        {
            names.push(name.clone());
        }
    }
}

/// What it takes to say which members are missing. It can only refuse, or change a message.
#[derive(Drop)]
pub struct Debts {
    all: Vec<Owed>,
    given: BTreeSet<Name>,
    /// Where a failed check of the table is reported, and where the table starts.
    table: Option<(Location, Location)>,
}

impl Debts {
    #[never_panics]
    pub fn none() -> Self {
        Debts {
            all: Vec::new(),
            given: BTreeSet::new(),
            table: None,
        }
    }

    pub fn new(all: Vec<Owed>, files: &Written) -> Result<Self, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        refuse_unowed(&all, &files.members)?;
        refuse_repeats(&files.members)?;
        refuse_abbreviations(&all, &files.answers)?;

        let mut given = BTreeSet::new();
        add_defined(&files.members, &mut given);
        add_defined(&files.answers, &mut given);
        let table = files.specs.iter().find(|it| it.path() == TABLE);
        let table = table.map(|it| (whole_of(it), it.location()));
        Ok(Debts { all, given, table })
    }

    /// antt stops at an impl's first missing member, so this lists the others too.
    #[never_panics]
    pub fn explain(&self, errors: Vec<Error>) -> Vec<Error> {
        let mut errors = self.explain_table(errors);
        let (mut missing, mut has_failed) = (Vec::new(), false);
        for owed in &self.all {
            let is_missing = remove_missing(&mut errors, "impl_proofs", owed.answer.as_str());
            has_failed = is_missing || has_failed;

            if is_missing || !self.given.contains(&owed.answer) {
                let mut text = describe(owed);
                if missing.is_empty() {
                    text.push_str(RENAMING);
                }
                missing.push(Error::NoRule(owed.location, text));
            }
        }

        if has_failed {
            errors.append(&mut missing);
        }
        errors
    }

    #[never_panics]
    fn explain_table(&self, errors: Vec<Error>) -> Vec<Error> {
        let Some((check, start)) = self.table else {
            return errors;
        };
        let mut explained = Vec::new();
        for error in errors {
            explained.push(match &error {
                Error::Antt(
                    antt::Error::Rejected { location, .. }
                    | antt::Error::Undefined { location, .. },
                ) if *location == check => Error::NoRule(start, String::from(MISREAD)),
                _ => error,
            });
        }
        explained
    }
}

/// Such a spec would read as a claim that nothing checks.
fn refuse_unowed(all: &[Owed], members: &[File]) -> Result<(), Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let mut owed = BTreeSet::new();
    for it in all {
        owed.insert(it.answer.clone());
    }

    for file in members {
        for name in &exported_by(file) {
            if is_member(name.as_str()) && !owed.contains(name) {
                let text = format!("no written impl leaves out `{}`", name.as_str());
                return Err(vec![Error::NoRule(file.location(), text)]);
            }
        }
    }
    Ok(())
}

/// Only one of the two would count.
fn refuse_repeats(members: &[File]) -> Result<(), Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let mut seen = BTreeSet::new();
    for file in members {
        for name in &file.public_functions() {
            if is_member(name) && !seen.insert(Name::new(name)) {
                let text = format!("another file of specs/Impls defines `{name}` too");
                return Err(vec![Error::NoRule(file.location(), text)]);
            }
        }
    }
    Ok(())
}

/// Its public functions, and each word of a public import that isn't renamed.
fn exported_by(file: &File) -> Vec<Name>
    panics_only_if { AnttMayPanic }
{
    let mut names = Vec::new();
    for name in &file.public_functions() {
        names.push(Name::new(name));
    }
    for import in &public_imports(file) {
        add_passed_on(import, &mut names);
    }
    names
}

/// Each has the lines below it that are indented more.
#[never_panics]
fn public_imports(file: &File) -> Vec<String> {
    let (mut all, mut open): (Vec<String>, Option<usize>) = (Vec::new(), None);
    for line in without_comments(file).lines() {
        let rest = line.trim_start();
        let depth = line.len().saturating_sub(rest.len());
        match (open, all.last_mut()) {
            (Some(start), Some(last)) if rest.is_empty() || depth > start => last.push_str(line),
            _ if rest.starts_with("pub") || rest.starts_with("unfoldable") => {
                open = Some(depth);
                all.push(String::from(line));
            }
            _ => open = None,
        }
    }
    all.retain(|it| is_public_import(it));
    all
}

#[never_panics]
fn is_public_import(text: &str) -> bool {
    let mut words = text
        .split(|it: char| ends_a_name(it))
        .filter(|it| !it.is_empty())
        .skip_while(|it| *it == "unfoldable");
    words.next() == Some("pub") && matches!(words.next(), Some("use" | "from"))
}

#[never_panics]
fn add_passed_on(line: &str, names: &mut Vec<Name>) {
    for word in line.split(|it: char| ends_a_name(it)) {
        if word == "as" {
            names.pop();
        } else if !word.is_empty() {
            names.push(Name::new(word));
        }
    }
}

/// Otherwise its author would just get a goal that can't be proved.
#[never_panics]
fn refuse_abbreviations(all: &[Owed], answers: &[File]) -> Result<(), Vec<Error>> {
    for file in answers {
        let written = without_comments(file);
        for owed in all {
            let name = owed.answer.as_str();
            if written.contains(format!("abbrev pub {name} ").as_str()) {
                let text = format!(
                    "nothing can unfold `{name}` in proofs/Impls.antt; move it to specs/Impls.antt"
                );
                return Err(vec![Error::NoRule(file.location(), text)]);
            }
        }
    }
    Ok(())
}

fn add_defined(files: &[File], names: &mut BTreeSet<Name>)
    panics_only_if { AnttMayPanic }
{
    for file in files {
        for name in exported_by(file) {
            names.insert(name);
        }
    }
}

#[never_panics]
fn describe(owed: &Owed) -> String {
    let ty = owed.ty.as_str().replace("specs.", &format!("Rattle.{}.specs.", owed.krate.as_str()));

    let mut answer = String::from(owed.answer.as_str());
    for parameter in &owed.parameters {
        answer.push_str(" ");
        answer.push_str(parameter);
    }
    format!(
        "this impl owes `{}`'s `{}: {ty}`; export `{answer}` from specs/Impls.antt, or from proofs/Impls.antt if it is only a proof",
        owed.of.as_str(),
        owed.member.as_str()
    )
}
