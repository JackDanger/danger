// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! States crates and has antt check the result.
//!
//! Its arguments are a cache folder, the name and the folder of each of the logic's libraries, and `--`.
//! Then `--test CORE CASES` runs every case. Or else `NAME=FOLDER` for each of some crates prints their errors.

#![targets("x86_64-linux")]
#![total(derives)]

mod cases;
mod closures;
mod validating;

use antt::{File, Location, Project};
use base::checked::to_u32;
use base::{ItemId, Name, SourceFile, Span};
use crate_loader::{add_witnesses, macro_rounds};
use expecting::ExpectInItems;
use pool::Pool;
use prover::{Hiding, Taking, assumed_laws};
use resolve::{Interface, Source, resolve_round};
use statements::{Library, Stated, Summaries, name_of};
use std::collections::BTreeSet;
use syntax::{ItemKind, parse_file};

#[derive(Drop)]
pub struct Build {
    cache: String,
    /// Each library's name and folder.
    logic: Vec<(String, String)>,
    interfaces: Vec<Interface>,
    contracts: Vec<antt::Interface>,
    /// Each crate's name, the laws that its contracts assume, and the definitions that take any.
    assumed: Vec<(String, Vec<Name>, Vec<Taking>)>,
    summaries: Summaries,
    /// As of each crate.
    plain_traits: Vec<BTreeSet<ItemId>>,
    /// Since the last crate was added.
    errors: Vec<String>,
}

#[unconfined]
fn main() {
    let mut arguments = std::env::args().skip(1);
    let Some(cache) = arguments.next() else {
        return;
    };

    let mut logic = Vec::new();
    while let Some(name) = arguments.next()
        && name.as_str() != "--"
    {
        logic.push((name, arguments.next().expect("a library has a folder")));
    }

    let pool = Pool::new(1);
    let mut build = Build {
        cache,
        logic,
        interfaces: Vec::new(),
        contracts: Vec::new(),
        assumed: Vec::new(),
        summaries: Summaries::new(),
        plain_traits: Vec::new(),
        errors: Vec::new(),
    };

    let rest: Vec<String> = arguments.collect();
    if let [flag, core, folder] = rest.as_slice()
        && flag.as_str() == "--test"
    {
        cases::run_all(&mut build, &pool, core, folder);
        return;
    }

    for argument in &rest {
        let (name, folder) = argument
            .split_once("=")
            .expect("an argument is NAME=FOLDER");
        build.add_crate(&pool, name, folder);

        for error in &build.errors {
            println!("{name}: {error}");
        }
        if build.errors.is_empty() {
            println!("{name}: checked");
        }
    }
}

impl Build {
    /// Forgets all but the first crates.
    fn keep(&mut self, count: usize) {
        self.interfaces.truncate(count);
        self.contracts.truncate(count);
        self.assumed.truncate(count);
        self.plain_traits.truncate(count);
    }

    /// It depends on every crate before it.
    #[unconfined]
    fn add_crate(&mut self, pool: &Pool, name: &str, folder: &str) {
        let root = read(&format!("{folder}/src/lib.rt")).or(read(&format!("{folder}/src/main.rt")));
        self.add_root(pool, name, folder, root.expect("the crate has a root"));
    }

    #[unconfined]
    fn add_root(&mut self, pool: &Pool, name: &str, folder: &str, root: String) {
        self.errors.clear();

        let (mut modules, mut files) = (Vec::new(), Vec::new());
        load(
            ItemId::root(name),
            root,
            &format!("{folder}/src"),
            &mut modules,
            &mut files,
        );

        let rounds = macro_rounds();
        let mut parsed = Vec::new();
        for file in &files {
            let tree = crate_loader::parsed(file.as_str());
            if !tree.file().errors().is_empty() {
                return self.errors.push(String::from("it doesn't parse"));
            }
            parsed.push(tree);
        }
        self.add_parsed(pool, name, folder, &modules, &files, &parsed, &rounds);
    }

    #[unconfined]
    fn add_parsed<'a>(
        &mut self,
        pool: &Pool,
        name: &str,
        folder: &str,
        modules: &[ItemId],
        files: &'a [SourceFile],
        parsed: &'a [std::sync::Arc<syntax::ParsedFile>],
        rounds: &'a [resolve::Rounds],
    ) {
        let sources = sources_of(modules, parsed);
        let mut resolved = resolve_round(
            pool,
            name,
            &sources,
            &self.interfaces,
            None,
            rounds,
            Default::default(),
        );
        for diagnostic in &resolved.errors {
            self.errors
                .push(format!("{:?} at {:?}", diagnostic.error, diagnostic.span));
        }
        if !resolved.errors.is_empty() {
            return;
        }

        let impls = add_witnesses(&mut resolved);
        self.interfaces
            .push(Interface::new(&resolved.definitions, &pool::Pool::new(1)));
        assert!(
            resolved
                .definitions
                .add_inherited(&pool::Pool::new(1))
                .is_ok()
        );
        locate_inherited(&mut resolved);

        let root = parsed.first().expect("the crate has a root").file();
        let marks = statements::Marks {
            is_total: crate_attribute(root, "total").is_some_and(|it| it.arguments().is_empty()),
            derives_are_total: crate_attribute(root, "total").is_some(),
            never_panics: crate_attribute(root, "never_panics").is_some(),
            is_unconfined: resolved.definitions.is_unconfined(),
        };
        let (mut stated, spare) = validating::state(
            &resolved.definitions,
            &resolved.locations,
            marks,
            &mut self.summaries,
            pool,
        );
        add_imports(modules, parsed, &resolved.expansions, &mut stated);
        closures::state_all(
            &mut resolved,
            &impls,
            files,
            &mut self.summaries,
            &mut stated,
            &mut self.errors,
        );
        for (id, _, error) in &stated.errors {
            self.errors.push(format!(
                "{} is not stated: {error:?}",
                name_of(resolved.definitions.items().get(*id).path())
            ));
        }

        let mut plain_traits = self.plain_traits.last().cloned().unwrap_or(BTreeSet::new());
        let mut described = validating::modules(
            &resolved,
            &spare,
            marks,
            &self.summaries,
            stated.declared.imports(),
            &mut plain_traits,
            &mut self.errors,
            pool,
        );
        self.plain_traits.push(plain_traits);

        let source = with_expansions(name, modules, files, &resolved.expansions);
        prover::bind_in(&source, &mut stated.values);
        prover::bind_in(&source, &mut stated.contracts);
        prover::bind_in(&source, &mut stated.private_contracts);
        prover::bind_in(&source, &mut described.0);
        prover::bind_in(&source, &mut described.1);
        self.check(name, folder, stated, described, files);
    }

    #[unconfined]
    fn check(
        &mut self,
        name: &str,
        folder: &str,
        stated: Stated,
        described: (antt::Module, antt::Module),
        files: &[SourceFile],
    ) {
        let mut project = Project::new();
        for (library, path) in &self.logic {
            project.add_folder(library, path);
        }
        for interface in &self.contracts {
            project.add_interface(interface);
        }

        let mut specs = Vec::new();
        load_specs(&format!("{folder}/specs"), "Lib", "", &mut specs);

        let (mut hiding, laws) = (Hiding::new(), assumed_laws(&stated));
        for (krate, parts, taking) in &self.assumed {
            hiding.load(krate, parts, taking);
        }
        hiding.load(name, &laws, &[]);

        let Stated {
            values,
            contracts,
            private_contracts,
            closures,
            declared,
            ..
        } = stated;
        declared.withhold_in(&mut project);
        project.add_module(Library::Values.path(name), values);
        let mut contracts = contracts;
        let mut taking = hiding.rewrite(&Library::Contracts.path(name), &mut contracts);
        let written = prover::Written::new(with_members(folder, specs));
        written.add_to(&mut project, name, contracts, &Pool::new(1));
        hiding.add(
            &mut project,
            Library::PrivateContracts.path(name),
            private_contracts,
        );
        hiding.add(&mut project, Library::Closures.path(name), closures);
        for library in [Library::Values, Library::Specs, Library::Contracts] {
            project.export(&library.path(name));
        }

        // Otherwise they may cite what is missing.
        let (definitions, checks) = described;
        if self.errors.is_empty() {
            taking.append(&mut hiding.add(&mut project, descriptions::library(name), definitions));
            hiding.add(
                &mut project,
                descriptions::library(name).child("checks"),
                checks,
            );
            project.export(&descriptions::library(name));
        }

        match project.check(&self.cache, 8) {
            Ok(interface) => {
                self.contracts.push(interface);
                self.assumed.push((String::from(name), laws, taking));
            }
            Err(errors) => {
                for error in &errors {
                    self.errors.push(describe(error, files));
                }
            }
        }
    }
}

/// A default method that an impl leaves out is where that impl is.
fn locate_inherited(resolved: &mut resolve::Resolved<'_>) {
    let mut inherited = Vec::new();
    for it in &resolved.locations {
        for id in resolved.definitions.items().inherited_methods(it.id) {
            inherited.push(resolve::Location {
                id,
                file: it.file,
                source: it.source,
                item: it.item,
                origin: it.origin,
            });
        }
    }
    resolved.locations.append(&mut inherited);
}

/// What each import brings. An expansion's file comes after the modules', and after its parent's.
fn add_imports(
    modules: &[ItemId],
    parsed: &[std::sync::Arc<syntax::ParsedFile>],
    expansions: &[resolve::Expansion],
    stated: &mut Stated,
) {
    for (number, file) in parsed.iter().enumerate() {
        stated.declared.add_imports(to_u32(number), file.file());
    }

    let mut ids = modules.to_vec();
    for expansion in expansions {
        let number = to_u32(ids.len());
        if let Some(parent) = ids.iter().rposition(|it| *it == expansion.parent) {
            let origin = Location::new(to_u32(parent), expansion.span);
            stated.declared.inherit_imports(number, origin);
        }
        stated.declared.add_imports(number, expansion.file.file());
        ids.push(expansion.id);
    }
}

/// It has only what the values of a macro's `$name`s come from.
fn with_expansions<'a>(
    name: &'a str,
    modules: &[ItemId],
    files: &[SourceFile],
    expansions: &[resolve::Expansion],
) -> prover::Crate<'a> {
    let mut source = prover::Crate::new(name, prover::Computed::none());
    for (id, file) in modules.iter().zip(files.iter()) {
        let copy = SourceFile::new(String::from(file.as_str()))
            .ok()
            .expect("it was a file");
        source.add_module(
            *id,
            std::sync::Arc::new(syntax::parse_source(copy)),
            Vec::new(),
        );
    }
    for expansion in expansions {
        source.add_expansion(expansion.clone(), Vec::new());
    }
    source
}

fn sources_of<'a>(
    modules: &[ItemId],
    parsed: &'a [std::sync::Arc<syntax::ParsedFile>],
) -> Vec<Source<'a>> {
    let mut sources = Vec::new();
    for (index, id) in modules.iter().enumerate() {
        sources.push(Source::new(*id, parsed.get(index).expect("each file is parsed")));
    }
    sources
}

fn crate_attribute<'a>(root: &'a syntax::File<'_>, name: &str) -> Option<syntax::Attribute<'a>> {
    let listed = root.items();
    for index in 0..listed.len() {
        if let ItemKind::InnerAttribute(attribute) = listed.element(index).kind()
            && attribute.name().as_str() == name
        {
            return Some(attribute);
        }
    }
    None
}

fn describe(error: &antt::Error, files: &[SourceFile]) -> String {
    match error {
        antt::Error::Other { message } => message.clone(),
        antt::Error::Rejected { location, message }
        | antt::Error::Undefined { location, message } => {
            let rest = files.get(location.file() as usize).and_then(|file| file
                .as_str()
                .get(location.span().start() as usize..));
            format!(
                "at `{}`: {message}",
                rest.and_then(|text| text.lines().next()).unwrap_or("specs")
            )
        }
    }
}

#[unconfined]
fn load(
    id: ItemId,
    text: String,
    folder: &str,
    modules: &mut Vec<ItemId>,
    files: &mut Vec<SourceFile>,
) {
    let children = children_in(&text);
    modules.push(id);
    files.push(SourceFile::new(text).expect("the file is small"));

    for child in &children {
        let text = read(&format!("{folder}/{child}.rt")).expect("a module has a file");
        load(
            id.child(child),
            text,
            &format!("{folder}/{child}"),
            modules,
            files,
        );
    }
}

fn children_in(text: &str) -> Vec<String> {
    let file = parse_file(text);

    let mut children = Vec::new();
    let listed = file.items();
    for index in 0..listed.len() {
        if let ItemKind::Module { name, items: None } = listed.element(index).kind() {
            children.push(String::from(name.as_str()));
        }
    }
    children
}

#[unconfined]
fn with_members(folder: &str, mut files: Vec<File>) -> Vec<File> {
    load_specs(&format!("{folder}/specs"), "Impls", "Impls/", &mut files);

    let mut answers = Vec::new();
    load_specs(&format!("{folder}/proofs"), "Impls", "Impls/", &mut answers);
    for file in answers {
        let path = format!("../proofs/{}", file.path());
        files.push(file.at(&path));
    }
    files
}

#[unconfined]
fn load_specs(folder: &str, name: &str, prefix: &str, specs: &mut Vec<File>) {
    let Some(text) = read(&format!("{folder}/{name}.antt")) else {
        return;
    };
    specs.push(File::new(
        &format!("{name}.antt"),
        &text,
        Location::new(u32::MAX, Span::new(0, 0)),
    ));

    for line in text.lines() {
        let declared = line.strip_prefix("pub ").unwrap_or(line);
        if let Some(child) = declared.strip_prefix("mod ") {
            load_specs(
                folder,
                &format!("{prefix}{child}"),
                &format!("{prefix}{child}/"),
                specs,
            );
        }
    }
}

#[unconfined]
fn read(path: &str) -> Option<String> {
    std::fs::read_to_string(path).ok()
}
