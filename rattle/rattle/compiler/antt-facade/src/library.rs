// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The libraries that antt gets from memory, each as a plug-in.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;

use antt_elab::build::Node;
use antt_elab::fmt::FmtScope;
use antt_elab::names::NameTable;
use antt_elab::plugin::Bracket;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::Filling;
use antt_elab::plugin::Plugin;
use antt_elab::plugin::PluginModule;
use antt_elab::plugin::Refusal;
use antt_elab::plugin::Scope;
use antt_elab::session::Child;
use antt_elab::span::Span;

use crate::HOST;
use crate::module::Module;
use crate::module::Sum;
use crate::pieces::Pieces;
use crate::pieces::layers::is_set_apart;
use crate::replay::replay;
use crate::report::NO_LOCATION;

/// The first names of libraries' paths, each with the names that come second.
pub(crate) type Roots = BTreeMap<String, BTreeSet<String>>;

pub(crate) struct Library {
    pub(crate) name: String,
    pub(crate) source: Source,
    /// Those of all the project's libraries.
    pub(crate) roots: Arc<Roots>,
    pub(crate) sum_of_roots: Sum,
    /// The libraries that are set apart, and which it may name.
    pub(crate) sees: BTreeSet<String>,
    /// By module, those that antt has asked for. The library no longer changes by then.
    identities: Mutex<BTreeMap<String, String>>,
}

pub(crate) enum Source {
    Files(Files),
    Module(Module),
    Pieces(Pieces),
    /// An earlier check made the library, and an interface holds what is needed of it.
    Interface,
}

impl Library {
    pub(crate) fn new(name: &str, source: Source) -> Library {
        Library {
            name: name.to_string(),
            source,
            roots: Arc::default(),
            sum_of_roots: Sum::default(),
            sees: BTreeSet::new(),
            identities: Mutex::default(),
        }
    }

    /// A library of pieces in the same project.
    pub(crate) fn beside(&self, name: String, pieces: Pieces) -> Library {
        let mut library = Library::new(&name, Source::Interface);
        (library.roots, library.sum_of_roots) = (self.roots.clone(), self.sum_of_roots);
        library.sees = self.sees.clone();
        library.divide(pieces);
        library
    }

    pub(crate) fn divide(&mut self, pieces: Pieces) {
        let homes = pieces.passed_on.iter().filter_map(|it| it.0.split('.').next());
        let homes = BTreeSet::from_iter(homes.filter(|it| is_set_apart(it)));
        self.sees.extend(homes.into_iter().map(String::from));
        self.source = Source::Pieces(pieces);
    }

    /// antt hasn't asked for the new modules.
    pub(crate) fn replace(&mut self, source: Source) {
        self.source = source;
        self.identities = Mutex::default();
    }

    fn generated_module(&self, name: &str) -> Option<&Module> {
        match &self.source {
            Source::Module(module) => (self.name == name).then_some(module),
            Source::Pieces(Pieces { all, .. }) => all.get(name),
            Source::Files(_) | Source::Interface => None,
        }
    }

    /// Of a generated module.
    fn identity(&self, name: &str) -> Option<String> {
        let known = || self.identities.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(identity) = known().get(name) {
            return Some(identity.clone());
        }

        let identity = match &self.source {
            Source::Pieces(pieces) if name == self.name => pieces.identity(name, &self.sum_of_roots),
            _ => self.generated_module(name)?.identity(&self.sum_of_roots),
        };
        known().insert(name.to_string(), identity.clone());
        Some(identity)
    }

    fn header(&self, name: &str) -> Option<BuiltModule> {
        match &self.source {
            Source::Pieces(pieces) if name == self.name => Some(pieces.header(name)),
            _ => Some(self.generated_module(name)?.header(Vec::new())),
        }
    }

    pub(crate) fn has_no_text(&self) -> bool {
        let has_none = |it: &Module| it.snippets().is_empty();
        !matches!(self.source, Source::Files(_)) && self.generated().into_values().all(has_none)
    }

    /// Returns the libraries that its modules import.
    pub(crate) fn imported(&self) -> BTreeSet<String> {
        let names = self.generated().into_keys().chain([self.name.as_str()]);
        let headers = Vec::from_iter(names.filter_map(|it| self.header(it)));
        let imports = headers.iter().flat_map(|it| &it.imports).map(|it| it.module.to_string());
        let uses = headers.iter().flat_map(|it| &it.uses).map(|it| it.path.to_string());
        let first = |path: String| path.split('.').next().map(String::from);
        imports.chain(uses).filter_map(first).collect()
    }

    /// Returns the library's modules that have generated definitions, each with antt's name for it.
    pub(crate) fn generated(&self) -> BTreeMap<&str, &Module> {
        match &self.source {
            Source::Module(module) => BTreeMap::from([(self.name.as_str(), module)]),
            Source::Pieces(Pieces { all, .. }) => all.iter().map(|(name, it)| (&**name, it)).collect(),
            Source::Files(_) | Source::Interface => BTreeMap::new(),
        }
    }

    /// Such a library has no text, and no term that a message could show. A layered one's terms are elsewhere.
    pub(crate) fn only_passes_on(&self) -> bool {
        match &self.source {
            Source::Module(it) => it.definitions.is_empty() && !it.has_level,
            Source::Pieces(it) => it.all.is_empty(),
            Source::Files(_) | Source::Interface => false,
        }
    }

    /// Returns the library's files, by module.
    pub(crate) fn files(&self) -> impl Iterator<Item = (String, &File)> {
        let files = match &self.source {
            Source::Files(files) => Some(&files.0),
            Source::Module(_) | Source::Pieces(_) | Source::Interface => None,
        };

        let files = files.into_iter().flatten();
        files.map(|(suffix, files)| {
            (
                format!("{}{suffix}", self.name),
                files.first().unwrap_or(&EMPTY),
            )
        })
    }
}

impl Plugin for Library {
    fn root(&self) -> &str {
        &self.name
    }

    fn describe(&self) -> String {
        HOST.to_string()
    }

    fn at_hand(&self) -> bool {
        !matches!(self.source, Source::Interface)
    }

    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match (&self.source, name.strip_prefix(&self.name)) {
            (Source::Files(files), Some(suffix)) if files.0.contains_key(suffix) => {
                Ok(PluginModule::new(None, Vec::new(), ""))
            }
            _ => match self.header(name).zip(self.identity(name)) {
                Some((built, identity)) => Ok(PluginModule::new(Some(built), Vec::new(), identity)),
                None => Err("there is no such module".to_string()),
            },
        }
    }

    /// The identity covers the header too, so antt needn't ask for that while this stays the same.
    fn mark(&self, name: &str) -> Option<String> {
        self.identity(name)
    }

    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let Source::Pieces(Pieces { all, .. }) = &self.source else {
            return None;
        };
        let pieces = all.keys().filter(|it| **it != self.name);
        let children = Child::among(pieces.map(String::as_str), name).into_iter();
        Some(children.map(|it| Child::new(it.name, is_set_apart(&self.name))).collect())
    }

    fn fill<'t>(
        &self,
        name: &str,
        filling: Filling<'_, 't>,
        names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        match (self.generated_module(name), &self.source) {
            (Some(module), _) => replay(module, &self.roots, filling, names),
            (None, Source::Pieces(_)) => Ok(()),
            (None, _) => {
                let message = format!("`{name}` isn't a generated module");
                Err(Refusal::new(Span::default(), message))
            }
        }
    }

    fn build(&self, bracket: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(no_syntax(bracket))
    }

    fn format(&self, bracket: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(no_syntax(bracket))
    }
}

fn no_syntax(bracket: &Bracket<'_>) -> Refusal {
    let message = format!("`{}` exports no syntax", bracket.module);
    Refusal::new(bracket.whole, message)
}

/// The files of a library, by what follows the library's name in their modules' names.
pub struct Files(BTreeMap<String, Vec<File>>);

pub(crate) struct File {
    pub(crate) text: String,
    pub(crate) location_id: u32,
}

/// Stands in for a missing `Lib.antt`.
static EMPTY: File = File {
    text: String::new(),
    location_id: NO_LOCATION,
};

impl Default for Files {
    fn default() -> Files {
        Files(BTreeMap::from([(String::new(), Vec::new())]))
    }
}

impl Files {
    /// Adds the file at `path` within the library, like `Lib.antt` or `Lists/Sorted.antt`.
    pub fn add(&mut self, path: &str, text: &str, location_id: u32) {
        let path = path.strip_suffix(".antt").unwrap_or(path);
        let suffix = format!(".{}", path.replace('/', "."));
        let suffix = suffix.strip_suffix(".Lib").unwrap_or(&suffix);

        let text = text.to_string();
        self.0
            .entry(suffix.to_string())
            .or_default()
            .push(File { text, location_id });
    }

    /// Returns the modules that have two files, like `A.antt` and `A/Lib.antt`.
    pub(crate) fn duplicates(&self) -> impl Iterator<Item = &String> {
        let repeated = self.0.iter().filter(|(_, files)| files.len() > 1);
        repeated.map(|(suffix, _)| suffix)
    }
}
