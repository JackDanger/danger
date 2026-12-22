// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the definitions of some generated libraries that a project can do without.

use crate::module::Definition;
use crate::{Fields, Module, Subterms, Term};
use base::{ItemPath, Name};
use limits::DEFINITIONS_PER_TASK;
use parallel::{concat, cuts};
use pool::Pool;
use std::collections::{BTreeMap, BTreeSet};

/// A name, with its library's position. A word of a text has none, since it may be any library's.
type Mention = (Name, Option<usize>);

/// What terms cite in these libraries, and every word of the texts.
#[derive(Drop)]
pub struct Mentions {
    libraries: Vec<ItemPath>,
    found: BTreeSet<Mention>,
    /// What each name in the libraries mentions in turn.
    next: BTreeMap<Mention, Vec<Mention>>,
}

impl Mentions {
    pub fn within(libraries: Vec<ItemPath>) -> Self {
        Mentions {
            libraries,
            found: BTreeSet::new(),
            next: BTreeMap::new(),
        }
    }

    /// They are of another library.
    #[partial]
    #[never_panics]
    pub fn add_definitions(&mut self, definitions: &[Definition], pool: &Pool) {
        for mentioned in self.in_each(definitions, pool) {
            self.found.extend(mentioned);
        }
    }

    pub(crate) fn add_text(&mut self, text: &str) {
        add_words(text, &mut self.found);
    }

    /// The definitions of one of the libraries count only once they are mentioned.
    #[partial]
    #[never_panics]
    pub(crate) fn add_module(&mut self, library: &ItemPath, module: &Module, pool: &Pool) {
        let mut named = BTreeSet::new();
        for (path, name) in module.passed_on().iter().chain(module.unfolded()) {
            self.cite(path, name, &mut named);
        }
        if let Some((path, name)) = module.instance() {
            self.cite(path, name, &mut named);
        }
        self.found.extend(named);

        let Some(position) = self.position_of(library) else {
            return self.add_definitions(module.definitions(), pool);
        };
        let all = self.in_each(module.definitions(), pool);
        for (definition, mentioned) in module.definitions().iter().zip(all) {
            let own = (definition.name.clone(), Some(position));
            for constructor in constructors_of(&definition.body) {
                self.lead((constructor, Some(position)), vec![own.clone()]);
            }
            self.lead(own, mentioned.into_iter().collect());
        }
    }

    /// Adds all that the mentioned definitions mention, once every module is there.
    #[partial]
    #[never_panics]
    pub(crate) fn close(&mut self) {
        let mut pending = Vec::new();
        for it in &self.found {
            pending.push(it.clone());
        }
        while let Some(it) = pending.pop() {
            if it.1.is_none() {
                for position in 0..self.libraries.len() {
                    pending.push((it.0.clone(), Some(position)));
                }
            }
            if let Some(mut more) = self.next.remove(&it) {
                pending.append(&mut more);
            }
            self.found.insert(it);
        }
    }

    /// Takes the others out of a library, and returns them.
    pub(crate) fn keep_in(&self, library: &ItemPath, module: &mut Module) -> Vec<Definition> {
        let mut unused = Vec::new();
        if let Some(position) = self.position_of(library) {
            for definition in module.take_definitions() {
                if self
                    .found
                    .contains(&(definition.name.clone(), Some(position)))
                {
                    module.add(definition);
                } else {
                    unused.push(definition);
                }
            }
        }
        unused
    }

    fn lead(&mut self, from: Mention, mut to: Vec<Mention>) {
        self.next.entry(from).or_insert(Vec::new()).append(&mut to);
    }

    #[partial]
    #[never_panics]
    fn in_each(&self, definitions: &[Definition], pool: &Pool) -> Vec<BTreeSet<Mention>> {
        concat(pool.map(
            &cuts(definitions.len(), DEFINITIONS_PER_TASK),
            |cut|
                requires { cut.now.end ≤ length definitions.now }
            { self.in_these(cut.within(definitions)) },
        ))
    }

    #[partial]
    #[never_panics]
    fn in_these(&self, definitions: &[Definition]) -> Vec<BTreeSet<Mention>> {
        let mut all = Vec::new();
        for definition in definitions {
            let mut found = BTreeSet::new();
            self.add_term(&definition.ty, &mut found);
            self.add_term(&definition.body, &mut found);
            all.push(found);
        }
        all
    }

    #[partial]
    #[never_panics]
    fn add_term(&self, term: &Term, found: &mut BTreeSet<Mention>) {
        for subterm in Subterms::of(term) {
            match subterm {
                Term::Global(path, name) | Term::GlobalAt(path, name, _) => {
                    self.cite(path, name, found)
                }
                Term::Cases(path, fields) => {
                    for constructor in &names_of(fields) {
                        self.cite(path, constructor, found);
                    }
                }
                Term::Snippet(snippet) => add_words(snippet.text(), found),
                _ => {}
            }
        }
    }

    fn cite(&self, library: &ItemPath, name: &Name, found: &mut BTreeSet<Mention>) {
        if let Some(position) = self.position_of(library) {
            found.insert((name.clone(), Some(position)));
        }
    }

    fn position_of(&self, library: &ItemPath) -> Option<usize> {
        self.libraries
            .iter()
            .position(|it| it.id() == library.id() && *it == *library)
    }
}

/// It cuts wherever antt ends a name.
fn add_words(text: &str, found: &mut BTreeSet<Mention>) {
    for word in text.split(|it: char| " \t\r\n(){}⦃⦄.;,@\"«»".contains(it)) {
        if !word.is_empty() {
            found.insert((Name::new(word), None));
        }
    }
}

#[partial]
#[never_panics]
fn constructors_of(mut body: &Term) -> Vec<Name> {
    while let Term::Lambda(_, inner) = body {
        body = inner;
    }
    match body {
        Term::Data(fields) => names_of(fields),
        _ => Vec::new(),
    }
}

#[partial]
#[never_panics]
fn names_of(mut fields: &Fields) -> Vec<Name> {
    let mut names = Vec::new();
    while let Fields::Field(name, _, rest) = fields {
        names.push(name.clone());
        fields = rest;
    }
    names
}
