// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names that an author brings into scope for their snippets.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::mem;
use std::sync::Arc;

use crate::import_line::Brings;
use crate::import_line::Line;
use crate::import_line::free_words;
use crate::module::Module;
use crate::module::tactics_module;
use crate::project::Path;
use crate::term::Snippet;

/// Snippets and imports go by their location ids.
#[derive(Clone, Default, Hash)]
pub(crate) struct Imports {
    written: BTreeMap<u32, Line>,
    /// Each snippet's imports, in the order in which they were added.
    served: BTreeMap<u32, Vec<u32>>,
}

impl Imports {
    pub(crate) fn add_snippet(&mut self, snippet: u32) {
        self.served.entry(snippet).or_default();
    }

    pub(crate) fn refuse(&mut self, is_indirect: impl Fn(&Path) -> bool) {
        for line in self.written.values_mut() {
            if is_indirect(&line.from) {
                line.brings = Brings::Nothing;
            }
        }
    }

    /// Of an import of this module.
    pub(crate) fn location_id(&self, module: &Path) -> Option<u32> {
        let mut all = self.written.iter();
        all.find_map(|(id, line)| (line.from == *module).then_some(*id))
    }

    pub(crate) fn serving(&self, snippet: u32) -> impl Iterator<Item = (&u32, &Line)> {
        let all = self.served.get(&snippet).into_iter().flatten();
        all.filter_map(|import| self.written.get_key_value(import))
    }

    /// Those whose names it may use, by itself or through a later one's arguments.
    pub(crate) fn used_by(
        &self,
        snippet: &Snippet,
        is_hidden: impl Fn(&str) -> bool,
    ) -> BTreeMap<u32, &Line> {
        let (mut words, mut used) = (free_words(snippet).unwrap_or_default(), BTreeMap::new());
        words.retain(|word| !is_hidden(word));

        let serving = Vec::from_iter(self.serving(snippet.location_id));
        for (&id, line) in serving.into_iter().rev() {
            if line.may_be_used_by(&words) {
                words.extend(line.words.iter().cloned());
                used.insert(id, line);
            }
        }
        used
    }

    /// Whether a snippet may use a name that is imported at the logic's level.
    pub(crate) fn give_logic_level(&self, snippet: &Snippet) -> bool {
        let gives = |line: &Line| line.generics.contains(&snippet.level);
        self.serving(snippet.location_id).any(|it| gives(it.1))
            && self.used_by(snippet, |_| false).into_values().any(gives)
    }

    pub(crate) fn terms(&self) -> impl Iterator<Item = &Snippet> {
        self.written.values().flat_map(|it| &it.terms)
    }

    /// `snippets` has their new ids by the old, and `relocate` gives an import's.
    pub(crate) fn relocate(
        &mut self,
        snippets: &BTreeMap<u32, Vec<u32>>,
        mut relocate: impl FnMut(u32, &Line) -> u32,
    ) {
        let mut moved = BTreeMap::new();
        for (old, mut import) in mem::take(&mut self.written) {
            let new = relocate(old, &import);
            if let Some(terms) = &mut import.terms {
                terms.location_id = new;
            }
            moved.insert(old, new);
            self.written.insert(new, import);
        }

        for (old, imports) in mem::take(&mut self.served) {
            let imports = Vec::from_iter(imports.iter().filter_map(|it| moved.get(it)).copied());
            let new = snippets.get(&old).into_iter().flatten();
            self.served.extend(new.map(|&it| (it, imports.clone())));
        }
    }

    /// Those that serve these snippets.
    pub(crate) fn only_for(&self, snippets: impl Iterator<Item = u32>) -> Imports {
        let mut kept = Imports::default();
        for snippet in snippets {
            let serving = Vec::from_iter(self.serving(snippet));
            let ids = serving.iter().map(|(id, _)| **id);
            kept.served.insert(snippet, ids.collect());
            for (id, import) in serving {
                kept.written.entry(*id).or_insert_with(|| import.clone());
            }
        }
        kept
    }
}

impl Module {
    /// Puts what an author's import brings in a snippet's scope. It does nothing unless one of the module's
    /// snippets has the location id `snippet`, and `names_in_import` can read the text.
    ///
    /// `generics` has those that its arguments name, with spaces between: a level's name, or a binder that
    /// has an identity.
    pub fn import_line(&mut self, snippet: u32, text: &str, generics: &str, location_id: u32) {
        let Imports { written, served } = Arc::make_mut(&mut self.authors_imports);
        let Some(imports) = served.get_mut(&snippet) else {
            return;
        };

        if let Entry::Vacant(entry) = written.entry(location_id) {
            let Some(line) = Line::read(text) else { return };
            self.imports.entry(line.from.clone()).or_default();
            self.imports.entry(tactics_module()).or_default();
            let generics = generics.split_whitespace().map(String::from).collect();
            entry.insert(Line { generics, ..line });
        }
        if !imports.contains(&location_id) {
            imports.push(location_id);
        }
    }
}
