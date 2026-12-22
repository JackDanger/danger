// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names that an author brings into scope for their snippets.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::positions::strings;
use crate::{Location, facade};
use base::{ItemPath, Name};

/// A variable or a withheld name hides what it brings. Any other meaning of the name is an error,
/// unless both are constructors.
#[derive(Clone, Drop)]
pub struct Import {
    /// One import, in antt's syntax.
    pub text: String,
    pub path: ItemPath,
    /// An application to its arguments, unless those are only levels.
    pub terms: String,
    /// What its arguments name.
    pub words: Vec<String>,
    /// Of a snippet's variables and levels, its terms can name only these.
    pub generics: Vec<String>,
    /// It serves each snippet that starts here.
    pub scope: Location,
    /// Where its errors are reported.
    pub location: Location,
}

impl Import {
    /// The text can't have a glob, a nested group or a mark such as `pub`.
    #[partial]
    pub fn read(text: String, scope: Location, location: Location) -> Option<Import>
        panics_only_if { AnttMayPanic }
    {
        let mut names = strings(&facade::names_in_import(&text)).into_iter();
        let path = ItemPath::new(names.next()?.split('.').map(Name::new).collect());
        Some(Import {
            text,
            path,
            terms: names.next()?,
            words: names.collect(),
            generics: Vec::new(),
            scope,
            location,
        })
    }

    /// What a snippet's path stands for, if this brings its first name.
    #[partial]
    pub fn whole_path(&self, path: &str) -> Option<String>
        panics_only_if { AnttMayPanic }
    {
        strings(&facade::whole_paths(&self.text, path)).pop()
    }

    pub(crate) fn is_from(&self, library: &ItemPath) -> bool {
        let (own, mut index) = (self.path.names(), 0usize);
        for name in library.names() {
            if !own.get(index).is_some_and(|it| *it == *name) {
                return false;
            }
            index = index.saturating_add(1);
        }
        true
    }
}
