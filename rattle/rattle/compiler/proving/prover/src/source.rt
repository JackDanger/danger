// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's text, as it was compiled. What its macros wrote counts as more files, after the modules' own.

ghost { from Rattle.std.specs.Collections.BTree use entries, values };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Computed;
use antt::Location;
use base::{ItemId, Name, SourceFile, Span, checked};
use expansion::Binding;
use resolve::Expansion;
use std::collections::BTreeMap;
use std::sync::Arc;
use syntax::{KeptItem, ParsedFile};

/// A location's file is an index into `files`.
#[derive(Drop)]
pub struct Crate<'a> {
    pub(crate) name: &'a str,
    pub(crate) computed: Computed,
    files: Vec<File>,
    /// The file of each module, and of each expansion outside a body.
    numbers: BTreeMap<ItemId, u32>,
    /// A function whose body calls a macro has a second file, in which those calls are replaced.
    bodies: BTreeMap<ItemId, u32>,
    ghost has_bodies: { All (λ number. number < length files) (values (entries bodies)) },
}

#[derive(Drop)]
pub(crate) struct File {
    id: ItemId,
    parsed: Arc<ParsedFile>,
    items: Vec<(ItemId, KeptItem)>,
    expansion: Option<Expansion>,
    /// For each line of an expansion, the line of a module that led to it.
    lines: Vec<usize>,
}

impl<'a> Crate<'a> {
    ghost { from Rattle.prover.specs.Internal.Files use AreIn, IsIn };

    #[never_panics]
    pub fn new(name: &'a str, computed: Computed) -> Self {
        Crate {
            name,
            computed,
            files: Vec::new(),
            numbers: BTreeMap::new(),
            bodies: BTreeMap::new(),
        }
    }

    /// The root comes first.
    #[never_panics]
    pub fn add_module(
        &mut self,
        id: ItemId,
        parsed: Arc<ParsedFile>,
        items: Vec<(ItemId, KeptItem)>,
    ) {
        self.numbers.insert(id, self.file_count());
        self.files.push(File {
            id,
            parsed,
            items,
            expansion: None,
            lines: Vec::new(),
        });
    }

    /// It comes after the file that led to it.
    #[never_panics]
    pub fn add_expansion(&mut self, expansion: Expansion, items: Vec<(ItemId, KeptItem)>) {
        self.numbers.insert(expansion.id, self.file_count());
        self.push(expansion, items);
    }

    /// Its id is its function's.
    #[never_panics]
    pub fn add_body(&mut self, expansion: Expansion) {
        let (id, number) = (expansion.id, self.file_count());
        self.push(expansion, Vec::new());
        self.bodies.insert(id, number);
    }

    #[never_panics]
    fn push(&mut self, expansion: Expansion, items: Vec<(ItemId, KeptItem)>)
        ensures files { length self.new.files ≡ length self.old.files + 1 }
        ensures bodies { self.new.bodies ≡ self.old.bodies }
    {
        let (parsed, lines) = (expansion.file.clone(), self.lines_of(&expansion));
        self.files.push(File {
            id: expansion.id,
            parsed,
            items,
            expansion: Some(expansion),
            lines,
        });
    }

    #[never_panics]
    pub fn file_count(&self) -> u32
        ensures { result ≡ length self.now.files }
    {
        checked::to_u32(self.files.len())
    }

    #[never_panics]
    pub(crate) fn file(&self, number: u32) -> Option<&File> {
        self.files.get(number as usize)
    }

    #[never_panics]
    pub(crate) fn file_at(&self, number: u32) -> &File
        requires { number < length self.now.files }
    {
        &self.files[number as usize]
    }

    #[never_panics]
    pub(crate) fn no_locations(&self) -> BTreeMap<ItemId, Location>
        ensures { AreIn self.now result }
    {
        BTreeMap::new()
    }

    #[never_panics]
    pub(crate) fn find_in(
        &self,
        locations: &BTreeMap<ItemId, Location>,
        id: ItemId,
    ) -> Option<Location>
        requires { AreIn self.now locations.now }
        ensures { IfSome result (IsIn self.now) }
    {
        Some(*locations.get(&id)?)
    }

    #[never_panics]
    pub(crate) fn add_to(
        &self,
        locations: &mut BTreeMap<ItemId, Location>,
        id: ItemId,
        location: Location,
    )
        requires all { AreIn self.now locations.old }
        requires location { IsIn self.now location }
        ensures { AreIn self.now locations.new }
    {
        locations.insert(id, location);
    }

    /// The file that the spans of a function's body are in.
    #[never_panics]
    pub(crate) fn file_of_body(&self, function: ItemId, header: Location) -> u32
        ensures { header.file < length self.now.files → result < length self.now.files }
    {
        match self.bodies.get(&function) {
            Some(number) => *number,
            None => header.file(),
        }
    }

    #[never_panics]
    pub(crate) fn items(&self) -> Vec<resolve::Location<'_>>
        ensures { All (λ it. it.file < length self.now.files) result }
    {
        let mut all = Vec::new();
        for file in 0..self.files.len() {
            for (id, written) in &self.files[file].items {
                let (id, item) = (*id, written.item());
                all.push(resolve::Location {
                    id,
                    file,
                    source: self.files[file].id,
                    item,
                    origin: written.borrowed(),
                });
            }
        }
        all
    }

    #[never_panics]
    pub(crate) fn has_bindings(&self) -> bool {
        self.files.iter().any(
            |file| matches!(&file.expansion, Some(it) if !it.origins.bindings().is_empty()),
        )
    }

    /// Those of the antt text that this location starts in. A later expansion may have copied that text.
    #[never_panics]
    pub(crate) fn bindings_at(&self, mut location: Location) -> Vec<Binding> {
        let mut found = Vec::new();
        while found.is_empty()
            && let Some(file) = self.file(location.file())
            && let Some(expansion) = &file.expansion
            && let Some(outer) = self.place_in_parent(expansion, location.span())
        {
            for binding in expansion.origins.bindings() {
                if matches!(location.span().start().checked_sub(binding.span.start()), Some(offset) if offset < binding.span.len())
                {
                    found.push(binding.clone());
                }
            }
            location = outer;
        }
        found
    }

    /// The item that led to this file, if it is an expansion.
    #[never_panics]
    pub(crate) fn origin_of(&self, number: u32) -> Option<Location> {
        let expansion = self.file(number)?.expansion.as_ref()?;
        let parent = *self.numbers.get(&expansion.parent)?;
        Some(Location::new(parent, expansion.span))
    }

    #[never_panics]
    fn place_in_parent(&self, expansion: &Expansion, span: Span) -> Option<Location> {
        let parent = *self.numbers.get(&expansion.parent)?;
        Some(Location::new(parent, expansion.place(span)))
    }

    // The rest is only for messages.

    /// Moves a location in an expansion to the module that led to it.
    #[never_panics]
    pub fn place(&self, mut location: Location) -> Location {
        while let Some(file) = self.file(location.file())
            && let Some(expansion) = &file.expansion
            && let Some(outer) = self.place_in_parent(expansion, location.span())
        {
            location = outer;
        }
        location
    }

    #[never_panics]
    fn lines_of(&self, expansion: &Expansion) -> Vec<usize> {
        let text = expansion.file.source().as_str().as_bytes();
        let (mut lines, mut last, mut line) = (Vec::new(), None, 0);
        for end in 0..=text.len() {
            if end < text.len() && text[end] != b'\n' {
                continue;
            }
            let outer = self.place_in_parent(expansion, Span::new(end as u32, 0));
            if outer != last {
                last = outer;
                line = outer.and_then(|it| self.line_at(it)).unwrap_or(0);
            }
            lines.push(line);
        }
        lines
    }

    #[never_panics]
    fn line_at(&self, location: Location) -> Option<usize> {
        let placed = self.place(location);
        Some(self.file(placed.file())?.source().line(0, placed.span()))
    }
}

impl File {
    #[never_panics]
    pub(crate) fn parsed(&self) -> &ParsedFile {
        &self.parsed
    }

    #[never_panics]
    pub(crate) fn source(&self) -> &SourceFile {
        self.parsed.source()
    }

    #[never_panics]
    pub fn input(&self) -> syntax::Input<'_> {
        self.parsed.file().input()
    }

    #[never_panics]
    pub(crate) fn lines(&self) -> &[usize] {
        &self.lines
    }

    /// Each macro that a body calls, and what it wrote. A body's file is one with no items.
    #[never_panics]
    pub(crate) fn macros(&self) -> &[(Name, Span)] {
        match &self.expansion {
            Some(expansion) if self.items.is_empty() => expansion.origins.macros(),
            _ => &[],
        }
    }
}
