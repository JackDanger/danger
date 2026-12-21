// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Collecting a crate's files in parallel, one depth at a time.

use crate::collect::options::Dialect;
use crate::collect::{Collector, Declared, FileId, Kind, Source, Unread};
use crate::definitions::paths::Paths;
use crate::macros::{Defined, Site};
use crate::names::imports::Import;
use crate::names::{ExternCrate, Position};
use crate::resolver::Resolver;
use crate::{Diagnostic, Error};
use base::{ItemId, Span};
use pool::Pool;
use std::collections::HashMap;
use types::FullName;

/// What one file has, apart from its names.
#[derive(Drop)]
pub(crate) struct Collected<'s> {
    order: Order,
    stretches: Vec<Stretch<'s>>,
    // These two are of the stretch that hasn't ended.
    pub(crate) declared: Vec<Declared<'s>>,
    pub(crate) imports: Vec<Import<'s>>,
    /// The hash of the last name in each import.
    pub(crate) imported: Vec<ItemId>,
    /// Each module that it declares, with its parent.
    pub(crate) modules: Vec<(FullName, ItemId)>,
    /// The same for those whose files are left out. Such a file is still known by that id.
    pub(crate) left_out: Vec<(FullName, ItemId)>,
    /// Those with braces, if this is an expansion.
    pub(crate) expanded: Vec<ItemId>,
    /// The same as `modules`, for its bodies' blocks.
    pub(crate) blocks: Vec<(FullName, ItemId)>,
    /// Where each of those is in the file.
    pub(crate) block_spans: Vec<(ItemId, Span)>,
    /// Each path like `app::item-2`.
    pub(crate) counts: Vec<FullName>,
    pub(crate) submodules: Vec<Submodule<'s>>,
    pub(crate) unread: Vec<Unread>,
    /// Each module that picks its own dialect.
    pub(crate) dialects: Vec<(ItemId, Dialect)>,
    pub(crate) prelude: Option<(ItemId, Span)>,
    /// The outermost block of each impl's member that has items, with that impl.
    pub(crate) in_impls: Vec<(ItemId, ItemId)>,
    pub(crate) crates: Vec<ExternCrate>,
    /// Each module that says `#[macro_use]`.
    pub(crate) open: Vec<ItemId>,
    pub(crate) macros: Vec<Defined<'s>>,
    pub(crate) sites: Vec<Site<'s>>,
    pub(crate) path_counts: HashMap<String, u32>,
    pub(crate) errors: Vec<Diagnostic>,
}

impl<'s> Collected<'s> {
    pub(crate) fn new(order: Order, items: usize) -> Self {
        Collected {
            order,
            stretches: Vec::new(),
            declared: Vec::with_capacity(items),
            imports: Vec::new(),
            imported: Vec::new(),
            modules: Vec::new(),
            left_out: Vec::new(),
            expanded: Vec::new(),
            blocks: Vec::new(),
            block_spans: Vec::new(),
            counts: Vec::new(),
            submodules: Vec::new(),
            unread: Vec::new(),
            dialects: Vec::new(),
            prelude: None,
            in_impls: Vec::new(),
            crates: Vec::new(),
            open: Vec::new(),
            macros: Vec::new(),
            sites: Vec::new(),
            path_counts: HashMap::new(),
            errors: Vec::new(),
        }
    }

    /// Gives the key that a submodule after it sorts by.
    pub(crate) fn end_stretch(&mut self) -> Order {
        let mut order = self.order.clone();
        order.push(self.stretches.len());
        let declared = std::mem::replace(&mut self.declared, Vec::new());
        let imports = std::mem::replace(&mut self.imports, Vec::new());
        self.stretches.push(Stretch {
            order: order.clone(),
            declared,
            imports,
        });
        order
    }
}

/// The number of a stretch in each file from the root down. These sort into written order.
type Order = Vec<usize>;

/// The part of a file up to a `mod name;`, or up to its end.
#[derive(Drop)]
struct Stretch<'s> {
    order: Order,
    declared: Vec<Declared<'s>>,
    imports: Vec<Import<'s>>,
}

/// Each source after its index, by its module.
pub(crate) type Files<'s> = HashMap<ItemId, (FileId, Source<'s>)>;

/// Either those that macros may lead to, or the others.
pub(crate) fn by_module<'s>(sources: &[Source<'s>], are_uncertain: bool) -> Files<'s> {
    let mut files = HashMap::with_capacity(sources.len());
    for index in 0..sources.len() {
        let source = &sources[index];
        if source.is_uncertain == are_uncertain {
            files.insert(source.module(), (source.at(index), *source));
        }
    }
    files
}

/// A `mod name;`, and where it comes in its parent's file.
#[derive(Drop)]
pub(crate) struct Submodule<'s> {
    pub(crate) path: FullName,
    pub(crate) file: FileId,
    pub(crate) offset: u32,
    pub(crate) source: Source<'s>,
    pub(crate) order: Order,
}

#[derive(Drop)]
pub(crate) struct Tree<'s> {
    /// The expansions' come last.
    stretches: Vec<Stretch<'s>>,
    /// These are kept only to be freed in parallel.
    files: Vec<Collected<'s>>,
    /// Those that are yet to be expanded.
    pub(crate) sites: Vec<Site<'s>>,
    /// The paths that are taken in each module that has a site.
    path_counts: HashMap<String, u32>,
}

impl<'s> Tree<'s> {
    /// Each with its kind, in the order that they would have in one file.
    pub(crate) fn declared(&self) -> Vec<(Kind, &Declared<'s>)> {
        let mut all = Vec::new();
        for stretch in &self.stretches {
            for entry in &stretch.declared {
                all.push((entry.kind, entry));
            }
        }
        all
    }

    pub(crate) fn imports(&self) -> Vec<&Import<'s>> {
        let mut all = Vec::new();
        for stretch in &self.stretches {
            for import in &stretch.imports {
                all.push(import);
            }
        }
        all
    }

    pub(crate) fn free(self, pool: &Pool) {
        let Tree {
            stretches,
            files,
            ..
        } = self;
        parallel::drop_all(pool, stretches);
        parallel::drop_all(pool, files);
    }

    fn add_file(&mut self, mut file: Collected<'s>) {
        if !file.sites.is_empty() {
            self.sites.append(&mut file.sites);
            for (path, count) in file.path_counts.iter() {
                self.path_counts.insert(path.clone(), *count);
            }
        }
        self.stretches.append(&mut file.stretches);
        self.files.push(file);
    }
}

impl<'s> Resolver<'s> {
    /// Gives names to the items of a module's file and those below it.
    pub(crate) fn collect(
        &mut self,
        pool: &Pool,
        sources: &[Source<'s>],
        path: FullName,
    ) -> Tree<'s> {
        let (files, mut next) = (by_module(sources, false), Vec::new());
        match files.get(&path.id()).copied() {
            Some((file, source)) => next.push(Submodule {
                path,
                file,
                offset: 0,
                source,
                order: Vec::new(),
            }),
            None => self.report_at(None, Error::MissingModuleFile),
        }

        let mut tree = Tree {
            stretches: Vec::new(),
            files: Vec::new(),
            sites: Vec::new(),
            path_counts: HashMap::new(),
        };
        self.collect_below(pool, &files, next, &mut tree);
        tree.stretches
            .sort_by(|a, b| a.order.as_slice().cmp(&b.order.as_slice()));
        tree
    }

    /// Adds these modules' files, and those below them.
    pub(crate) fn collect_below(
        &mut self,
        pool: &Pool,
        files: &Files<'s>,
        mut next: Vec<Submodule<'s>>,
        tree: &mut Tree<'s>,
    ) {
        while !next.is_empty() {
            next = self.collect_depth(pool, files, &next, tree);
        }
    }

    /// Returns the modules at the next depth.
    fn collect_depth(
        &mut self,
        pool: &Pool,
        files: &Files<'s>,
        modules: &[Submodule<'s>],
        tree: &mut Tree<'s>,
    ) -> Vec<Submodule<'s>> {
        let definitions = &self.definitions;
        let found = pool.map(modules, |it| {
            (
                it.file,
                Collector::run(files, definitions, it, HashMap::new()),
            )
        });

        let (mut next, mut bindings) = (Vec::new(), Vec::with_capacity(modules.len()));
        for (index, (mut file, own)) in found {
            if !self.add_modules(index, &file) {
                file.submodules.clear();
            }
            self.add_macros(index, std::mem::replace(&mut file.macros, Vec::new()));
            next.append(&mut file.submodules);
            tree.add_file(file);
            bindings.push(own);
        }
        if !self.definitions.names_mut().bind_all(bindings) {
            self.report_at(None, Error::IdCollision);
        }
        next
    }

    /// Returns each `mod name;` in it.
    pub(crate) fn collect_expansion(
        &mut self,
        files: &Files<'s>,
        source: Source<'s>,
        file: FileId,
        path: FullName,
        tree: &mut Tree<'s>,
        blocks: &mut Vec<(ItemId, usize, Span)>,
    ) -> Vec<Submodule<'s>> {
        let module = Submodule {
            path,
            file,
            offset: 0,
            source,
            order: Vec::new(),
        };
        let taken = std::mem::replace(&mut tree.path_counts, HashMap::new());
        let (mut found, bindings) = Collector::run(files, &self.definitions, &module, taken);
        std::mem::swap(&mut tree.path_counts, &mut found.path_counts);

        if !self.add_modules(file, &found) {
            found.submodules.clear();
        }
        for &(block, span) in &found.block_spans {
            blocks.push((block, file.index, span));
        }
        if let Err(error) = self.definitions.names_mut().bind_each(vec![bindings]) {
            self.report(file, Err((Span::new(0, 0), error)));
        }
        self.add_macros(file, std::mem::replace(&mut found.macros, Vec::new()));
        tree.sites.append(&mut found.sites);
        tree.stretches.append(&mut found.stretches);
        self.unread.append(&mut found.unread);
        std::mem::replace(&mut found.submodules, Vec::new())
    }

    /// It is false if one of them has the id of another path.
    fn add_modules(&mut self, index: FileId, file: &Collected<'s>) -> bool {
        self.report_all(&file.errors);

        let paths = &mut self.definitions.paths;
        if !claim_all(paths, &file.modules)
            || !claim_all(paths, &file.left_out)
            || !claim_all(paths, &file.blocks)
            || !file.counts.iter().all(|it| paths.claim(it))
        {
            self.report(index, Err((Span::new(0, 0), Error::IdCollision)));
            return false;
        }

        for (path, parent) in &file.modules {
            self.definitions.names_mut().add_module(path, *parent);
        }
        self.definitions.names_mut().note_expanded(&file.expanded);
        for (path, parent) in &file.blocks {
            self.definitions.names_mut().add_block(path, *parent);
        }
        for &(module, dialect) in &file.dialects {
            self.definitions.pick_dialect(module, dialect);
        }
        self.definitions
            .names_mut()
            .add_impls_around(&file.in_impls);
        self.definitions.names_mut().add_extern_crates(&file.crates);
        for &module in &file.open {
            self.definitions.names_mut().open_macros(module);
        }
        for it in &file.submodules {
            self.definitions.names_mut().place_source(
                it.file.index,
                Position::new(index, Span::new(it.offset, 0)),
            );
        }
        for &hash in &file.imported {
            self.definitions.names_mut().note_import(hash);
        }

        if let Some((module, span)) = file.prelude {
            match self.definitions.names().prelude() {
                Some(_) => self.report(index, Err((span, Error::DuplicateLangItem))),
                None => self.definitions.names_mut().set_prelude(module),
            }
        }
        true
    }
}

fn claim_all(paths: &mut Paths, modules: &[(FullName, ItemId)]) -> bool {
    for (path, _) in modules {
        if !paths.claim(path) {
            return false;
        }
    }
    true
}
