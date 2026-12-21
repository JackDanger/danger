// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binding the names of impls, and finding those that each module imports.
//!
//! Several impls may share a name, which is bound to the first of them.

use super::Resolver;
use crate::collect::{Declared, Kind, bind, visibility};
use crate::definitions::index::{Ids, or_empty, push};
use crate::error::Outcome;
use crate::names::imports::Import;
use crate::names::{Binding, Namespace, Target};
use crate::{Definitions, Error, Feature, ImplError};
use base::ItemId;
use parallel::cheap_tasks;
use pool::Pool;
use std::collections::HashMap;
use syntax::{Ident, ItemKind};
use types::Visibility;

/// What headers need to know before the impls themselves are resolved.
#[derive(Drop)]
pub(crate) struct ImplNames {
    /// The crate's own, by the first with each name.
    namesakes: HashMap<ItemId, Ids>,
    /// By module.
    imported: HashMap<ItemId, Ids>,
}

impl ImplNames {
    pub(crate) fn new() -> Self {
        ImplNames {
            namesakes: HashMap::new(),
            imported: HashMap::new(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.namesakes.is_empty() && self.imported.is_empty()
    }
}

impl Definitions {
    /// If a name of impls is bound to this id, those impls.
    pub(crate) fn namesakes(&self, first: ItemId) -> &[ItemId] {
        match self.items().find(first) {
            Some(item) => item.namesakes(),
            None => or_empty(self.impl_names.namesakes.get(&first)),
        }
    }

    /// Whether a binding from `first` on imports a name of impls.
    pub(crate) fn imports_impls(&self, first: usize) -> bool {
        !bindings_of_impls(self, first).is_empty()
    }

    #[inline]
    pub(crate) fn imported_impls(&self, module: ItemId) -> &[ItemId] {
        if self.impl_names.imported.is_empty() {
            return &[];
        }
        or_empty(
            self.impl_names
                .imported
                .get(&self.names().named_module(module)),
        )
    }
}

impl<'s> Resolver<'s> {
    /// This waits until macros are expanded, since each call may write one impl of a name.
    pub(super) fn bind_impl_names(&mut self, declared: &[(Kind, &Declared<'s>)]) {
        for &(kind, entry) in declared {
            if matches!(kind, Kind::Impl | Kind::NegativeImpl)
                && let Some(name) = written_name(entry.item)
            {
                let outcome = bind_impl_name(&mut self.definitions, entry, name);
                self.report(entry.file, outcome);
            }
        }
    }

    /// The imports made the bindings from `first` on.
    pub(super) fn import_impls(&mut self, imports: &[&Import<'s>], first: usize) {
        for binding in bindings_of_impls(&self.definitions, first) {
            if self.definitions.names().is_block(binding.parent) {
                self.refuse_import(imports, &binding);
            } else {
                add_imported(&mut self.definitions, binding.parent, binding.target.id());
            }
        }
    }

    fn refuse_import(&mut self, imports: &[&Import<'s>], binding: &Binding) {
        for &import in imports {
            if let Some(name) = import.name
                && import.module == binding.parent
                && name.as_str() == binding.name.as_str()
            {
                let error = Error::Unsupported(Feature::ImplImportInBody);
                self.report(import.file, Err((name.span(), error)));
            }
        }
    }
}

pub(crate) fn written_name<'s>(item: syntax::Item<'s>) -> Option<Ident<'s>> {
    match item.kind() {
        ItemKind::Impl(it) => it.name(),
        _ => None,
    }
}

fn bind_impl_name(
    definitions: &mut Definitions,
    entry: &Declared<'_>,
    name: Ident<'_>,
) -> Outcome<()> {
    let (module, id) = (entry.home.module, entry.path.id());
    let reach = visibility(definitions.names(), module, entry.item.visibility())?;

    let mut first = id;
    if let Some(earlier) = definitions
        .names()
        .get(module, name.as_str(), Namespace::Types)
        && !definitions.namesakes(earlier.target.id()).is_empty()
    {
        if earlier.visibility != reach {
            return Err((name.span(), Error::Impl(ImplError::UnlikeNamesake)));
        }
        first = earlier.target.id();
    }

    if first == id {
        bind(
            definitions.names_mut(),
            module,
            name,
            &[Namespace::Types],
            Target::Item(id),
            reach,
        )?;
    }
    push(&mut definitions.impl_names.namesakes, first, id);
    Ok(())
}

fn bindings_of_impls(definitions: &Definitions, first: usize) -> Vec<Binding> {
    let mut found = Vec::new();
    for binding in definitions.names().added().get(first..).unwrap_or(&[]) {
        if binding.namespace == Namespace::Types
            && is_private(definitions, binding)
            && !definitions.namesakes(binding.target.id()).is_empty()
        {
            found.push(binding.clone());
        }
    }
    found
}

/// A `pub use` only passes the name on.
fn is_private(definitions: &Definitions, binding: &Binding) -> bool {
    binding.visibility == Visibility::Within(definitions.names().named_module(binding.parent))
}

/// A module may import one name twice, under different aliases.
fn add_imported(definitions: &mut Definitions, module: ItemId, first: ItemId) {
    if definitions.imported_impls(module).contains(&first) {
        return;
    }
    for id in definitions.namesakes(first).to_vec() {
        push(&mut definitions.impl_names.imported, module, id);
    }
}

pub(super) fn has_name(entry: &Declared<'_>) -> bool {
    written_name(entry.item).is_some()
}

/// The entries that have a name or forms to read.
pub(super) fn marked_among<'d, 's>(
    pool: &Pool,
    declared: &[(Kind, &'d Declared<'s>)],
) -> Vec<(Kind, &'d Declared<'s>)> {
    let mut all = Vec::new();
    for mut some in pool.map(&cheap_tasks(pool, declared), |task| marked_in(task)) {
        all.append(&mut some);
    }
    all
}

fn marked_in<'d, 's>(declared: &[(Kind, &'d Declared<'s>)]) -> Vec<(Kind, &'d Declared<'s>)> {
    let mut found = Vec::new();
    for &(kind, entry) in declared {
        if is_marked(kind, entry) {
            found.push((kind, entry));
        }
    }
    found
}

fn is_marked(kind: Kind, entry: &Declared<'_>) -> bool {
    match kind {
        Kind::Function => false,
        Kind::Impl | Kind::NegativeImpl => has_name(entry),
        _ => super::forms::has_forms(entry),
    }
}
