// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a crate passes on of the contracts below it, so that a crate reads only its direct dependencies'.
//!
//! That is the part about the items in its interface, the order of thread locals, and all of their crates'
//! values and specs. It leaves out the standard library's crates, whose contracts every step is given whole.
//! An author can't import the specs that are only passed on.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

use super::Contracts;
use crate::code::antt_name;
use crate::headers::Headers;
use crate::hiding;
use crate::layouts::typing::in_declaration;
use crate::select::among;
use antt::{Module, Project};
use base::{IdVec, ItemId, ItemPath, Name};
use codegen::{Named, Unit};
use pool::Pool;
use statements::{Library, name_of};
use std::collections::{BTreeMap, BTreeSet};

/// A definition's name, with the id of the item that it is about, and whether it is a description.
pub(crate) type Owned = Named<bool>;

/// The libraries that are passed on in part.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Contracts,
    Descriptions,
    Mir,
}

const KINDS: [Kind; 3] = [Kind::Contracts, Kind::Descriptions, Kind::Mir];

impl Kind {
    #[never_panics]
    fn name(self) -> &'static str {
        match self {
            Kind::Contracts => "contracts",
            Kind::Descriptions => "descriptions",
            Kind::Mir => "mir",
        }
    }

    #[never_panics]
    fn library(self, krate: &str) -> ItemPath {
        match self {
            Kind::Contracts => Library::Contracts.path(krate),
            Kind::Descriptions => descriptions::library(krate),
            Kind::Mir => goals::Library::Mir.path(krate),
        }
    }

    #[never_panics]
    fn key(self, krate: &str, definition: &Name) -> ItemId {
        hiding::hash(&self.library(krate), definition)
    }
}

#[never_panics]
fn kind_of(definition: &Owned) -> Kind {
    if *definition.item() {
        Kind::Descriptions
    } else {
        Kind::Contracts
    }
}

/// Two libraries may use one name, so each is passed on by a module of its own.
#[never_panics]
fn passing_module(passer: &str, krate: &str, kind: Kind) -> ItemPath {
    ItemPath::root("RattlePassed")
        .child(passer)
        .child(krate)
        .child(kind.name())
}

/// A definition is about the item with the longest name that its own starts with.
#[never_panics]
pub(crate) fn list_definitions(
    headers: &Headers,
    generated: &mut Module,
    is_description: bool,
    owned: &mut Vec<Owned>,
) {
    let mut ids = BTreeMap::new();
    for id in headers.locations.keys() {
        if let Some(item) = headers.definitions.items().find(*id) {
            ids.insert(name_of(item.path()), *id);
        }
    }

    for definition in generated.take_definitions() {
        if let Some(id) = owner(&ids, definition.name.as_str()) {
            owned.push(Named::new(id, definition.name.clone(), is_description));
        }
        generated.add(definition);
    }
}

#[never_panics]
fn owner(ids: &BTreeMap<String, ItemId>, mut name: &str) -> Option<ItemId> {
    loop {
        if let Some(id) = ids.get(&String::from(name)) {
            return Some(*id);
        }
        name = name.rsplit_once("-")?.0;
    }
}

/// Has the project export what the crate passes on, and returns the rest of what is known of it.
pub(crate) fn pass_on(
    project: &mut Project,
    headers: &Headers,
    own: &Unit,
    below: &[Contracts],
    library: &[Name],
    pool: &Pool,
) -> Vec<Contracts>
    panics_only_if { AnttMayPanic }
{
    let kept = reached(headers, own, below, pool);
    let summarized = with_used(&kept, headers, below);

    let mut passed = Vec::new();
    for contracts in below {
        if !library.contains(&contracts.krate) {
            let part = contracts.only(&kept, &summarized, headers.definitions.krate());
            part.export(project, headers.definitions.krate());
            passed.push(part);
        }
    }
    passed
}

/// The items in the crate's interface, the hidden types, and all that the MIR of those or of its own names.
/// An impl brings the default methods that it leaves out, which no interface has.
#[never_panics]
fn reached(headers: &Headers, own: &Unit, below: &[Contracts], pool: &Pool) -> BTreeSet<ItemId> {
    let mut pending = Vec::new();
    for item in resolve::Interface::new(&headers.definitions, pool).items() {
        pending.push(item.id());
        if item.constant().is_some() {
            pending.push(lower::value_id(item.id()));
        }
    }
    for it in own.declarations() {
        in_declaration(it.item().get(), &mut pending);
    }
    for contracts in below {
        pending.extend_from_slice(contracts.hidden_types.as_slice());
    }

    let mut kept = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if kept.insert(id) {
            add_mentions(below, id, &mut pending);
            pending.append(&mut headers.definitions.items().inherited_methods(id));
        }
    }
    kept
}

/// Adds whatever any item uses, whose summary says what that uses in turn.
#[never_panics]
fn with_used(kept: &BTreeSet<ItemId>, headers: &Headers, below: &[Contracts]) -> BTreeSet<ItemId> {
    let mut users: Vec<ItemId> = headers.locations.keys().copied().collect();
    for contracts in below {
        users.extend(contracts.summaries.as_slice().iter().map(|it| it.id()));
    }

    let mut all = kept.clone();
    for user in users {
        all.extend(headers.summaries.used_by(user).iter().map(|it| it.id()));
    }
    all
}

#[never_panics]
fn add_mentions(below: &[Contracts], id: ItemId, pending: &mut Vec<ItemId>) {
    for contracts in below {
        if let Some(it) = contracts.declarations.declaration(id) {
            in_declaration(it.item().get(), pending);
        }
    }
}

impl Contracts {
    /// Adds a crate's contracts to a list that has each crate once, in place of any part of them.
    #[never_panics]
    pub fn add_to(self, all: &mut Vec<Contracts>) {
        let index = self.place_in(all);
        all[index] = self;
    }

    /// The same for a part that was passed on. Its definitions come with the crate that passed it on.
    #[never_panics]
    pub fn add_part_to(&self, all: &mut Vec<Contracts>) {
        let index = self.place_in(all);
        let known = &mut all[index];
        if !known.is_whole() {
            known.absorb(self);
        }
    }

    #[never_panics]
    pub(crate) fn is_whole(&self) -> bool {
        !self.fingerprints.is_empty()
    }

    /// Lets generated modules cite a part's definitions, whichever crates passed them on.
    pub(crate) fn gather(&self, project: &mut Project, step: &ItemPath)
        panics_only_if { AnttMayPanic }
    {
        project.mark_indirect(&Library::Specs.path(self.krate()));

        for kind in KINDS {
            let mut gathered = Module::new();
            for it in self.passers.as_slice() {
                if it.id() == kind.key(self.krate(), it.name()) {
                    let from = passing_module(it.item().as_str(), self.krate(), kind);
                    gathered.pass_on(&from, it.name());
                }
            }

            let path = step.child(self.krate()).child(kind.name());
            project.redirect(&kind.library(self.krate()), &path);
            project.add_module(path, gathered);
        }
    }

    #[never_panics]
    fn place_in(&self, all: &mut Vec<Contracts>) -> usize
        ensures { result < length all.new }
    {
        let count = all.len();
        for index in 0..count {
            if all.get(index).is_some_and(|it| it.krate() == self.krate()) {
                return index;
            }
        }
        all.push(self.only(&BTreeSet::new(), &BTreeSet::new(), ""));
        count
    }

    #[never_panics]
    fn absorb(&mut self, other: &Contracts) {
        self.declarations = Unit::new(
            Vec::new(),
            either(
                self.declarations.declarations(),
                other.declarations.declarations(),
            ),
        );
        self.summaries = IdVec::from_vec(either(
            self.summaries.as_slice(),
            other.summaries.as_slice(),
        ));
        self.definitions = IdVec::from_vec(either(
            self.definitions.as_slice(),
            other.definitions.as_slice(),
        ));
        self.passers = IdVec::from_vec(either(self.passers.as_slice(), other.passers.as_slice()));
        self.taking = IdVec::from_vec(either(self.taking.as_slice(), other.taking.as_slice()));
        self.private_fields = IdVec::from_vec(either(
            self.private_fields.as_slice(),
            other.private_fields.as_slice(),
        ));
        self.unvarying = IdVec::from_vec(either(
            self.unvarying.as_slice(),
            other.unvarying.as_slice(),
        ));
        self.rules = IdVec::from_vec(either(self.rules.as_slice(), other.rules.as_slice()));
    }

    #[never_panics]
    fn only(
        &self,
        kept: &BTreeSet<ItemId>,
        summarized: &BTreeSet<ItemId>,
        passer: &str,
    ) -> Contracts {
        let definitions = among(self.definitions.as_slice(), kept);
        let declarations = among(self.declarations.declarations(), kept);

        let mut keys = BTreeSet::new();
        for it in &definitions {
            keys.insert(kind_of(it).key(self.krate(), it.name()));
        }

        let mut part = Contracts {
            krate: self.krate.clone(),
            fingerprints: IdVec::new(),
            declarations: Unit::new(Vec::new(), declarations),
            summaries: IdVec::from_vec(among(self.summaries.as_slice(), summarized)),
            unstated: self.unstated.clone(),
            hidden_types: self.hidden_types.clone(),
            hidden_parts: self.hidden_parts.clone(),
            taking: IdVec::from_vec(among(self.taking.as_slice(), &keys)),
            definitions: IdVec::from_vec(definitions),
            passers: IdVec::new(),
            kinds: self.kinds.clone(),
            private_fields: IdVec::from_vec(among(self.private_fields.as_slice(), kept)),
            unvarying: IdVec::from_vec(among(self.unvarying.as_slice(), kept)),
            rules: IdVec::from_vec(among(self.rules.as_slice(), kept)),
            in_specs: self.in_specs.clone(),
            returned: IdVec::from_vec(self.returned().to_vec()),
            for_tests: IdVec::new(),
            claimed: self.claimed.clone(),
            specified: self.specified.clone(),
        };
        for kind in KINDS {
            for name in part.names(kind) {
                let key = kind.key(self.krate(), &name);
                part.passers.push(Named::new(key, name, Name::new(passer)));
            }
        }
        part
    }

    fn export(&self, project: &mut Project, passer: &str)
        panics_only_if { AnttMayPanic }
    {
        for kind in KINDS {
            let (library, path) = (
                kind.library(self.krate()),
                passing_module(passer, self.krate(), kind),
            );

            let mut passing = Module::new();
            for name in &self.names(kind) {
                passing.pass_on(&library, name);
            }
            project.export(&path);
            project.add_module(path, passing);
        }

        project.export(&Library::Values.path(self.krate()));
        project.export(&Library::Specs.path(self.krate()));
    }

    /// The definitions in one library.
    #[never_panics]
    fn names(&self, kind: Kind) -> Vec<Name> {
        let mut names = Vec::new();
        for it in self.definitions.as_slice() {
            if kind_of(it) == kind {
                names.push(it.name().clone());
            }
        }
        for it in self.declarations.declarations() {
            if kind == Kind::Mir {
                names.push(Name::new(&antt_name(it.name())));
            }
        }
        names
    }
}

/// A part has all of the entries with one id and name, or none.
#[never_panics]
fn either<T: Clone + Drop>(first: &[Named<T>], second: &[Named<T>]) -> Vec<Named<T>> {
    let mut known = BTreeSet::new();
    for it in first {
        known.insert((it.id(), it.name().clone()));
    }

    let mut all = first.to_vec();
    for it in second {
        if !known.contains(&(it.id(), it.name().clone())) {
            all.push(it.clone());
        }
    }
    all
}
