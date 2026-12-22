// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a type's private fields out of its crate's contracts.
//!
//! A struct with an `impl Model` shows only its values, but reading one off a model takes its fields. So
//! its reader becomes a *hidden part*: a record that each definition which mentions the type takes as an
//! instance. Other crates are proved for any reader. Its own crate and the verdict supply the real one,
//! and there everything computes to what `statements` made.
//!
//! The `agrees` of an `impl Owns` is a hidden part too, since its proof is in `proofs/`. Even its own crate
//! takes that one as an instance, and only the verdict supplies it. So is a reader's law
//! (`contracts/reader_laws.rt`).
//!
//! `Hiding::add`, `add_on` and `rewrite_on` rewrite the descriptions, their checks and the goals, so every
//! contract and the verdict trust them to lose and change nothing else.

mod taking;
mod visitors;

use crate::constants::restated_name;
use crate::generated::tactics::is_ruleset;
use antt::{Definition, Fields, Level, Module, Project, Subterms, Term};
use base::{IdVec, ItemId, ItemIndex, ItemPath, Name, hash_with};
use codegen::Named;
use goals::{Library, linking};
use pool::Pool;
use statements::{LawKind, Stated, logic, part_name};
use std::collections::{BTreeMap, BTreeSet};
use types::{
    Access, ClosedItems, Head, Item, ItemKind, ItemRef, KindRef, LangItem, Origin, ProofView,
    Table, Ty,
};

/// A type's definitions that other crates need, but only the types of.
const HIDDEN: [&str; 3] = ["read", "agrees", "kept_invariants"];

/// Those that other crates don't need, besides its constructors and whatever cites one of these.
const PRIVATE: [&str; 5] = [
    "cases",
    "holds",
    "invariant",
    "invariant-as-written",
    "variants",
];

/// A definition's name and library, in full.
type Key = Name;

/// A definition's hash and key, with the keys of the hidden parts that it takes.
pub type Taking = Named<IdVec<(), Name>>;

/// Like `Tally-read`.
#[derive(Drop)]
struct Part {
    krate: Name,
    name: Name,
    key: Key,
}

/// Some parts' numbers, in order.
type Numbers = Vec<usize>;

/// The hidden parts that one step knows, and the definitions that take them.
#[derive(Drop)]
pub struct Hiding {
    /// A part comes after those that it takes.
    parts: Vec<Part>,
    /// A part's is its position. A key that is taken and isn't yet among the parts has a greater one.
    numbers: BTreeMap<Key, usize>,
    taken: BTreeMap<Key, Numbers>,
    /// The hashes of the parts and of the definitions in `taken`. Most globals are neither, and this tells
    /// so without making their keys.
    hashes: ItemIndex,
    own: Option<Revealed>,
    /// The crates whose values it states again, each after the library of its private contracts.
    restated: Vec<(ItemPath, Name)>,
}

/// The crate whose real parts are known.
#[derive(Drop)]
struct Revealed {
    krate: Name,
    /// Its parts but for the laws, by number.
    real: BTreeMap<usize, Name>,
    laws: Vec<Name>,
    contracts: ItemPath,
    /// Those of its contracts' definitions that have moved.
    moved: BTreeSet<Name>,
    proofs: ItemPath,
    invariants: ItemPath,
    /// The parts that an author's proof takes.
    offered: Numbers,
    /// Those that a default tactic takes.
    named: Numbers,
    reader_laws: Vec<(usize, Numbers)>,
}

/// What `split` took out of a crate's contracts.
#[derive(Drop)]
pub struct Private {
    pub types: Vec<ItemId>,
    pub parts: Vec<Name>,
    /// Those of the parts that `proofs/` gives.
    pub laws: Vec<Name>,
    pub definitions: Module,
    moved: BTreeSet<Name>,
}

#[never_panics]
pub fn split(krate: &str, items: ClosedItems<'_>, stated: &mut Stated, pool: &Pool) -> Private {
    // An answer has to stay opaque even if it moves.
    crate::contracts::owed::seal(krate, &mut stated.contracts, pool);

    let marked = copied_or_shared(items);
    let library = statements::Library::Contracts.path(krate);

    let mut types = Vec::new();
    let (mut hidden, mut moved) = (BTreeSet::<Name>::new(), BTreeSet::<Name>::new());
    for item in items.get().all() {
        if let ItemKind::Type(definition) = item.kind()
            && stated.described.contains(&item.id())
            && !stated.reading_ends.contains(&item.id())
            && !stated.tied.contains(&item.id())
            && !marked.contains(&item.id())
            && can_hide(item, definition)
        {
            types.push(item.id());
            let named = |part: &str| Name::from_string(part_name(item.path(), part));
            hidden.extend(HIDDEN.iter().map(|part| named(part)));
            moved.extend(PRIVATE.iter().map(|part| named(part)));
            for variant in definition.variants() {
                moved.insert(named(&format!("make-{}", variant.name())));
                moved.insert(named(&format!("invariant-{}", variant.name())));
                moved.insert(named(&format!("invariant-{}-as-written", variant.name())));
            }
        }
    }
    types.sort_unstable();

    let mut private = Private {
        types,
        parts: assumed_laws(stated),
        laws: assumed_laws(stated),
        definitions: statements::module_for_clauses(krate),
        moved,
    };
    if private.types.is_empty() {
        return private;
    }

    let mut public = Vec::new();
    for definition in stated.contracts.take_definitions() {
        if hidden.contains(&definition.name) {
            private.hide(krate, definition, &mut public);
        } else {
            public.push(definition);
        }
    }

    private.move_citers(&library, &public, pool);
    for definition in public {
        if private.moved.contains(&definition.name) {
            private.definitions.add(definition);
        } else {
            stated.contracts.add(definition);
        }
    }
    private
}

/// The hidden parts that `statements` made.
#[never_panics]
pub fn assumed_laws(stated: &Stated) -> Vec<Name> {
    let mut names = Vec::new();
    for law in &stated.laws {
        if law.kind == LawKind::Agrees {
            names.push(law.name.clone());
        }
    }
    names
}

/// Other crates would lose a hidden type's `Copy`, and couldn't start a static with one. So one that is `Copy`,
/// or has a written `Sync`, isn't hidden.
#[never_panics]
fn copied_or_shared(items: ClosedItems<'_>) -> BTreeSet<ItemId> {
    let mut types = BTreeSet::new();
    for item in items.all() {
        if let Some(ty) = statements::copied_type(item) {
            types.insert(ty.id());
        }
        if let Some(ty) = given_sync_by(item) {
            types.insert(ty);
        }
    }
    types
}

#[never_panics]
fn given_sync_by(item: ItemRef<'_>) -> Option<ItemId> {
    let KindRef::Impl(it) = item.kind() else {
        return None;
    };
    let Head::Named(ty) = it.self_ty().head() else {
        return None;
    };
    let is_sync = it.trait_of()?.item().lang() == Some(LangItem::Sync);
    if is_sync && it.get().origin() == Origin::Written {
        Some(ty)
    } else {
        None
    }
}

/// One whose reader may need a `&mut`'s last value isn't hidden either.
#[never_panics]
fn can_hide(item: &Item, definition: &types::Definition) -> bool {
    let has_private_field = definition.variants().iter().any(|variant| variant
        .fields()
        .iter()
        .any(|field| !field.is_public()));

    item.is_public()
        && definition.proof_view() != ProofView::Custom
        && has_private_field
        && !may_hold_mut(item.table())
}

/// Any struct or enum with a lifetime counts.
#[never_panics]
fn may_hold_mut(table: &Table) -> bool {
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if !table.lifetimes_at(ty).is_empty()
            && !matches!(table.head_at(ty), Head::Reference(Access::Shared))
        {
            return true;
        }
    }
    false
}

impl Private {
    /// Leaves the definition's type, a record of one such, and the definition as that record's field.
    #[never_panics]
    fn hide(&mut self, krate: &str, definition: Definition, public: &mut Vec<Definition>) {
        let Definition {
            name,
            ty,
            body,
            location,
            signature,
            ..
        } = definition;
        let part = Part::new(krate, &name);

        let parameters = type_parameters(&ty);
        let is_large = name.as_str().ends_with("-kept_invariants");
        let sort = || match parameters {
            _ if is_large => Term::UniverseAboveLevel(1),
            0 => Term::Universe(0),
            _ => Term::Universe(1),
        };
        let only_field = |term: Term| Box::new(Fields::cons("it", term, Fields::Empty));

        let mut field = Term::project(
            quote::cite("RattleGenerated", "Terms", "the_instance").apply(part.cite("Hidden")),
            "it",
        );
        if name.as_str().ends_with("-read") {
            field = as_reader(field, parameters);
        } else if is_large {
            field = at_the_target(field);
        }

        let mut define = |name: Name, ty: Term, body: Term| {
            public.push(Definition {
                name,
                ty,
                body,
                is_opaque: false,
                location,
                signature: signature.clone(),
            })
        };
        define(part.named("Type"), sort(), ty);
        define(
            part.named("Hidden"),
            sort(),
            Term::Declared(only_field(part.cite("Type"))),
        );
        define(name.clone(), part.cite("Type"), field);

        self.definitions.set_signature(signature);
        self.definitions.define(
            name.as_str(),
            part.cite("Hidden"),
            Term::Record(only_field(body)),
            location,
        );
        self.parts.push(name);
    }

    #[never_panics]
    fn move_citers(&mut self, library: &ItemPath, definitions: &[Definition], pool: &Pool) {
        let citations = pool.map(definitions, |it| cited_in(library, it));
        let mut hashes = ItemIndex::new();
        for name in &self.moved {
            hashes.insert(hash(library, name), 0);
        }

        loop {
            let before = self.moved.len();
            for (definition, cited) in definitions.iter().zip(citations.iter()) {
                if cited.iter().any(|it| hashes.get(it.0).is_some() && self.moved.contains(&it.1)) {
                    hashes.insert(hash(library, &definition.name), 0);
                    self.moved.insert(definition.name.clone());
                }
            }
            if self.moved.len() == before {
                return;
            }
        }
    }
}

/// The names that it cites in a library, each after its hash.
#[never_panics]
fn cited_in(library: &ItemPath, definition: &Definition) -> BTreeSet<(ItemId, Name)> {
    let mut cited = BTreeSet::new();
    for term in Subterms::of(&definition.ty).chain(Subterms::of(&definition.body)) {
        if let Term::Global(other, name) | Term::GlobalAt(other, name, _) = term
            && is_same(other, library)
        {
            cited.insert((hash(library, name), name.clone()));
        }
    }
    cited
}

/// `λ D T .. ends. reader no_declarations T .. no_ends`. A size may depend on neither, and nobody could
/// show that of an unknown reader.
#[never_panics]
fn as_reader(reader: Term, parameters: usize) -> Term {
    let mut body = reader.apply(linking("no_declarations"));
    for parameter in 1..=parameters {
        body = body.apply(Term::Local(parameter));
    }

    body = Term::lambda("_", body.apply(logic("no_ends")));
    for _ in 0..=parameters {
        body = Term::lambda("_", body);
    }
    body
}

/// `λ D. kept (only_target D.target)`. A type's name has its kept invariants, and a thread local's is written
/// from just the target.
#[never_panics]
fn at_the_target(kept: Term) -> Term {
    let cells = ItemPath::root("RattleGenerated")
        .child("Statics")
        .child("Cells");
    let target = Term::project(Term::Local(0), "target");
    Term::lambda(
        "_",
        kept.apply(Term::global(&cells, "only_target").apply(target)),
    )
}

#[never_panics]
fn type_parameters(mut ty: &Term) -> usize {
    let mut count: usize = 0;
    while let Term::Pi(_, domain, codomain) = ty {
        if let Term::Universe(_) = &**domain {
            count = count.saturating_add(1);
        }
        ty = codomain;
    }
    count
}

impl Hiding {
    #[never_panics]
    pub fn new() -> Self {
        Hiding {
            parts: Vec::new(),
            numbers: BTreeMap::new(),
            taken: BTreeMap::new(),
            hashes: ItemIndex::new(),
            own: None,
            restated: Vec::new(),
        }
    }

    /// Adds a crate's hidden parts, and the definitions of its contracts that take any. It has to come before
    /// `reveal`, which keeps parts' numbers.
    #[never_panics]
    pub fn load(&mut self, krate: &str, parts: &[Name], taking: &[Taking]) {
        let (library, mut changes) = (statements::Library::Contracts.path(krate), BTreeMap::new());
        for name in parts {
            let (number, part) = (self.parts.len(), Part::new(krate, name));
            self.hashes.insert(hash(&library, name), 0);
            if let Some(old) = self.numbers.insert(part.key.clone(), number) {
                changes.insert(old, number);
            }
            self.parts.push(part);
        }
        self.renumber(&changes);

        for it in taking {
            let mut numbers = BTreeSet::new();
            for key in it.item().as_slice() {
                numbers.insert(self.number_of(key));
            }
            self.hashes.insert(it.id(), 0);
            self.taken
                .insert(it.name().clone(), numbers.into_iter().collect());
        }
    }

    #[never_panics]
    fn number_of(&mut self, key: &Key) -> usize {
        if let Some(number) = self.numbers.get(key) {
            return *number;
        }
        let unused = usize::MAX - self.numbers.len();
        self.numbers.insert(key.clone(), unused);
        unused
    }

    /// A crate may come after one that takes its parts.
    #[never_panics]
    fn renumber(&mut self, changes: &BTreeMap<usize, usize>) {
        if changes.is_empty() {
            return;
        }
        for numbers in self.taken.values_mut() {
            for number in numbers.iter_mut() {
                if let Some(new) = changes.get(&*number) {
                    *number = *new;
                }
            }
            numbers.sort_unstable();
        }
    }

    /// Adds a crate's private definitions. The modules after it get that crate's real parts.
    #[never_panics]
    pub fn reveal(&mut self, project: &mut Project, krate: &str, private: Private) {
        let Private {
            definitions,
            laws,
            moved,
            ..
        } = private;
        let mut own = Revealed {
            krate: Name::new(krate),
            real: self.real_parts(krate, &laws),
            laws,
            contracts: statements::Library::Contracts.path(krate),
            moved,
            proofs: Library::Proofs.path(krate),
            invariants: Library::Invariants.path(krate),
            offered: Vec::new(),
            named: Vec::new(),
            reader_laws: self.reader_laws(krate),
        };
        own.offered = self.agreements_for(&own);
        self.own = Some(own);
        self.add(project, Library::Private.path(krate), definitions);
    }

    /// A default tactic takes each `agrees` whose record is among these names, since a lemma may ask for it.
    #[never_panics]
    pub fn offer_to_tactics(&mut self, names: &BTreeSet<String>) {
        let Some(own) = &mut self.own else {
            return;
        };
        let mut named = BTreeSet::new();
        for (number, part) in self.parts.iter().enumerate() {
            if names.contains(&format!("{}-Hidden", part.name.as_str()))
                && !own.real.contains_key(&number)
                && let Some(taken) = self.taken.get(&part.key)
            {
                named.extend(taken.iter().copied());
            }
        }
        own.named = named.into_iter().collect();
    }

    /// The modules after this find those crates' constants and values in the revealed crate's private contracts.
    #[never_panics]
    pub fn restate(&mut self, crates: &[Name]) {
        for krate in crates {
            let library = statements::Library::PrivateContracts.path(krate.as_str());
            self.restated.push((library, krate.clone()));
        }
    }

    /// Adds a module, each of whose definitions takes the unknown parts that it mentions. Returns those
    /// that take any.
    #[never_panics]
    pub fn add(
        &mut self,
        project: &mut Project,
        library: ItemPath,
        mut generated: Module,
    ) -> Vec<Taking> {
        let taking = self.rewrite(&library, &mut generated);
        project.add_module(library, generated);
        taking
    }

    /// The same, with the pool's help.
    #[never_panics]
    pub fn add_on(
        &mut self,
        project: &mut Project,
        library: ItemPath,
        mut generated: Module,
        pool: &Pool,
    ) -> Vec<Taking> {
        let taking = self.rewrite_on(&library, &mut generated, pool);
        project.add_module(library, generated);
        taking
    }

    /// `(parts : ..) → ty`, for any of the unknown parts that an added definition takes. Only a definition's
    /// own type can bind an instance, so they come in nested records of a `part` and the `rest`, which end
    /// in `last`.
    #[never_panics]
    pub fn for_any_parts(&self, library: &ItemPath, name: &str, last: Term, mut ty: Term) -> Term {
        let mut domain = last;
        if let Some(taken) = self.taken.get(&key(library, name)) {
            for number in taken.iter().rev() {
                if let Some(part) = self.parts.get(*number) {
                    domain = part.before(domain);
                    ty = with_first_part(ty);
                }
            }
        }
        Term::pi("parts", domain, ty)
    }

    /// The crate and the name of each unknown part that an added definition takes, for a message.
    #[never_panics]
    pub fn taken_by(&self, library: &ItemPath, name: &str) -> Vec<(String, String)> {
        let mut found = Vec::new();
        if let Some(taken) = self.taken.get(&key(library, name)) {
            for number in taken {
                if let Some(part) = self.parts.get(*number) {
                    let (krate, name) = (part.krate.as_str(), part.name.as_str());
                    found.push((String::from(krate), String::from(name)));
                }
            }
        }
        found
    }

    #[never_panics]
    fn real_parts(&self, krate: &str, laws: &[Name]) -> BTreeMap<usize, Name> {
        let mut real = BTreeMap::new();
        for (number, part) in self.parts.iter().enumerate() {
            if part.krate.as_str() == krate && !laws.contains(&part.name) {
                real.insert(number, part.name.clone());
            }
        }
        real
    }

    /// Nothing here reads an author's proof, so it is offered every `agrees` that this step can name.
    #[never_panics]
    fn agreements_for(&self, own: &Revealed) -> Numbers {
        let mut offered = BTreeSet::new();
        for (number, part) in self.parts.iter().enumerate() {
            if part.name.as_str().ends_with("-agrees")
                && !own.real.contains_key(&number)
                && let Some(taken) = self.taken.get(&part.key)
            {
                offered.extend(taken.iter().copied());
            }
        }
        offered.into_iter().collect()
    }

    #[never_panics]
    fn taken_by_global(&self, library: &ItemPath, name: &Name) -> Option<&[usize]> {
        if let Some(own) = &self.own
            && own.has_proofs_in(library)
        {
            return own.offered_to(name);
        }
        self.hashes.get(hash(library, name))?;
        let parts = self.taken.get(&key(library, name.as_str()))?;
        Some(parts.as_slice())
    }

    /// Follows a global to where it has moved, or gives it the real parts that it takes. Returns false if
    /// it stays as it is.
    #[never_panics]
    fn supply(&self, global: &mut Term) -> bool {
        let (Term::Global(library, name) | Term::GlobalAt(library, name, _)) = &*global else {
            return false;
        };
        let Some(own) = &self.own else {
            return false;
        };

        let krate = own.krate.as_str();
        if let Some((_, other)) = self.restated.iter().find(|it| is_same(&it.0, library)) {
            let restated = Term::Global(
                statements::Library::PrivateContracts.path(krate),
                restated_name(other.as_str(), name.as_str()),
            );
            *global = restated.at_levels(levels_of(global));
        } else if is_same(library, &own.contracts) && own.moved.contains(name) {
            let moved = Library::Private.cite(krate, name.as_str());
            *global = moved.at_levels(levels_of(global));
        } else if !own.real.is_empty()
            && let Some(parts) = self.taken_by_global(library, name)
        {
            let mut has_changed = false;
            for number in parts.iter().rev() {
                if let Some(part) = own.real.get(number) {
                    let inner = std::mem::replace(global, Term::Number(0));
                    *global = with_real_part(krate, part, inner);
                    has_changed = true;
                }
            }
            return has_changed;
        } else {
            return false;
        }
        true
    }
}

impl Revealed {
    #[never_panics]
    fn has_proofs_in(&self, module: &ItemPath) -> bool {
        module.names().starts_with(self.proofs.names())
    }

    #[never_panics]
    fn is_lemma(&self, library: &ItemPath, name: &str) -> bool {
        self.has_proofs_in(library)
            || (name.ends_with("-is_parametric") || name.ends_with("-size-settled"))
                && is_same(library, &self.invariants)
    }

    /// The proof of an `agrees` is offered none. A tactic would read each as a hypothesis, so it gets fewer.
    #[never_panics]
    fn offered_to(&self, proof: &Name) -> Option<&[usize]> {
        match proof.as_str().strip_suffix("-by_hand") {
            Some(law) if self.laws.iter().any(|it| it.as_str() == law) => None,
            None if is_ruleset(proof.as_str()) => Some(self.named.as_slice()),
            _ => Some(self.offered.as_slice()),
        }
    }
}

#[never_panics]
fn levels_of(global: &Term) -> Vec<Level> {
    match global {
        Term::GlobalAt(_, _, levels) => levels.clone(),
        _ => Vec::new(),
    }
}

/// Makes one of a crate's real parts an instance in `body`, under one more variable.
#[never_panics]
fn with_real_part(krate: &str, part: &Name, body: Term) -> Term {
    Term::LetInstance(
        Box::new(Library::Private.cite(krate, part.as_str())),
        Box::new(body),
    )
}

/// Makes the first of `parts` an instance in `body`, where `parts` is the rest.
#[never_panics]
fn with_first_part(body: Term) -> Term {
    let first = Term::project(Term::Variable(Name::new("parts")), "part");
    let rest = Term::project(Term::Variable(Name::new("parts")), "rest");
    Term::LetInstance(Box::new(first), Box::new(Term::let_in("parts", rest, body)))
}

impl Part {
    #[never_panics]
    fn new(krate: &str, name: &Name) -> Self {
        let library = statements::Library::Contracts.path(krate);
        Part {
            krate: Name::new(krate),
            name: name.clone(),
            key: key(&library, name.as_str()),
        }
    }

    /// The type of this part and then `rest`, which may take it.
    #[never_panics]
    fn before(&self, rest: Term) -> Term {
        let rest = Term::LetInstance(Box::new(Term::Innermost(0)), Box::new(rest));
        let fields = Fields::cons("rest", rest, Fields::Empty);
        Term::Telescope(Box::new(Fields::cons("part", self.cite("Hidden"), fields)))
    }

    #[never_panics]
    fn named(&self, suffix: &str) -> Name {
        Name::new(&format!("{}-{suffix}", self.name.as_str()))
    }

    #[never_panics]
    fn cite(&self, suffix: &str) -> Term {
        Term::Global(
            statements::Library::Contracts.path(self.krate.as_str()),
            self.named(suffix),
        )
    }
}

#[never_panics]
fn key(library: &ItemPath, name: &str) -> Key {
    Name::from_string(format!("{name} in {library}"))
}

/// A collision only keeps or looks up a definition needlessly, so this isn't claimed.
#[never_panics]
pub(crate) fn hash(library: &ItemPath, name: &Name) -> ItemId {
    ItemId::from_bits(hash_with(library.id().to_bits(), name.as_str().as_bytes()))
}

#[never_panics]
fn is_same(library: &ItemPath, other: &ItemPath) -> bool {
    library.id() == other.id() && *library == *other
}
