// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts a crate's code into an object, with what the linker is to compare.

ghost {
  from Rattle.objects.specs.Positions use
    AreBelow, AreStarts, Cover, HaveBelow, IsFound, IsPiece, LeadBelow
};
ghost { from Rattle.specializer.specs.Shelves use IsOwn };
ghost { from RattleLemmas.Options use IsSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Afterward;
use crate::emitted::{Bare, Emitted};
use base::{ItemId, Name};
use codegen::{Named, Piece, Room, Scratch, declare_copy};
use limits::{FUNCTIONS_PER_LINK_BATCH, SCANNED_ITEMS_PER_TASK};
use mir::PackedFunction;
use object::{Batch, Declaration, Definition, Object, Relocation, Symbol};
use parallel::{Cut, Job};
use pool::Pool;
use specializer::Library;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;

/// No relocation shows which layouts the code relies on, and what a session looked into depends on what
/// it did before. So the object imports all that one may be lent.
pub fn object(
    library: &Library<'_, '_>,
    roots: &[ItemId],
    emitted: &mut [Emitted],
    afterward: Afterward,
    pool: &Pool,
) -> Object {
    let positions = positions_in(emitted);
    let uses = uses_of_all(library, &positions, emitted, pool);

    let (mut order, mut foreign) = (Vec::new(), BTreeMap::new());
    let (all, known, pieces) = (&*emitted, &positions, uses.as_slice());
    for found in pool.map(
        &[true, false],
        |is_order|
            requires { LeadBelow (length all.now) known.now × Cover (length all.now) pieces.now }
            ensures { IsFound (length all.now) result }
        {
            match is_order {
                true => Found::Order(arrange(starts(roots, all, known), all.len(), pieces)),
                false => Found::Foreign(foreign_in_all(library, pieces, pool)),
            }
        },
    ) {
        match found {
            Found::Order(it) => order = it,
            Found::Foreign(it) => foreign = it,
        }
    }

    let batches = gather_all(emitted, &order, pool);

    if let Afterward::Exits = afterward {
        parallel::leave(pool, uses);
    }
    Object::from_batches(batches, imports(library, &foreign))
}

/// What two threads make at once.
#[derive(Drop)]
enum Found {
    Order(Vec<usize>),
    Foreign(Foreign),
}

/// The positions of those that the roots lead to, in the order that [`object`] gives them.
pub fn order_of(
    library: &Library<'_, '_>,
    roots: &[ItemId],
    emitted: &[Emitted],
    pool: &Pool,
) -> Vec<usize>
    ensures { AreBelow (length emitted.now) result }
{
    let positions = positions_in(emitted);
    let uses = uses_of_all(library, &positions, emitted, pool);
    arrange(starts(roots, emitted, &positions), emitted.len(), &uses)
}

/// The bare functions whose thunks, recipes or descriptors may be named, with their positions. Those three
/// name no other item.
pub fn take_pointees(
    exported: &[ItemId],
    emitted: &mut [Emitted],
    pool: &Pool,
) -> Vec<(usize, Box<Bare>)>
    ensures { HaveBelow (length emitted.old) result }
{
    let mut named = pointed_to_by_all(emitted, pool);
    named.extend(exported.iter().copied());
    let mut pointees = Vec::new();
    for position in 0..emitted.len() {
        let item = &mut emitted[position];
        if item.bare.is_some()
            && named.contains(&item.id)
            && let Some(bare) = item.bare.take()
        {
            pointees.push((position, bare));
        }
    }
    pointees
}

fn pointed_to_by_all(emitted: &[Emitted], pool: &Pool) -> HashSet<ItemId> {
    let pieces = parallel::pieces(emitted, SCANNED_ITEMS_PER_TASK);
    let mut ids = HashSet::new();
    for found in pool.map(&pieces, |piece| pointed_to(piece)) {
        ids.extend(found.iter().copied());
    }
    ids
}

fn pointed_to(emitted: &[Emitted]) -> HashSet<ItemId> {
    let mut ids = HashSet::new();
    'items: for item in emitted {
        'symbols: for &(id, symbol) in &item.symbols {
            if let Symbol::Recipe(_) | Symbol::Thunk(_) | Symbol::Descriptors(_) = symbol {
                ids.insert(id);
            }
        }
    }
    ids
}

/// Imports these foreign functions, so that the linker compares them with items that no crate exports.
pub fn with_foreign(object: Object, names: &[Name]) -> Object {
    if names.is_empty() {
        return object;
    }

    let mut imports = object.imports().to_vec();
    for name in names {
        imports.push(Declaration::foreign(name.as_str()));
    }
    Object::from_batches(object.batches().to_vec(), imports)
}

pub fn of_pieces(
    library: &Library<'_, '_>,
    pieces: &[Piece],
    copies: &[&Named<PackedFunction>],
) -> Object {
    let (mut definitions, mut foreign) = (Vec::new(), BTreeMap::new());
    'pieces: for piece in pieces {
        add_assumed(library, piece, &mut foreign);
        add_declared(library, piece, &mut definitions);
    }
    let (mut scratch, mut declared) = (Scratch::new(), Vec::new());
    let mut room = Room::new(library.limits());
    'copies: for copy in copies {
        definitions.append(&mut declare_copy(copy, &mut room, &mut scratch));
        declared.push(object::declaration_of_copy(copy.id()));
    }
    let definitions = without_unused(library, definitions, declared);
    'symbols: for (id, symbol) in symbols_in(&definitions) {
        add_foreign(library, id, symbol, &mut foreign);
    }
    Object::new(definitions, imports(library, &foreign))
}

/// Every caller inlines most instances, and each link would pay for them.
fn without_unused(
    library: &Library<'_, '_>,
    definitions: Vec<Definition>,
    declared: Vec<ItemId>,
) -> Vec<Definition> {
    let unused = unused_instances(library, &definitions, declared);
    let mut kept = Vec::new();
    for definition in definitions {
        if let Some(id) = definition.symbol().item()
            && unused.contains_key(&id)
        {
            continue;
        }
        kept.push(definition);
    }
    kept
}

/// Those that neither the crate's own items nor the pending ones lead to, with what each refers to.
fn unused_instances(
    library: &Library<'_, '_>,
    definitions: &[Definition],
    mut pending: Vec<ItemId>,
) -> HashMap<ItemId, Vec<ItemId>> {
    let mut left: HashMap<ItemId, Vec<ItemId>> = HashMap::new();
    'definitions: for definition in definitions {
        if let Some(id) = definition.symbol().item()
            && !library.is_own(id)
        {
            let mut targets = left.remove(&id).unwrap_or_default();
            add_items(definition, &mut targets);
            left.insert(id, targets);
        } else {
            add_items(definition, &mut pending);
        }
    }
    'reach: while let Some(id) = pending.pop() {
        if let Some(mut targets) = left.remove(&id) {
            pending.append(&mut targets);
        }
    }
    left
}

fn add_items(definition: &Definition, out: &mut Vec<ItemId>) {
    'code: for relocation in definition.contents().relocations() {
        out.extend(relocation.target().item());
    }
    'data: for pointer in definition.contents().pointers() {
        out.extend(pointer.target().item());
    }
}

/// A piece's definitions lack the interfaces that the linker compares. An instance needs none. All of an
/// item's get the same, so that they stay in one block of the file.
fn add_declared(library: &Library<'_, '_>, piece: &Piece, out: &mut Vec<Definition>) {
    for definition in piece.definitions() {
        let symbol = definition.symbol();
        if let Some(id) = symbol.item()
            && let Some(declaration) = declare(library, id, symbol)
        {
            out.push(Definition::new(declaration, definition.contents().clone()));
        } else {
            out.push(definition.clone());
        }
    }
}

fn add_assumed(library: &Library<'_, '_>, piece: &Piece, foreign: &mut Foreign) {
    for declaration in piece.assumed() {
        let id = declaration.id();
        add_foreign(library, id, relied_on(library, id), foreign);
    }
}

/// The symbol that comes with a declaration.
pub fn relied_on(library: &Library<'_, '_>, id: ItemId) -> Symbol {
    if let Some(declared) = library.declaration(id)
        && let mir::Declaration::Static(_) = declared.declaration.get()
    {
        return Symbol::Static(id);
    }
    Symbol::Recipe(id)
}

type Foreign = BTreeMap<u128, (ItemId, Symbol)>;

fn add_foreign(library: &Library<'_, '_>, id: ItemId, symbol: Symbol, foreign: &mut Foreign) {
    if !library.is_own(id) {
        foreign.insert(symbol.key(), (id, symbol));
    }
}

/// Where each item is among those that were emitted.
type Positions = HashMap<ItemId, usize>;

/// What `SCANNED_ITEMS_PER_TASK` neighboring items refer to.
#[derive(Drop)]
struct Uses {
    /// For each item, whether it is hot, and where its part of `positions` lies.
    items: Vec<(bool, Range<usize>)>,
    positions: Vec<usize>,
    /// Most items use the same few, so this leaves little to sort.
    foreign: HashMap<u128, (ItemId, Symbol)>,
    ghost has_parts: { All (λ it. (it.1.start ≤ it.1.end) × (it.1.end ≤ length positions)) items },
}

/// An item's first copy counts, but an instance that was compiled again with a thunk replaces the one
/// without.
fn positions_in(emitted: &[Emitted]) -> Positions
    ensures { LeadBelow (length emitted.now) result }
{
    let mut positions = HashMap::with_capacity(emitted.len());
    let mut left = emitted.len();
    'all: while left > 0 {
        left -= 1;
        note(&mut positions, emitted, left);
    }
    'declared: for position in 0..emitted.len() {
        if emitted[position].is_declared {
            note(&mut positions, emitted, position);
        }
    }
    positions
}

#[inline]
fn note(positions: &mut Positions, emitted: &[Emitted], position: usize)
    requires { (position < length emitted.now) × LeadBelow (length emitted.now) positions.old }
    ensures { LeadBelow (length emitted.now) positions.new }
{
    positions.insert(emitted[position].id, position);
}

fn uses_of_all(
    library: &Library<'_, '_>,
    positions: &Positions,
    emitted: &[Emitted],
    pool: &Pool,
) -> Vec<Uses>
    requires { LeadBelow (length emitted.now) positions.now }
    ensures { Cover (length emitted.now) result }
{
    pool.map(
        &starts_of_pieces(emitted.len()),
        |first|
            requires { (first.now < length emitted.now) × LeadBelow (length emitted.now) positions.now }
            ensures { IsPiece (length emitted.now) first.now result }
        { uses_of(library, positions, emitted, *first) },
    )
}

fn starts_of_pieces(count: usize) -> Vec<usize>
    ensures { AreStarts count result }
{
    let (mut starts, mut left) = (Vec::new(), count);
    while left > 0 {
        starts.push(count - left);
        left = left.saturating_sub(SCANNED_ITEMS_PER_TASK);
    }
    starts
}

/// Of the piece that has this first item.
fn uses_of(library: &Library<'_, '_>, known: &Positions, emitted: &[Emitted], first: usize) -> Uses
    requires { (first < length emitted.now) × LeadBelow (length emitted.now) known.now }
    ensures { IsPiece (length emitted.now) first result }
{
    let count = SCANNED_ITEMS_PER_TASK.min(emitted.len() - first);
    let (mut items, mut positions) = (Vec::with_capacity(count), Vec::new());
    let mut foreign = HashMap::new();
    'items: for index in 0..count {
        let (item, start) = (&emitted[first + index], positions.len());
        'symbols: for &(id, symbol) in &item.symbols {
            if let Some(&position) = known.get(&id) {
                positions.push(position);
            } else if !library.is_own(id) {
                foreign.insert(symbol.key(), (id, symbol));
            }
        }
        items.push((item.is_hot, start..positions.len()));
    }
    Uses {
        items,
        positions,
        foreign,
    }
}

/// Whether the item is hot, and what it refers to.
fn uses_at(uses: &[Uses], position: usize) -> (bool, &[usize])
    requires { (count : ℕ) × (position < count) × Cover count uses.now }
    ensures { (count : ℕ) → position < count → Cover count uses.now → AreBelow count result.1.now }
{
    let piece = &uses[position / SCANNED_ITEMS_PER_TASK];
    let (is_hot, range) = &piece.items[position % SCANNED_ITEMS_PER_TASK];
    (*is_hot, &piece.positions[range.start..range.end])
}

fn foreign_in_all(library: &Library<'_, '_>, uses: &[Uses], pool: &Pool) -> Foreign {
    let mut lendable = Vec::new();
    library.add_lendable_below(&mut lendable);
    let pieces = parallel::pieces(&lendable, SCANNED_ITEMS_PER_TASK);
    let recipes = pool.map(&pieces, |piece| foreign_recipes(library, piece));

    let mut foreign = BTreeMap::new();
    'pieces: for found in uses.iter().map(|it| &it.foreign).chain(&recipes) {
        'symbols: for (key, symbol) in found.iter() {
            foreign.insert(*key, *symbol);
        }
    }
    foreign
}

fn foreign_recipes(library: &Library<'_, '_>, ids: &[ItemId]) -> HashMap<u128, (ItemId, Symbol)> {
    let mut found = HashMap::new();
    for &id in ids {
        if !library.is_own(id) {
            let symbol = relied_on(library, id);
            found.insert(symbol.key(), (id, symbol));
        }
    }
    found
}

/// The items that need no caller, last first.
fn starts(roots: &[ItemId], emitted: &[Emitted], positions: &Positions) -> Vec<usize>
    requires { LeadBelow (length emitted.now) positions.now }
    ensures { AreBelow (length emitted.now) result }
{
    let mut ids = Vec::new();
    'declared: for item in emitted {
        if item.is_declared {
            ids.push(item.id);
        }
    }
    ids.sort_unstable_by_key(|id| id.to_bits());
    ids.extend(roots.iter().rev().copied());

    let mut found = Vec::with_capacity(ids.len());
    'find: for id in &ids {
        if let Some(&position) = positions.get(id) {
            found.push(position);
        }
    }
    found
}

/// Puts each function just after its first caller, whichever thread compiled it. Shared code goes
/// last.
fn arrange(mut pending: Vec<usize>, count: usize, uses: &[Uses]) -> Vec<usize>
    requires { AreBelow count pending × Cover count uses.now }
    ensures { AreBelow count result }
{
    let mut is_left = vec![true; count];
    let (mut hot, mut cold) = (Vec::new(), Vec::new());
    while let Some(position) = pending.pop() {
        if !is_left[position] {
            continue;
        }
        is_left[position] = false;
        let (is_hot, used) = uses_at(uses, position);
        pending.extend_from_slice(used);
        if is_hot {
            hot.push(position);
        } else {
            cold.push(position);
        }
    }

    hot.append(&mut cold);
    hot
}

/// Moves the definitions out. No position is listed twice.
fn gather_all(emitted: &mut [Emitted], order: &[usize], pool: &Pool) -> Vec<Batch>
    requires { AreBelow (length emitted.old) order.now }
{
    let mut jobs = Vec::new();
    for cut in parallel::cuts(order.len(), FUNCTIONS_PER_LINK_BATCH) {
        jobs.push(Gathering::new(emitted, order, cut));
    }
    parallel::run_all(pool, jobs)
}

/// What the items of one batch define.
#[derive(Drop)]
struct Gathering(Vec<(Vec<Definition>, Option<Box<Bare>>)>);

impl Gathering {
    fn new(emitted: &mut [Emitted], order: &[usize], cut: Cut) -> Self
        requires { AreBelow (length emitted.old) order.now × (cut.end ≤ length order.now) }
    {
        let mut items = Vec::with_capacity(cut.end() - cut.start());
        for index in cut.start()..cut.end() {
            let item = &mut emitted[order[index]];
            items.push((std::mem::take(&mut item.definitions), item.bare.take()));
        }
        Gathering(items)
    }
}

impl Job for Gathering {
    type Output = Batch;

    fn run(self) -> Batch {
        let Gathering(items) = self;
        let mut definitions = Vec::with_capacity(items.len());
        for (mut whole, bare) in items {
            definitions.append(&mut whole);
            definitions.extend(bare.map(|it| Box::into_inner(it).into_definition()));
        }
        Batch::new(definitions)
    }
}

fn imports(library: &Library<'_, '_>, foreign: &Foreign) -> Vec<Declaration> {
    let mut declarations = Vec::new();
    for &(id, symbol) in foreign.values() {
        declarations.extend(declare(library, id, symbol));
    }
    declarations
}

pub fn declare(library: &Library<'_, '_>, id: ItemId, symbol: Symbol) -> Option<Declaration>
    ensures { IsOwn library.now id → IsSome result }
{
    if library.own_function(id).is_none()
        && let Some(declared) = library.declaration(id)
    {
        let interface = encoding::to_bytes(declared.declaration);
        return Some(Declaration::new(symbol, declared.name.clone(), interface));
    }

    let function = library.function(id)?;
    let interface = match function.header {
        Some(header) => encoding::to_bytes(header),
        None => Vec::new(),
    };
    Some(Declaration::new(symbol, function.name.clone(), interface))
}

/// The items' symbols that these refer to.
pub fn symbols_in(definitions: &[Definition]) -> Vec<(ItemId, Symbol)> {
    let mut symbols = Vec::new();
    'definitions: for definition in definitions {
        add_targets(definition.contents().relocations(), &mut symbols);
        'data: for pointer in definition.contents().pointers() {
            add_symbol(pointer.target(), &mut symbols);
        }
    }
    symbols
}

pub fn add_targets(relocations: &[Relocation<Symbol>], out: &mut Vec<(ItemId, Symbol)>) {
    out.reserve(relocations.len());
    for relocation in relocations {
        add_symbol(relocation.target(), out);
    }
}

fn add_symbol(symbol: Symbol, out: &mut Vec<(ItemId, Symbol)>) {
    if let Some(id) = item_of(symbol) {
        out.push((id, symbol));
    }
}

fn item_of(symbol: Symbol) -> Option<ItemId> {
    match symbol {
        Symbol::Function(id)
        | Symbol::Static(id)
        | Symbol::ThreadLocal(id)
        | Symbol::Recipe(id)
        | Symbol::Thunk(id)
        | Symbol::Descriptors(id) => Some(id),
        _ => None,
    }
}
