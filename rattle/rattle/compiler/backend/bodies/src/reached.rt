// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads what some crates need of the crates below them.

ghost {
  from Rattle.mir_library.specs.Mentions use
    Adds, holder_of, holders_in, needed_below, needed_by, roots_in
};
ghost {
  from Rattle.mir_library.specs.Stored use
    HasLoaded, IsFaultIn, IsLoadedFrom, MissesNothing, StoredCrate
};
ghost {
  from Rattle.mir_library.specs.Walking use
    Advances, Awaits, IsDone, IsSplit, IsWalkOver, Stops, Walks, declarations, functions
};
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from RattleLemmas.Results use IfErr, IfOk, OnOk };
ghost { from RattleTables.Table use IsIn, gather };
ghost { from native.Bool use eqb as nat_eq };

use crate::bodies::{Bodies, Declared, Defined, Visible};
use crate::directory::{Choice, Directory, Excerpt};
use crate::stored::{StoredBodies, StoredDeclared, StoredDefined};
use base::{ItemId, Name};
use mir::{Declaration, ImplConstant, List};
use pool::Pool;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Drop)]
pub enum LoadError {
    /// This item's bytes aren't MIR.
    Damaged(Name),
    /// Two items have this id.
    SameId(ItemId),
}

/// The items below that the crates' own MIR leads to, through the bodies that they can look into.
///
/// It also loads any that has the id of one of their own or of a foreign function, so that the caller
/// sees the clash.
pub fn load_reached(own: &[Bodies], below: &[StoredBodies]) -> Result<Bodies, LoadError>
    ensures loads { IfOk result (IsLoadedFrom below.now) }
    ensures all { IfOk result (MissesNothing own.now below.now) }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    load_wanted(own, &wanted_by_each(own), below)
}

/// The same, with the crates' MIR read in parallel.
pub fn load_reached_in(
    own: &[Bodies],
    below: &[StoredBodies],
    pool: &Pool,
) -> Result<Bodies, LoadError>
    ensures loads { IfOk result (IsLoadedFrom below.now) }
    ensures all { IfOk result (MissesNothing own.now below.now) }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    let wanted = pool.map(
        own,
        |bodies: &Bodies|
            ensures { (id : ℕ) → IsIn id (roots_in bodies.now) → IsIn id result }
        { wanted_by(bodies) },
    );
    load_wanted(own, &wanted, below)
}

/// The same, for what [`wanted_by`] gave for each of the crates.
pub fn load_wanted(
    own: &[Bodies],
    wanted: &[Vec<ItemId>],
    below: &[StoredBodies],
) -> Result<Bodies, LoadError>
    ensures loads { IfOk result (IsLoadedFrom below.now) }
    ensures all {
        IfOk result λ it. (id : ℕ)
          → IsIn id (gather (λ ids. ids) wanted.now)
            ⊎ IsIn id (needed_below it.functions it.declarations)
          → HasLoaded below.now it id
    }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    let foreign = foreign_in(below);
    let mut walk = Walk::new(below, roots_of(own, &foreign, wanted))?;
    walk.run()?;
    Ok(walk.into_loaded(foreign, linked_in(below)))
}

/// Finds the items below that [`load_wanted`] will ask for. It is `None` if that has to see them all.
pub fn choose_wanted<'a>(
    own: &[Bodies],
    wanted: &[Vec<ItemId>],
    below: &[&'a Directory],
) -> Option<Choice<'a>> {
    let mut bare = Vec::new();
    for directory in below {
        bare.push(Excerpt::new(&[])?.finish(directory)?);
    }
    Choice::new(below, roots_of(own, &foreign_in(&bare), wanted))
}

/// Each item that a crate has or mentions, once, with the last to be mentioned first.
pub fn wanted_by(bodies: &Bodies) -> Vec<ItemId>
    ensures { (id : ℕ) → IsIn id (roots_in bodies.now) → IsIn id result }
{
    let mut mentioned = Vec::new();
    add_roots(bodies, &mut mentioned);
    once_each(mentioned)
}

/// The last comes first.
pub(crate) fn once_each(ids: Vec<ItemId>) -> Vec<ItemId>
    ensures { (id : ℕ) → IsIn id ids → IsIn id result }
{
    let mut mentioned = ids;
    let (mut seen, mut wanted) = (HashSet::new(), Vec::new());
    while let Some(id) = mentioned.pop() {
        if seen.insert(id) {
            wanted.push(id);
        }
    }
    wanted
}

fn wanted_by_each(own: &[Bodies]) -> Vec<Vec<ItemId>>
    ensures {
        (id : ℕ)
        → IsIn id (gather roots_in own.now)
        → IsIn id (gather (λ ids. ids) result)
    }
{
    let mut wanted = Vec::new();
    for bodies in own {
        wanted.push(wanted_by(bodies));
    }
    wanted
}

#[derive(Drop)]
struct Walk<'a> {
    /// Those that haven't been loaded.
    functions_left: HashMap<u64, &'a StoredDefined>,
    declarations_left: HashMap<u64, &'a StoredDeclared>,
    functions: Vec<Defined>,
    declarations: Vec<Declared>,
    pending: Vec<ItemId>,
}

impl<'a> Walk<'a> {
    fn new(below: &'a [StoredBodies], pending: Vec<ItemId>) -> Result<Self, LoadError>
        ensures walks { IfOk result (IsWalkOver below.now) }
        ensures awaits { IfOk result (Awaits pending) }
        ensures refuses { IfErr result (IsFaultIn below.now) }
    {
        let functions_left = functions_in(below)?;
        let declarations_left = declarations_in(below)?;
        check_kinds(below, &functions_left)?;
        Ok(Walk {
            functions_left,
            declarations_left,
            functions: Vec::new(),
            declarations: Vec::new(),
            pending,
        })
    }

    #[total]
    fn into_loaded(self, foreign: Vec<Name>, linked: Vec<Defined>) -> Bodies
        ensures functions { result.functions ≡ self.functions }
        ensures declarations { result.declarations ≡ self.declarations }
        ensures foreign { result.foreign ≡ foreign }
    {
        let Walk {
            functions_left,
            declarations_left,
            functions,
            declarations,
            pending,
        } = self;
        drop((functions_left, declarations_left, pending));
        Bodies::with_foreign(functions, declarations, Vec::new(), foreign).with_linked(linked)
    }

    fn run(&mut self) -> Result<(), LoadError>
        ensures walks { OnOk result (Walks self.old self.new) }
        ensures done {
            OnOk result ((roots : List ℕ) → Awaits roots self.old → IsDone roots self.new)
        }
        ensures refuses { IfErr result (Stops self.old) }
    {
        while let Some(id) = self.pending.pop() {
            self.load_function(id)?;
            self.load_declaration(id)?;
        }
        Ok(())
    }

    fn load_function(&mut self, id: ItemId) -> Result<(), LoadError>
        ensures walks { OnOk result (Walks self.old self.new) }
        ensures advances { OnOk result (Advances self.old self.new) }
        ensures gone { get nat_eq self.new.functions_left id ≡ None }
        ensures refuses { IfErr result (Stops self.old) }
    {
        let Some(stored) = self.functions_left.remove(&id.to_bits()) else {
            return Ok(());
        };
        let Ok(function) = stored.load() else {
            return Err(LoadError::Damaged(Name::new(stored.name.as_str())));
        };
        function.add_mentioned(Visible::Generic, &mut self.pending);
        self.functions.push(function);
        Ok(())
    }

    fn load_declaration(&mut self, id: ItemId) -> Result<(), LoadError>
        ensures walks { OnOk result (Walks self.old self.new) }
        ensures advances { OnOk result (Advances self.old self.new) }
        ensures gone { get nat_eq self.new.declarations_left id ≡ None }
        ensures refuses { IfErr result (Stops self.old) }
    {
        let Some(stored) = self.declarations_left.remove(&id.to_bits()) else {
            return Ok(());
        };
        let Ok(declared) = stored.load() else {
            return Err(LoadError::Damaged(Name::new(stored.name.as_str())));
        };
        add_needed(&declared, &mut self.pending);
        self.declarations.push(declared);
        Ok(())
    }
}

fn functions_in(below: &[StoredBodies]) -> Result<HashMap<u64, &StoredDefined>, LoadError>
    ensures finds { IfOk result λ it. IsSplit functions below.now it [] }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    let mut by_id = HashMap::new();
    for stored in below {
        by_id.reserve(stored.functions().len());
        for it in stored.functions() {
            if let Some(_earlier) = by_id.insert(it.id.to_bits(), it) {
                return Err(LoadError::SameId(it.id));
            }
        }
    }
    Ok(by_id)
}

fn declarations_in(below: &[StoredBodies]) -> Result<HashMap<u64, &StoredDeclared>, LoadError>
    ensures finds { IfOk result λ it. IsSplit declarations below.now it [] }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    let mut by_id = HashMap::new();
    for stored in below {
        by_id.reserve(stored.declarations().len());
        for it in stored.declarations() {
            if let Some(_earlier) = by_id.insert(it.id.to_bits(), it) {
                return Err(LoadError::SameId(it.id));
            }
        }
    }
    Ok(by_id)
}

/// Finds two items that have one id.
pub(crate) fn check_ids(below: &[StoredBodies]) -> Result<(), LoadError>
    ensures { IfErr result (IsFaultIn below.now) }
{
    let functions = functions_in(below)?;
    declarations_in(below)?;
    check_kinds(below, &functions)
}

/// Finds a declaration that has a function's id.
fn check_kinds(
    below: &[StoredBodies],
    by_id: &HashMap<u64, &StoredDefined>,
) -> Result<(), LoadError>
    ensures { IsSplit functions below.now by_id.now [] → IfErr result (IsFaultIn below.now) }
{
    for stored in below {
        for it in stored.declarations() {
            if let Some(_function) = by_id.get(&it.id.to_bits()) {
                return Err(LoadError::SameId(it.id));
            }
        }
    }
    Ok(())
}

pub(crate) fn foreign_in(below: &[StoredBodies]) -> Vec<Name>
    ensures { result ≡ gather (λ (it : StoredCrate). it.foreign) below.now }
{
    let mut names = Vec::new();
    for stored in below {
        names.append(&mut stored.foreign().to_vec());
    }
    names
}

pub(crate) fn linked_in(below: &[StoredBodies]) -> Vec<Defined> {
    let mut linked = Vec::new();
    for stored in below {
        linked.append(&mut stored.linked().to_vec());
    }
    linked
}

/// The walk takes these from the back.
fn roots_of(own: &[Bodies], foreign: &[Name], wanted: &[Vec<ItemId>]) -> Vec<ItemId>
    ensures { (id : ℕ) → IsIn id (gather (λ ids. ids) wanted.now) → IsIn id result }
{
    let mut ids = foreign_ids(own, foreign);
    for list in wanted {
        add_backward(list, &mut ids);
    }
    ids
}

fn add_backward(ids: &[ItemId], out: &mut Vec<ItemId>)
    ensures { (id : ℕ) → IsIn id out.old ⊎ IsIn id ids.now → IsIn id out.new }
{
    let mut left = ids;
    while let Some((last, front)) = left.split_last() {
        out.push(*last);
        left = front;
    }
}

fn foreign_ids(own: &[Bodies], below: &[Name]) -> Vec<ItemId> {
    let mut ids = Vec::new();
    add_foreign_ids(below, &mut ids);
    for bodies in own {
        add_foreign_ids(bodies.foreign(), &mut ids);
    }
    ids
}

pub(crate) fn add_foreign_ids(names: &[Name], out: &mut Vec<ItemId>) {
    for name in names {
        out.push(object::foreign_id(name.as_str()));
    }
}

fn add_roots(bodies: &Bodies, out: &mut Vec<ItemId>)
    ensures { Adds out.old (roots_in bodies.now) out.new }
{
    'functions: for function in bodies.functions() {
        out.push(function.id);
        function.add_mentioned(Visible::All, out);
    }
    'declarations: for declared in bodies.declarations() {
        out.push(declared.id);
        add_needed(declared, out);
    }
}

impl Declared {
    /// Adds the items that code may name because it names this.
    pub fn add_reachable(&self, out: &mut Vec<ItemId>) {
        add_needed(self, out);
    }
}

pub(crate) fn add_needed(declared: &Declared, out: &mut Vec<ItemId>)
    ensures { Adds out.old (needed_by declared.now) out.new }
{
    declared.add_mentioned(out);
    add_holders(declared.declaration.get(), out);
}

/// Specialized code may name the static that holds an impl's constant.
fn add_holders(declaration: Declaration<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (holders_in declaration) out.new }
{
    if let Declaration::Impl(it) = &declaration {
        add_statics(it.constants.clone(), out);
    }
}

fn add_statics(mut constants: List<'_, ImplConstant>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (gather holder_of constants) out.new }
{
    while let Some(constant) = constants.next() {
        if let ImplConstant::InStatic(id) = constant {
            out.push(id);
        }
    }
}
