// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a dependent needs to generate code: each declaration that the interface reaches, even through
//! private fields, and the headers of the methods that its impls name. It also has the MIR of each
//! constant and `const fn` that it reaches, which a dependent's constants may run, with their upcasts
//! and the derived `drop`s of the types that they name.
//!
//! It copies what it reaches of other crates, so a crate needs only its direct dependencies'.

use crate::back::mentions::{add_of_body, add_of_constant, add_of_declaration, add_terms};
use crate::back::own_mir::OwnMir;
use crate::batch::is_computable;
use crate::checked::name_of;
use crate::evaluate::drops::{drop_for, is_derivable_drop};
use crate::imports::Imported;
use crate::passes::{IllFormed, lower_derived};
use crate::scratch::SpareTested;
use base::ItemId;
use codegen::{Named, Unit};
use limits::HEADERS_PER_TASK;
use lower::Lowered;
use mir::{Declaration, ImplConstant, PackedDeclaration, PackedFunction};
use mir_library::Layouts;
use parallel::{Reached, SortKey, concat, sort_by_hash};
use pool::Pool;
use resolve::Interface;
use std::collections::HashSet;
use std::sync::Arc;
use types::{Owner, Tested};

/// A crate's own part of its codegen interface.
#[derive(Drop)]
struct Declarations {
    functions: Vec<Named<PackedFunction>>,
    declarations: Vec<Named<PackedDeclaration>>,
    /// What has been reached, but not found.
    missing: Vec<ItemId>,
}

impl Declarations {
    fn new(
        own: &OwnMir<'_>,
        spare: &SpareTested<'_>,
        interface: &Interface,
        roots: &[ItemId],
        pool: &Pool,
    ) -> Result<Self, IllFormed> {
        let (mut reached, mut level) = (Reached::with_capacity(roots.len()), Vec::new());
        reached.add(roots, &mut level);

        let (mut functions, mut declarations, mut missing) = (Vec::new(), Vec::new(), Vec::new());
        let mut drops = HashSet::new();
        while !level.is_empty() {
            let known = &reached;
            let visits = pool.map(&parallel::tasks(pool, &level, HEADERS_PER_TASK), |task| {
                Visit::of(own, spare, interface, known, task)
            });
            level.clear();
            for outcome in visits {
                let mut visit = outcome?;
                visit.add_drops(own, spare, &mut drops)?;
                reached.add(&visit.next, &mut level);
                missing.append(&mut visit.missing);
                functions.append(&mut visit.functions);
                declarations.push(std::mem::replace(&mut visit.declarations, Vec::new()));
            }
        }
        Ok(Declarations {
            functions,
            declarations: concat(sort_by_hash(pool, declarations)),
            missing,
        })
    }

    /// Also gives what is still missing.
    fn complete_with(mut self, imported: &Imported, given: &Imported) -> (Unit, Vec<ItemId>) {
        self.search(imported, given);
        let Declarations {
            mut functions,
            mut declarations,
            mut missing,
        } = self;
        functions.sort_unstable_by_key(|it| it.id());
        functions.dedup_by_key(|it| it.id());
        // The crate's own are in order already.
        declarations.sort_by_key(|it| it.id());
        missing.sort_unstable();
        (Unit::new(functions, declarations), missing)
    }

    fn search(&mut self, imported: &Imported, given: &Imported) {
        let mut pending = std::mem::replace(&mut self.missing, Vec::new());
        let mut reached = HashSet::new();
        while let Some(id) = pending.pop() {
            if reached.insert(id) && given.declaration(id).is_none() && given.header(id).is_none() {
                self.add(imported, id, &mut pending);
            }
        }
    }

    fn add(&mut self, imported: &Imported, id: ItemId, pending: &mut Vec<ItemId>) {
        if let Some(found) = imported.declaration(id) {
            add_mentioned(&found.item().get(), pending);
            add_held_by(&found.item().get(), pending);
            self.declarations.push(found.clone());
        } else if let Some(found) = imported.header(id) {
            add_run_by(&found.item().get(), pending);
            self.functions.push(found.clone());
        } else {
            self.missing.push(id);
        }
    }
}

/// What one task found among the crate's own declarations.
#[derive(Drop)]
struct Visit {
    functions: Vec<Named<PackedFunction>>,
    declarations: Vec<(SortKey, Named<PackedDeclaration>)>,
    missing: Vec<ItemId>,
    next: Vec<ItemId>,
    /// Those that its functions and statics may lead to.
    drops: Vec<ItemId>,
}

impl Visit {
    fn of(
        own: &OwnMir<'_>,
        spare: &SpareTested<'_>,
        interface: &Interface,
        reached: &Reached,
        ids: &[ItemId],
    ) -> Result<Self, IllFormed> {
        let mut visit = Visit {
            functions: Vec::new(),
            declarations: Vec::with_capacity(ids.len()),
            missing: Vec::new(),
            next: Vec::new(),
            drops: Vec::new(),
        };
        let mut tested = spare.take();
        for &id in ids {
            visit.add(own, &mut tested, interface, id)?;
        }
        spare.give_back(tested);
        reached.keep_new(&mut visit.next);
        Ok(visit)
    }

    fn add(
        &mut self,
        own: &OwnMir<'_>,
        tested: &mut Tested<'_>,
        interface: &Interface,
        id: ItemId,
    ) -> Result<(), IllFormed> {
        let (session, mut named) = (own.session, Vec::new());
        if let Some(found) = own.declaration(id) {
            add_mentioned(&found.item().get(), &mut self.next);
            add_held_by(&found.item().get(), &mut named);
            self.add_private_methods(own, tested, interface, &found.item().get())?;
            self.declarations.push(((id.to_bits(), 0), found.clone()));
        } else if let Some(found) = made_up_header(own, id) {
            add_run_by(&found.item().get(), &mut named);
            self.functions.push(found);
        } else if !session.passes.scope.definitions.is_local(id) {
            self.missing.push(id);
        }
        self.add_all_named(own, tested, &named)
    }

    /// A constant may take a pointer to one from the impl, but not to a `drop`.
    fn add_private_methods(
        &mut self,
        own: &OwnMir<'_>,
        tested: &mut Tested<'_>,
        interface: &Interface,
        declaration: &Declaration<'_>,
    ) -> Result<(), IllFormed> {
        let Declaration::Impl(it) = declaration else {
            return Ok(());
        };
        for method in it.methods.clone() {
            let id = method.function;
            if interface.ids().binary_search(&id).is_err()
                && drop_for(&own.session.passes.scope, id) != Some(id)
            {
                self.add_named(own, tested, id)?;
            }
        }
        Ok(())
    }

    fn add_all_named(
        &mut self,
        own: &OwnMir<'_>,
        tested: &mut Tested<'_>,
        named: &[ItemId],
    ) -> Result<(), IllFormed> {
        for &id in named {
            let drop = drop_for(&own.session.passes.scope, id);
            self.drops.extend(drop);
            if drop != Some(id) {
                self.add_named(own, tested, id)?;
            }
        }
        Ok(())
    }

    /// These aren't among what is reached, since every impl names its `drop`, and few are ever computed.
    fn add_drops(
        &mut self,
        own: &OwnMir<'_>,
        spare: &SpareTested<'_>,
        added: &mut HashSet<ItemId>,
    ) -> Result<(), IllFormed> {
        let mut tested = spare.take();
        while let Some(id) = self.drops.pop() {
            if added.insert(id) {
                self.add_drop(own, &mut tested, id)?;
            }
        }
        spare.give_back(tested);
        Ok(())
    }

    fn add_drop(
        &mut self,
        own: &OwnMir<'_>,
        tested: &mut Tested<'_>,
        id: ItemId,
    ) -> Result<(), IllFormed> {
        let Some(found) = derived_drop(own, tested, id) else {
            return self.add_named(own, tested, id);
        };
        let mut named = Vec::new();
        add_run_by(&found.item().get(), &mut named);
        self.functions.push(found);
        self.add_all_named(own, tested, &named)
    }

    /// A dependent's constant may copy a pointer to a function that the interface doesn't have.
    fn add_named(
        &mut self,
        own: &OwnMir<'_>,
        tested: &mut Tested<'_>,
        id: ItemId,
    ) -> Result<(), IllFormed> {
        match plain_header(own, tested, id)? {
            Some(header) => {
                add_terms(header.item().get().generics.terms.clone(), &mut self.next);
                self.functions.push(header);
            }
            None => self.next.push(id),
        }
        Ok(())
    }
}

/// A session's last codegen interface, with where the search for its declarations began.
#[derive(Drop)]
pub struct Exported {
    interface: Interface,
    roots: Vec<ItemId>,
    unit: Arc<Unit>,
    /// The sorted ids that the search didn't find. Most are methods that a constant can't run.
    missing: Vec<ItemId>,
    /// Whether it may have left out something that its dependents no longer have.
    may_lack: bool,
}

impl Exported {
    /// Keeps the old unit if it comes out the same.
    pub fn new(
        own: &OwnMir<'_>,
        interface: Interface,
        built_ins: &[ItemId],
        old: Option<Exported>,
        pool: &Pool,
    ) -> Result<Self, IllFormed> {
        let spare = &SpareTested::new(own.session.items(), &own.session.passes.marks);
        let Some(mut exported) = old else {
            let roots = roots(own, spare, &interface, built_ins, pool)?;
            let (unit, missing) = reachable(own, spare, &interface, &roots, pool)?;
            spare.leave_marks();
            return Ok(Exported {
                interface,
                roots,
                unit: Arc::new(unit),
                missing,
                may_lack: false,
            });
        };

        if !exported.interface.is_shared_with(&interface) {
            exported.roots = roots(own, spare, &interface, built_ins, pool)?;
            exported.interface = interface;
        } else if !exported.may_lack
            && !has_any(&own.session.imported, &exported.missing)
            && is_current(own, &exported.unit)?
        {
            return Ok(exported);
        }

        let (unit, missing) = reachable(own, spare, &exported.interface, &exported.roots, pool)?;
        exported.missing = missing;
        if !unit.is_same(&exported.unit) {
            exported.unit = Arc::new(unit);
        }
        exported.may_lack = false;
        Ok(exported)
    }

    /// Whether it stays as it is, if of other crates' items only these have changed.
    pub fn ignores(&self, ids: &[ItemId]) -> bool {
        let own = Layouts::Made(self.unit.clone());
        !self.may_lack
            && ids.iter().all(|&id| { !own.has(id) && self.missing.binary_search(&id).is_err() })
    }

    pub fn note_loss(&mut self) {
        self.may_lack = true;
    }

    /// If it was made for this interface, and lacks nothing.
    pub fn unit_for(&self, interface: &Interface) -> Option<Arc<Unit>> {
        (!self.may_lack && self.interface.is_shared_with(interface)).then(|| self.unit())
    }

    pub fn unit(&self) -> Arc<Unit> {
        self.unit.clone()
    }
}

/// The part of a codegen interface that is reached other than through a function's signature.
///
/// The rest is built in or the library's, and adding a function may add to it.
pub fn without_signatures(interface: &Interface, unit: &Arc<Unit>) -> Unit {
    let mut roots = Vec::new();
    for item in interface.items() {
        roots.push(item.id());
        if item.constant().is_some() {
            roots.push(lower::value_id(item.id()));
        }
    }

    let start = Declarations {
        functions: Vec::new(),
        declarations: Vec::new(),
        missing: roots,
    };
    let own = Imported::new(&[Layouts::Made(unit.clone())]);
    let (found, _) = start.complete_with(&own, &Imported::new(&[]));
    found
}

fn roots_of_task(
    own: &OwnMir<'_>,
    spare: &SpareTested<'_>,
    items: &[types::Item],
) -> Result<Vec<ItemId>, IllFormed> {
    let mut tested = spare.take();
    let roots = roots_of(own, &mut tested, items);
    spare.give_back(tested);
    roots
}

fn roots_of(
    own: &OwnMir<'_>,
    tested: &mut Tested<'_>,
    items: &[types::Item],
) -> Result<Vec<ItemId>, IllFormed> {
    let (mut roots, mut scratch) = (Vec::new(), lower::Scratch::new());
    for item in items {
        if is_computable(tested.items(), item) || tested.items().hides_in(item.table()) {
            roots.push(item.id());
        }
        if let Some((Owner::Trait(..), _)) = item.constant() {
            // A dependent's impl may keep the default.
            roots.push(lower::value_id(item.id()));
        }

        // A header can name a built-in type, such as a tuple, which is no item of the interface.
        match own.declared_header(tested, item.id(), &mut scratch)? {
            Some(header) => add_terms(header.get().generics.terms.clone(), &mut roots),
            None => {
                roots.push(item.id());
                add_revealed_terms(own, item, &mut roots);
            }
        }
    }
    Reached::with_capacity(0).keep_new(&mut roots);
    Ok(roots)
}

/// For a function whose header comes from a body.
fn add_revealed_terms(own: &OwnMir<'_>, item: &types::Item, roots: &mut Vec<ItemId>) {
    if !matches!(item.kind(), types::ItemKind::Function(_)) {
        return;
    }
    let header = match own.generator_of(item.id()) {
        Some(batch) => batch.header(item.id()),
        None => own.session.imported.header(item.id()).map(|it| it.item()),
    };
    if let Some(found) = header {
        add_terms(found.get().generics.terms.clone(), roots);
    }
}

fn roots(
    own: &OwnMir<'_>,
    spare: &SpareTested<'_>,
    interface: &Interface,
    built_ins: &[ItemId],
    pool: &Pool,
) -> Result<Vec<ItemId>, IllFormed> {
    let tasks = parallel::tasks(pool, interface.items(), HEADERS_PER_TASK);
    let mut roots = Vec::new();
    for found in pool.map(&tasks, |task| roots_of_task(own, spare, task)) {
        roots.append(&mut found?);
    }
    roots.extend_from_slice(built_ins);
    Ok(roots)
}

fn reachable(
    own: &OwnMir<'_>,
    spare: &SpareTested<'_>,
    interface: &Interface,
    roots: &[ItemId],
    pool: &Pool,
) -> Result<(Unit, Vec<ItemId>), IllFormed> {
    let session = own.session;
    let found = Declarations::new(own, spare, interface, roots, pool)?;
    Ok(found.complete_with(&session.imported, &session.given.layouts))
}

fn has_any(imported: &Imported, functions: &[ItemId]) -> bool {
    functions.iter().any(|&id| imported.header(id).is_some())
}

/// If nothing that a search met has changed, then from the same roots it meets nothing else.
fn is_current(own: &OwnMir<'_>, unit: &Unit) -> Result<bool, IllFormed> {
    for old in unit.declarations() {
        if !matches!(own.any_declaration(old.id()), Some(new) if new.item().is_same(old.item())) {
            return Ok(false);
        }
    }

    let (session, tested) = (own.session, &mut Tested::new(own.session.items()));
    for old in unit.functions() {
        let own_header = own_function(own, tested, old.id())?;
        let new = own_header.or_else(|| session.imported.header(old.id()).cloned());
        if !new.is_some_and(|it| it.item().is_same(old.item())) {
            return Ok(false);
        }
    }
    has_its_drops(own, tested, unit)
}

/// A private type may have gained one, with no other change.
fn has_its_drops(
    own: &OwnMir<'_>,
    tested: &mut Tested<'_>,
    unit: &Unit,
) -> Result<bool, IllFormed> {
    let (mut named, mut present) = (Vec::new(), HashSet::new());
    for function in unit.functions() {
        add_run_by(&function.item().get(), &mut named);
        present.insert(function.id());
    }
    for declaration in unit.declarations() {
        add_held_by(&declaration.item().get(), &mut named);
    }

    for id in named {
        if let Some(drop) = drop_for(&own.session.passes.scope, id)
            && present.insert(drop)
            && own_function(own, tested, drop)?.is_some()
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// What a search adds for this id, unless it copies that from a dependency.
fn own_function(
    own: &OwnMir<'_>,
    tested: &mut Tested<'_>,
    id: ItemId,
) -> Result<Option<Named<PackedFunction>>, IllFormed> {
    if let Some(found) = made_up_header(own, id) {
        return Ok(Some(found));
    }
    match derived_drop(own, tested, id) {
        Some(found) => Ok(Some(found)),
        None => plain_header(own, tested, id),
    }
}

/// Unless a dependency has it. One that fails is reported by its own batch.
fn derived_drop(
    own: &OwnMir<'_>,
    tested: &mut Tested<'_>,
    id: ItemId,
) -> Option<Named<PackedFunction>> {
    let (items, passes) = (own.session.items(), &own.session.passes);
    if !is_derivable_drop(items, id) || own.session.imported.body(id).is_some() {
        return None;
    }

    let (mut scratch, mut lowered) = (passes.scratches.take(), Lowered::new());
    let outcome = lower_derived(&passes.scope, &mut scratch, tested, id, &mut lowered);
    passes.scratches.give_back(scratch);
    outcome.ok()?;
    let (_, function) = lowered.functions().first()?;
    Some(Named::new(id, name_of(items, &[], id), function.clone()))
}

/// Or the whole function, if a constant may run it. A dependent gets any other function's header from
/// the interface, unless that hides a type.
fn made_up_header(own: &OwnMir<'_>, id: ItemId) -> Option<Named<PackedFunction>> {
    let items = own.session.items();
    match items.find(id) {
        Some(item) if is_computable(items, item) || !items.hides_in(item.table()) =>
            computable_function(own, item),
        _ => own.generator_of(id)?.exported(id),
    }
}

fn computable_function(own: &OwnMir<'_>, item: &types::Item) -> Option<Named<PackedFunction>> {
    if !is_computable(own.session.items(), item) {
        return None;
    }
    let id = item.id();
    let functions = own.batch_with(id)?.unit.functions();
    Some(functions.iter().find(|it| it.id() == id)?.clone())
}

/// Of a function that no constant can run.
fn plain_header(
    own: &OwnMir<'_>,
    tested: &mut Tested<'_>,
    id: ItemId,
) -> Result<Option<Named<PackedFunction>>, IllFormed> {
    let items = tested.items();
    if !matches!(items.find(id), Some(item) if !is_computable(items, item))
        || own.session.imported.body(id).is_some()
    {
        return Ok(None);
    }
    let Some(header) = own.declared_header(tested, id, &mut lower::Scratch::new())? else {
        return Ok(None);
    };
    Ok(Some(Named::new(id, name_of(items, &[], id), header)))
}

/// The types in a static's value, and what that points to.
fn add_held_by(declaration: &Declaration<'_>, out: &mut Vec<ItemId>) {
    if let Declaration::Static(it) = declaration {
        add_terms(it.terms.clone(), out);
        add_of_constant(&it.initial, out);
    }
}

/// A header has no body, and adds nothing.
fn add_run_by(function: &mir::Function<'_>, out: &mut Vec<ItemId>) {
    if !function.body.is_empty() {
        add_terms(function.generics.terms.clone(), out);
        add_of_body(function.body.clone(), out);
    }
}

fn add_mentioned(declaration: &Declaration<'_>, out: &mut Vec<ItemId>) {
    add_of_declaration(declaration, out);
    if let Declaration::Impl(it) = declaration {
        for method in it.methods.clone() {
            out.push(method.function);
        }
        for constant in it.constants.clone() {
            if let ImplConstant::InStatic(id) = constant {
                out.push(id);
            }
        }
    }
}
