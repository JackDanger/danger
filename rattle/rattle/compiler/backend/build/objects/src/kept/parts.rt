// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The code that is kept, by what it was made for.

ghost { from Rattle.objects.specs.Positions use AreBelow };
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from native.Bool use eqb as nat_eq };

use crate::claims::Instances;
use crate::emitted::Emitted;
use crate::linking::{declare, relied_on};
use base::ItemId;
use fallback::{Fallback, Loss};
use limits::FUNCTIONS_PER_KEPT_BATCH;
use object::{Batch, Declaration, Object, Symbol};
use specializer::Library;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Drop)]
pub(super) struct Parts {
    made: Grouped,
    /// How many parts call each instance.
    callers: HashMap<ItemId, u32>,
    /// The instances that have lost their code or a caller.
    in_doubt: Vec<ItemId>,
    imports: BTreeMap<u128, Import>,
    noted: HashMap<ItemId, Vec<Fallback>>,
    /// How many parts have been removed.
    removed: usize,
}

#[derive(Drop)]
struct Grouped {
    by_id: HashMap<ItemId, Part>,
    groups: Vec<Group>,
    ghost has_groups: {
        (id : ℕ) (part : _) → get nat_eq by_id id ≡ Some part → part.group < length groups
    },
}

/// One item's or instance's definitions.
#[derive(Drop)]
struct Part {
    group: usize,
    is_item: bool,
    is_declared: bool,
    instances: Vec<ItemId>,
    imports: Vec<u128>,
}

/// The parts that were made together.
#[derive(Drop)]
struct Group {
    whole: Batch,
    /// Where each that is left starts and ends, in order.
    members: Vec<(ItemId, usize, usize)>,
}

#[derive(Drop)]
struct Import {
    id: ItemId,
    symbol: Symbol,
    users: u32,
    /// No relocation shows which part relies on a layout, so this stays.
    is_laid_out: bool,
    is_looked_up: bool,
    /// It is `None` for an item of the crate.
    declaration: Option<Declaration>,
}

impl Grouped {
    fn new() -> Self {
        Grouped {
            by_id: HashMap::new(),
            groups: Vec::new(),
        }
    }

    fn remove(&mut self, id: ItemId) -> Option<Part>
        ensures { length self.new.groups ≡ length self.old.groups }
    {
        let part = self.by_id.remove(&id)?;
        self.groups[part.group].remove(id);
        Some(part)
    }

    /// Gives the position of a new group, which is empty.
    fn open(&mut self) -> usize
        ensures { result < length self.new.groups }
    {
        let position = self.groups.len();
        self.groups.push(Group {
            whole: Batch::new(Vec::new()),
            members: Vec::new(),
        });
        position
    }

    fn insert(&mut self, id: ItemId, part: Part)
        requires { part.group < length self.old.groups }
        ensures { length self.new.groups ≡ length self.old.groups }
    {
        self.by_id.insert(id, part);
    }

    fn fill(&mut self, position: usize, group: Group)
        requires { position < length self.old.groups }
    {
        self.groups[position] = group;
    }
}

impl Parts {
    pub(super) fn new() -> Self {
        Parts {
            made: Grouped::new(),
            callers: HashMap::new(),
            in_doubt: Vec::new(),
            imports: BTreeMap::new(),
            noted: HashMap::new(),
            removed: 0,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.made.by_id.is_empty()
    }

    pub(super) fn has_removed(&self) -> bool {
        self.removed > 0
    }

    /// Removed parts take memory until all of their group is gone.
    pub(super) fn is_sparse(&self) -> bool {
        self.removed / 2 > self.made.by_id.len()
    }

    /// Whether it is the id of something that is no item.
    pub(super) fn has_copy(&self, id: ItemId) -> bool {
        matches!(self.made.by_id.get(&id), Some(part) if !part.is_item)
    }

    /// A declared instance takes its declaration along.
    pub(super) fn remove(&mut self, id: ItemId) {
        if self.remove_one(id) {
            self.remove_one(object::declaration_of_copy(id));
        }
    }

    /// Says whether it was declared.
    fn remove_one(&mut self, id: ItemId) -> bool
        ensures { length self.new.made.groups ≡ length self.old.made.groups }
    {
        let Some(part) = self.made.remove(id) else {
            return false;
        };
        self.removed = self.removed.saturating_add(1);
        self.noted.remove(&id);
        if !part.is_item {
            self.in_doubt.push(id);
        }

        'instances: for &callee in &part.instances {
            if let Some(count) = self.callers.get_mut(&callee) {
                *count = count.saturating_sub(1);
            }
            self.in_doubt.push(callee);
        }
        'imports: for key in &part.imports {
            if let Some(import) = self.imports.get_mut(key) {
                import.users = import.users.saturating_sub(1);
            }
        }
        part.is_declared
    }

    /// Adds those at these positions. One replaces a part with its id.
    pub(super) fn add(
        &mut self,
        library: &Library<'_, '_>,
        instances: &Instances,
        mut emitted: Vec<Emitted>,
        order: &[usize],
    )
        requires { AreBelow (length emitted) order.now }
    {
        let mut made = HashSet::new();
        'made: for it in &emitted {
            made.insert(it.id);
        }
        'groups: for cut in parallel::cuts(order.len(), FUNCTIONS_PER_KEPT_BATCH) {
            let group = self.made.open();
            let (mut definitions, mut members) = (Vec::new(), Vec::new());
            'members: for index in cut.start()..cut.end() {
                let it = &mut emitted[order[index]];
                self.remove_one(it.id);
                let start = definitions.len();
                definitions.append(&mut it.definitions);
                members.push((it.id, start, definitions.len()));
                let part = self.part_for(library, instances, &made, it, group);
                self.made.insert(it.id, part);
            }
            let whole = Batch::new(definitions);
            self.made.fill(group, Group { whole, members });
        }
        'unreached: for it in &emitted {
            if !it.definitions.is_empty() {
                self.import_for_good(library, instances, &made, it);
            }
        }
    }

    /// A whole compile also imports what the code that it drops refers to.
    fn import_for_good(
        &mut self,
        library: &Library<'_, '_>,
        instances: &Instances,
        made: &HashSet<ItemId>,
        dropped: &Emitted,
    ) {
        for &(id, symbol) in &dropped.symbols {
            if !instances.contains_key(&id) && !made.contains(&id) && !library.is_own(id) {
                self.import(id, symbol).is_laid_out = true;
            }
        }
    }

    fn part_for(
        &mut self,
        library: &Library<'_, '_>,
        instances: &Instances,
        made: &HashSet<ItemId>,
        emitted: &Emitted,
        group: usize,
    ) -> Part
        ensures same { self.new.made ≡ self.old.made }
        ensures group { result.group ≡ group }
    {
        let mut part = Part {
            group,
            is_item: library.is_own(emitted.id),
            is_declared: emitted.is_declared,
            instances: Vec::new(),
            imports: Vec::new(),
        };
        for &(id, symbol) in &emitted.symbols {
            if instances.contains_key(&id) {
                if id != emitted.id {
                    let count = self.callers.entry(id).or_insert(0);
                    *count = count.saturating_add(1);
                    part.instances.push(id);
                }
            } else if !made.contains(&id) && !library.is_own(id) {
                let import = self.import(id, symbol);
                import.users = import.users.saturating_add(1);
                part.imports.push(symbol.key());
            }
        }
        part
    }

    fn import(&mut self, id: ItemId, symbol: Symbol) -> &mut Import
        ensures { self.new.made ≡ self.old.made }
    {
        self.imports.entry(symbol.key()).or_insert(Import {
            id,
            symbol,
            users: 0,
            is_laid_out: false,
            is_looked_up: false,
            declaration: None,
        })
    }

    pub(super) fn add_noted(&mut self, noted: Vec<(ItemId, Vec<Fallback>)>) {
        for (id, fallbacks) in noted {
            if self.made.by_id.contains_key(&id) {
                self.noted.insert(id, fallbacks);
            }
        }
    }

    pub(super) fn add_laid_out(&mut self, library: &Library<'_, '_>, ids: &[ItemId]) {
        for &id in ids {
            if !library.is_own(id) {
                self.import(id, relied_on(library, id)).is_laid_out = true;
            }
        }
    }

    /// Gives the instances that nothing calls any more. It is `None` if one that is called is missing.
    pub(super) fn remove_unused(&mut self) -> Option<Vec<ItemId>> {
        let mut unused = Vec::new();
        while let Some(id) = self.in_doubt.pop() {
            let is_called = matches!(self.callers.get(&id), Some(count) if *count > 0);
            match self.made.by_id.get(&id) {
                None if is_called => return None,
                Some(part) if !is_called && !part.is_declared => {
                    self.remove_one(id);
                    unused.push(id);
                }
                _ => {}
            }
            if !is_called {
                self.callers.remove(&id);
            }
        }
        Some(unused)
    }

    /// Gives the items that have to be looked up.
    pub(super) fn forget_imports(&mut self, changed: &[ItemId]) -> Vec<ItemId> {
        let (changed, mut ids): (HashSet<ItemId>, _) = (
            changed.iter().copied().collect(),
            Vec::new(),
        );
        for it in self.imports.values_mut() {
            it.is_looked_up &= !changed.contains(&it.id);
            if !it.is_looked_up {
                ids.push(it.id);
            }
        }
        ids.sort_unstable();
        ids.dedup();
        ids
    }

    pub(super) fn object(&mut self, library: &Library<'_, '_>) -> Object {
        let mut batches = Vec::with_capacity(self.made.groups.len());
        for group in &self.made.groups {
            group.add_runs(&mut batches);
        }
        Object::from_batches(batches, self.imported(library))
    }

    fn imported(&mut self, library: &Library<'_, '_>) -> Vec<Declaration> {
        let mut all = Vec::with_capacity(self.imports.len());
        for it in self.imports.values_mut() {
            if !it.is_looked_up {
                let is_foreign = !library.is_own(it.id);
                it.declaration = declare(library, it.id, it.symbol).filter(|_| is_foreign);
                it.is_looked_up = true;
            }
            if (it.users > 0 || it.is_laid_out)
                && let Some(declaration) = &it.declaration
            {
                all.push(declaration.clone());
            }
        }
        all
    }

    pub(super) fn fallbacks(&self) -> Vec<Fallback> {
        let mut all = Vec::new();
        'parts: for noted in self.noted.values() {
            'notes: for it in noted {
                all.push(copy_of(it));
            }
        }
        all
    }
}

impl Group {
    fn remove(&mut self, id: ItemId) {
        self.members.retain(|it| it.0 != id);
        if self.members.is_empty() {
            self.whole = Batch::new(Vec::new());
        }
    }

    /// A run of members that are left is the same batch each time.
    fn add_runs(&self, out: &mut Vec<Batch>) {
        let (mut start, mut end) = (0usize, 0usize);
        for &(_, first, last) in &self.members {
            if first != end {
                self.add_run(start, end, out);
                start = first;
            }
            end = last;
        }
        self.add_run(start, end, out);
    }

    fn add_run(&self, start: usize, end: usize, out: &mut Vec<Batch>) {
        if start < end && end <= self.whole.definitions().len() {
            out.push(self.whole.part(start, end));
        }
    }
}

fn copy_of(it: &Fallback) -> Fallback {
    let loss = match &it.loss {
        Loss::OnePass => Loss::OnePass,
        Loss::Unsimplified => Loss::Unsimplified,
        Loss::PartlySimplified => Loss::PartlySimplified,
        Loss::PlainFrame => Loss::PlainFrame,
        Loss::Unspecialized => Loss::Unspecialized,
        Loss::Outgrown { id } => Loss::Outgrown { id: *id },
        Loss::Shared { caller } => Loss::Shared {
            caller: caller.clone(),
        },
        Loss::Called { caller } => Loss::Called {
            caller: caller.clone(),
        },
    };
    Fallback {
        function: it.function.clone(),
        loss,
        cause: it.cause,
    }
}
