// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How some objects differ from those of the last link.

use super::image::{Image, Slot};
use super::imports::{self, Difference, Imports};
use super::uses::{Filter, Unsettled};
use super::write;
use object::{
    Batch, Contents, Data, Declaration, Definition, Object, Pointer, Relocation, Run, Symbol,
};
use pool::Pool;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// An object as it was last linked.
#[derive(Drop)]
pub struct Linked {
    object: Arc<Object>,
    pub batches: Vec<(Batch, Filter)>,
    pub imports: Imports,
}

#[partial]
pub fn all_linked(objects: &[Arc<Object>], pool: &Pool) -> Vec<Linked> {
    pool.map(objects, |object| Linked::new(object, pool))
}

impl Linked {
    #[partial]
    fn new(object: &Arc<Object>, pool: &Pool) -> Self {
        Linked {
            object: Arc::clone(object),
            batches: pool.map(object.batches(), |batch| with_filter(batch)),
            imports: Imports::new(object.imports()),
        }
    }
}

fn with_filter(batch: &Batch) -> (Batch, Filter) {
    (batch.clone(), Filter::of(batch))
}

/// Also gives those symbols, in order.
fn by_first_symbol(batches: Vec<(Batch, Filter)>) -> (Vec<u128>, HashMap<u128, (Batch, Filter)>) {
    let (mut keys, mut all) = (Vec::new(), HashMap::with_capacity(batches.len()));
    for it in batches {
        let key = first_key(&it.0);
        keys.push(key);
        all.insert(key, it);
    }
    (keys, all)
}

/// No symbol has the key of an empty batch.
fn first_key(batch: &Batch) -> u128 {
    match batch.definitions().first() {
        Some(first) => first.symbol().key(),
        None => u128::MAX,
    }
}

/// A number here is the position of an object.
#[derive(Drop)]
pub struct Changes {
    removed: Vec<Batch>,
    added: Vec<(usize, Batch)>,
    with_new_imports: Vec<usize>,
    imports: Difference,
}

/// What placing the new definitions leaves to do.
#[derive(Drop)]
struct Placed<'a> {
    /// The old definitions that nothing has replaced yet. The image still has them.
    earlier: HashMap<u128, &'a Definition>,
    to_write: Vec<&'a Definition>,
    /// Their imports have to be checked again.
    redeclared: Vec<Symbol>,
    /// Their uses have to be looked at again.
    unsettled: Unsettled,
}

impl Changes {
    /// Brings `linked` up to date. It gives `None` if the number of objects has changed.
    pub fn take(linked: &mut Vec<Linked>, objects: &[Arc<Object>]) -> Option<Self> {
        if linked.len() != objects.len() {
            return None;
        }

        let mut changes = Changes {
            removed: Vec::new(),
            added: Vec::new(),
            with_new_imports: Vec::new(),
            imports: Difference {
                added: Vec::new(),
                dropped: HashSet::new(),
            },
        };
        for position in 0..objects.len() {
            changes.compare(position, &mut linked[position], &objects[position])?;
        }
        Some(changes)
    }

    fn compare(&mut self, position: usize, old: &mut Linked, object: &Arc<Object>) -> Option<()> {
        if Arc::ptr_eq(&old.object, object) {
            return Some(());
        }
        let earlier = std::mem::replace(&mut old.object, Arc::clone(object));

        self.compare_batches(position, &mut old.batches, object.batches());
        self.compare_imports(
            position,
            &mut old.imports,
            earlier.imports(),
            object.imports(),
        )
    }

    fn compare_imports(
        &mut self,
        position: usize,
        imports: &mut Imports,
        old: &[Declaration],
        new: &[Declaration],
    ) -> Option<()> {
        let (first, last) = same_ends(old, new);
        let (old, new) = (&old[first..old.len() - last], &new[first..new.len() - last]);
        if old.is_empty() && new.is_empty() {
            return Some(());
        }
        self.with_new_imports.push(position);
        imports.replace(old, new, &mut self.imports)
    }

    fn compare_batches(&mut self, position: usize, all: &mut Vec<(Batch, Filter)>, new: &[Batch]) {
        let (first, last) = same_ends(all.as_slice(), new);
        let mut after = all.split_off(all.len() - last);
        let (keys, mut unmatched) = by_first_symbol(all.split_off(first));

        'matching: for batch in &new[first..new.len() - last] {
            all.push(self.find_or_add(position, batch, &mut unmatched));
        }
        'removing: for key in &keys {
            if let Some((batch, _)) = unmatched.remove(key) {
                self.removed.push(batch);
            }
        }
        all.append(&mut after);
    }

    fn find_or_add(
        &mut self,
        position: usize,
        batch: &Batch,
        unmatched: &mut HashMap<u128, (Batch, Filter)>,
    ) -> (Batch, Filter) {
        if let Some((old, filter)) = unmatched.remove(&first_key(batch)) {
            if old.is_shared_with(batch) {
                return (old, filter);
            }
            self.add_difference(position, &old, batch);
        } else {
            self.added.push((position, batch.clone()));
        }
        with_filter(batch)
    }

    /// An edit leaves most definitions as far from the start as they were, or else from the end.
    fn add_difference(&mut self, position: usize, old: &Batch, new: &Batch) {
        let (these, those) = (old.definitions(), new.definitions());
        let first = same_at_start(these, those);
        let last = same_at_end(&these[first..], &those[first..]);
        self.removed.push(old.part(first, these.len() - last));
        self.added
            .push((position, new.part(first, those.len() - last)));
    }

    /// Places and writes the new definitions. It gives the symbols whose uses have to be looked at again.
    pub fn apply(&self, linked: &[Linked], image: &mut Image) -> Option<Unsettled> {
        let mut placed = Placed {
            earlier: HashMap::new(),
            to_write: Vec::new(),
            redeclared: Vec::new(),
            unsettled: Unsettled::new(&self.imports.dropped, &self.with_new_imports),
        };

        placed.note_all(self.removed.as_slice())?;
        placed.place_all(self.added.as_slice(), image)?;
        placed.remove_rest(self.removed.as_slice(), image)?;

        self.check_imports(linked, placed.redeclared.as_slice(), image)?;
        write::definitions(placed.to_write.as_slice(), linked, image)?;

        let Placed { unsettled, .. } = placed;
        Some(unsettled)
    }

    fn check_imports(&self, linked: &[Linked], redeclared: &[Symbol], image: &Image) -> Option<()> {
        'added: for import in &self.imports.added {
            imports::check(import, image)?;
        }
        'all: for object in linked {
            object.imports.check_some(redeclared, image)?;
        }
        Some(())
    }
}

impl<'a> Placed<'a> {
    fn note_all(&mut self, batches: &'a [Batch]) -> Option<()> {
        for batch in batches {
            self.note(batch.definitions())?;
        }
        Some(())
    }

    fn note(&mut self, definitions: &'a [Definition]) -> Option<()> {
        for it in definitions {
            if self.earlier.insert(it.symbol().key(), it).is_some() {
                return None;
            }
        }
        Some(())
    }

    fn place_all(&mut self, batches: &'a [(usize, Batch)], image: &mut Image) -> Option<()> {
        for it in batches {
            self.place_batch(it.0, it.1.definitions(), image)?;
        }
        Some(())
    }

    /// It goes backward, since a label has the address of the function after it.
    fn place_batch(
        &mut self,
        object: usize,
        definitions: &'a [Definition],
        image: &mut Image,
    ) -> Option<()> {
        let mut next = None;
        for it in definitions.iter().rev() {
            let slot = self.place(object, it, next, image)?;
            next = if matches!(it.symbol(), Symbol::Function(_)) {
                Some(slot.address)
            } else {
                None
            };
        }
        Some(())
    }

    fn place(
        &mut self,
        object: usize,
        definition: &'a Definition,
        next: Option<u64>,
        image: &mut Image,
    ) -> Option<Slot> {
        let symbol = definition.symbol();
        let Some(earlier) = self.earlier.remove(&symbol.key()) else {
            self.to_write.push(definition);
            let slot = image.place(object, definition, None, next)?;
            image.insert(definition, slot)?;
            return Some(slot);
        };

        let before = image.slot(symbol)?;
        let is_redeclared = !earlier.declaration().matches(definition.declaration());
        if is_redeclared {
            self.redeclared.push(symbol);
        }
        if is_in_place(object, definition, earlier, before) {
            if is_redeclared {
                image.replace(definition, before);
            }
            return Some(before);
        }

        self.to_write.push(definition);
        let slot = image.place(object, definition, Some(before), next)?;
        if before.address != slot.address || before.object != slot.object {
            self.unsettled.add(symbol, before.object);
            self.unsettled.add(symbol, slot.object);
        }
        image.replace(definition, slot);
        Some(slot)
    }

    fn remove_rest(&mut self, batches: &[Batch], image: &mut Image) -> Option<()> {
        'batches: for batch in batches {
            'definitions: for it in batch.definitions() {
                self.remove_if_left(it.symbol(), image)?;
            }
        }
        Some(())
    }

    /// Its bytes stay, unused, until the next whole link.
    fn remove_if_left(&mut self, symbol: Symbol, image: &mut Image) -> Option<()> {
        let Some(definition) = self.earlier.remove(&symbol.key()) else {
            return Some(());
        };
        let slot = image.take(symbol)?;

        // A thread local would go on taking room from every stack, and a whole link needs its start.
        if matches!(definition.contents(), Contents::ThreadLocal(..))
            || matches!(symbol, Symbol::Runtime(_))
        {
            return None;
        }

        image.unlist(slot);
        self.redeclared.push(symbol);
        self.unsettled.add(symbol, slot.object);
        Some(())
    }
}

/// Something that the last link had.
trait Earlier<New> {
    fn is_still(&self, new: &New) -> bool;
}

impl Earlier<Declaration> for Declaration {
    fn is_still(&self, new: &Declaration) -> bool {
        self.matches(new)
    }
}

impl Earlier<Batch> for (Batch, Filter) {
    fn is_still(&self, new: &Batch) -> bool {
        self.0.is_shared_with(new)
    }
}

/// An edit leaves most things as far from the start as they were, or else from the end. This gives how
/// many are the same at each.
fn same_ends<Old: Earlier<New>, New>(old: &[Old], new: &[New]) -> (usize, usize)
    ensures { (result.0 + result.1 ≤ length old.now) × (result.0 + result.1 ≤ length new.now) }
{
    let (shorter, mut first, mut last) = (old.len().min(new.len()), 0, 0);
    while first < shorter && old[first].is_still(&new[first]) {
        first += 1;
    }
    while last < shorter - first && old[old.len() - 1 - last].is_still(&new[new.len() - 1 - last]) {
        last += 1;
    }
    (first, last)
}

/// How many of the first are the same. A label goes with the function after it.
fn same_at_start(old: &[Definition], new: &[Definition]) -> usize
    ensures { (result ≤ length old.now) × (result ≤ length new.now) }
{
    let mut count = 0;
    for index in 0..old.len().min(new.len()) {
        if !is_unchanged(&old[index], &new[index]) {
            break;
        }
        if !is_label(&new[index]) {
            count = index + 1;
        }
    }
    count
}

/// The same for the last.
fn same_at_end(old: &[Definition], new: &[Definition]) -> usize
    ensures { (result ≤ length old.now) × (result ≤ length new.now) }
{
    let mut count = 0;
    for index in 0..old.len().min(new.len()) {
        if !is_unchanged(&old[old.len() - 1 - index], &new[new.len() - 1 - index]) {
            break;
        }
        if !follows_label(new, new.len() - 1 - index) {
            count = index + 1;
        }
    }
    count
}

fn follows_label(all: &[Definition], position: usize) -> bool
    requires { position ≤ length all.now }
{
    0 < position && is_label(&all[position - 1])
}

fn is_unchanged(old: &Definition, new: &Definition) -> bool {
    old.declaration().matches(new.declaration()) && is_same(old.contents(), new.contents())
}

/// Whether the file already has all of this definition in the old slot.
fn is_in_place(object: usize, definition: &Definition, earlier: &Definition, slot: Slot) -> bool {
    slot.object == object
        && !is_label(definition)
        && is_same(earlier.contents(), definition.contents())
}

/// A *label* is code with no bytes, such as the thunk of a function that needs none.
pub fn is_label(definition: &Definition) -> bool {
    matches!(definition.contents(), Contents::Code(code) if code.bytes().is_empty())
}

fn is_same(old: &Contents, new: &Contents) -> bool {
    match (old, new) {
        (Contents::Code(a), Contents::Code(b)) => {
            a.bytes() == b.bytes() && are_same_relocations(a.relocations(), b.relocations())
        }
        (Contents::Constant(a), Contents::Constant(b))
        | (Contents::Variable(a), Contents::Variable(b)) => is_same_data(a, b),
        (Contents::Zeroed(..), Contents::Zeroed(..))
        | (Contents::ThreadLocal(..), Contents::ThreadLocal(..))
        | (Contents::Cache(..), Contents::Cache(..)) => {
            old.size() == new.size() && old.align() == new.align()
        }
        _ => false,
    }
}

fn is_same_data(old: &Data, new: &Data) -> bool {
    are_same_runs(old.bytes().runs(), new.bytes().runs())
        && old.align() == new.align()
        && are_same_pointers(old.pointers(), new.pointers())
}

/// Equal bytes that are split differently count as different, which only costs a patch.
fn are_same_runs(old: &[Run], new: &[Run]) -> bool {
    for (index, a) in old.iter().enumerate() {
        if !matches!(new.get(index), Some(b) if a.parts().0 == b.parts().0 && a.parts().1 == b.parts().1)
        {
            return false;
        }
    }
    old.len() == new.len()
}

fn are_same_pointers(old: &[Pointer], new: &[Pointer]) -> bool {
    for (index, a) in old.iter().enumerate() {
        if !matches!(new.get(index), Some(b) if a.offset() == b.offset() && a.target() == b.target() && a.addend() == b.addend())
        {
            return false;
        }
    }
    old.len() == new.len()
}

fn are_same_relocations(old: &[Relocation<Symbol>], new: &[Relocation<Symbol>]) -> bool {
    for (index, a) in old.iter().enumerate() {
        if !matches!(new.get(index), Some(b) if a.offset() == b.offset() && a.field() == b.field() && a.target() == b.target())
        {
            return false;
        }
    }
    old.len() == new.len()
}
