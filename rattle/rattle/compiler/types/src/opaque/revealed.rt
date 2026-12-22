// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts the real type in place of each returned `impl Trait`, and the real witness in place of each of its impls.
//!
//! Real types nest, and as trees they grow exponentially. So nothing here visits an entry twice.

mod fitting;
mod instances;

ghost { from Rattle.types.specs.Internal.Moving use moved_by };
ghost { from Rattle.types.specs.Table use Has };

use crate::{Head, Interner, Item, ItemKind, Items, Lifetime, Origin, Table, Ty, Visibility};
use base::ItemId;
use instances::{Arguments, copy_entry};
use std::collections::HashMap;

/// The name, inside a hidden type or one of its impls, of the alias that says what it stands for.
pub const REAL: &str = "real-one";

/// Why a table can't be revealed.
#[derive(Clone, Copy, Debug)]
pub enum Unrevealed {
    /// This hidden item has no alias yet.
    Unknown(ItemId),
    /// A hidden type is used as `Any`, and its real type isn't that.
    NotAny,
    IllFormed,
}

/// A table that was made from another, with where each of the old types is in it.
#[derive(Drop)]
pub struct Rewritten {
    table: Table,
    moved: Vec<Ty>,
}

impl Item {
    /// Whether it is a returned `impl Trait` or one of its impls. Neither is in MIR.
    #[inline]
    pub fn is_hidden(&self) -> bool {
        match self.kind() {
            ItemKind::Type(it) => matches!(it.origin(), Origin::Opaque(_)),
            ItemKind::Impl(it) => matches!(it.origin(), Origin::Opaque(_)),
            _ => false,
        }
    }

    /// What stands for a lifetime that a real witness leaves out. An impl's own witnesses leave them out too.
    pub fn blank_lifetime(&self) -> Lifetime {
        match self.kind() {
            ItemKind::Impl(_) => Lifetime::Inferred,
            _ => Lifetime::Static,
        }
    }

    /// The alias for this hidden type or one of its impls. `from` has this type's generics.
    pub fn alias_for(&self, hidden: &Item, from: &Table, real: Ty) -> Option<Item> {
        let mut table = self.table().clone();
        let kind = ItemKind::Alias(table.try_push_copy(from, real)?);
        let (path, generics) = (hidden.path().child(REAL), self.generics().clone());
        Item::try_new(path, Visibility::Public, None, table, generics, kind)
    }

    /// A field like `I::Item` has its lifetimes from a witness, so this gives each one those of its bound.
    /// It is `None` if no type in the item has such a field.
    pub fn with_fitted_witnesses(&self, items: &Items) -> Option<Item> {
        let (table, mut has_one) = (self.table(), false);
        for index in 0..table.len() {
            has_one |= fitting::taker_of_parts(
                items,
                table.head_at(Ty::from_index(index)),
            ).is_some();
        }
        if !has_one {
            return None;
        }
        self.rewritten(&Rewritten::fitted(items, table)?)
    }
}

impl Items {
    /// Whether the table mentions a hidden item.
    pub fn hides_in(&self, table: &Table) -> bool {
        for index in 0..table.len() {
            if let Head::Named(id) | Head::Impl(id) = table.head_at(Ty::from_index(index))
                && matches!(self.find(id), Some(item) if item.is_hidden())
            {
                return true;
            }
        }
        false
    }

    /// What a hidden item stands for. That mentions none.
    pub fn real_of(&self, hidden: ItemId) -> Option<(&Table, Ty)> {
        let alias = self.find_child(hidden, REAL)?;
        match alias.kind() {
            ItemKind::Alias(ty) => Some((alias.table(), *ty)),
            _ => None,
        }
    }
}

impl Table {
    /// A table with only this type and its parts.
    pub fn alone(&self, ty: Ty) -> Option<(Table, Ty)> {
        if !self.has(ty) {
            return None;
        }
        let mut to = Interner::new(0);
        let copy = to.copy(self, ty);
        Some((to.finish(), copy))
    }
}

impl Rewritten {
    /// `blank` stands for each lifetime that a witness leaves out.
    pub fn revealing(items: &Items, from: &Table, blank: Lifetime) -> Result<Self, Unrevealed> {
        let mut whole = Rewritten::unchanged(from);
        let mut passes_left = limits::MAX_NORMALIZING_PASSES;
        let written = written_parts(items, from);
        loop {
            let pass = Pass {
                items,
                blank,
                normalizes: passes_left > 0 && whole.table.len() <= limits::MAX_NORMALIZED_ENTRIES,
                written: whole.all_at(&written),
            };
            // A table that a pass made needs no further test.
            if passes_left < limits::MAX_NORMALIZING_PASSES && !pass.may_replace(&whole.table) {
                return Ok(whole);
            }
            let Some(next) = pass.run(&whole.table)? else {
                return Ok(whole);
            };
            whole = whole.then(next);
            passes_left = passes_left.saturating_sub(1);
        }
    }

    /// Each pair is one of its types, and the type of `from` that takes its place. The two tables have the
    /// same parameters.
    pub fn replacing(&self, from: &Table, pairs: &[(Ty, Ty)]) -> Option<Self> {
        let (mut to, mut moved) = (Interner::new(0), Vec::new());
        for index in 0..self.table.len() {
            let ty = Ty::from_index(index);
            let copy = match pairs.iter().find(|it| it.0 == ty) {
                Some(&(_, new)) if from.has(new) => to.copy(from, new),
                Some(_) => return None,
                None => Arguments::of(&self.table, ty, &moved)?.make(&mut to)?,
            };
            moved.push(copy);
        }
        let table = to.finish();
        Some(self.then(Rewritten { table, moved }))
    }

    /// Puts in the number of each `Head::Uncomputed` that has one. Types that become equal get one entry.
    pub fn numbered(from: &Table, numbers: &HashMap<Head, u64>) -> Option<Self> {
        let (mut to, mut moved) = (Interner::new(0), Vec::new());
        for index in 0..from.len() {
            let ty = Ty::from_index(index);
            moved.push(match numbers.get(&from.head_at(ty)) {
                Some(&number) => to.add(Head::Number(number), &[], &[]),
                None => copy_entry(&mut to, from, ty, &moved)?,
            });
        }
        let table = to.finish();
        Some(Rewritten { table, moved })
    }

    pub fn table(&self) -> &Table {
        &self.table
    }

    /// Where a type of the old table is. Any other becomes one that no table has.
    pub fn at(&self, old: Ty) -> Ty
        ensures { result ≡ moved_by self.now old }
    {
        let index = old.index() as usize;
        if index < self.moved.len() {
            self.moved[index]
        } else {
            Ty::from_index(u32::MAX)
        }
    }

    pub fn all_at(&self, old: &[Ty]) -> Vec<Ty> {
        let mut all = Vec::with_capacity(old.len());
        for &ty in old {
            all.push(self.at(ty));
        }
        all
    }

    fn fitted(items: &Items, from: &Table) -> Option<Self> {
        let (mut to, mut moved) = (Interner::new(0), Vec::new());
        for index in 0..from.len() {
            let mut entry = Arguments::of(from, Ty::from_index(index), &moved)?;
            fitting::fit_witnesses(items, &mut to, &mut entry);
            moved.push(entry.make(&mut to)?);
        }
        let table = to.finish();
        Some(Rewritten { table, moved })
    }

    fn unchanged(table: &Table) -> Self {
        let mut moved = Vec::new();
        for index in 0..table.len() {
            moved.push(Ty::from_index(index));
        }
        let table = table.clone();
        Rewritten { table, moved }
    }

    /// `next` was made from this one's table.
    fn then(&self, next: Rewritten) -> Self {
        let moved = next.all_at(&self.moved);
        let Rewritten { table, .. } = next;
        Rewritten { table, moved }
    }
}

/// The parts that a table takes of witnesses that aren't hidden.
fn written_parts(items: &Items, table: &Table) -> Vec<Ty> {
    let mut parts = Vec::new();
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if let (Head::Part(_), &[witness]) = (table.head_at(ty), table.children_at(ty))
            && let Some((item, _)) = impl_at(items, table, witness, Lifetime::Inferred)
            && !item.is_hidden()
        {
            parts.push(ty);
        }
    }
    parts
}

/// Replaces each entry that stands for another, once. What it puts there may need one more pass.
#[derive(Drop)]
struct Pass<'a> {
    items: &'a Items,
    blank: Lifetime,
    /// Whether to replace a part of an impl. A real type has one once its witnesses are given.
    normalizes: bool,
    /// Those that stay all the same.
    written: Vec<Ty>,
}

impl Pass<'_> {
    /// `None` if there is nothing to replace.
    fn run(&self, from: &Table) -> Result<Option<Rewritten>, Unrevealed> {
        let count = from.len() as usize;
        let (mut to, mut moved) = (Interner::with_capacity(0, count), Vec::with_capacity(count));
        let mut has_changed = false;
        for index in 0..from.len() {
            let ty = Ty::from_index(index);
            let replacement = if self.may_stand_for_another(from, ty) {
                self.replacement(&mut to, from, ty, &moved)?
            } else {
                None
            };

            has_changed |= replacement.is_some();
            moved.push(match replacement {
                Some(it) => it,
                None => copy_entry(&mut to, from, ty, &moved).ok_or(Unrevealed::IllFormed)?,
            });
        }

        let table = to.finish();
        Ok(if has_changed {
            Some(Rewritten { table, moved })
        } else {
            None
        })
    }

    fn may_replace(&self, from: &Table) -> bool {
        for index in 0..from.len() {
            if self.may_stand_for_another(from, Ty::from_index(index)) {
                return true;
            }
        }
        false
    }

    fn may_stand_for_another(&self, from: &Table, ty: Ty) -> bool
        requires { Has from.now ty }
    {
        match from.head_at(ty) {
            Head::Named(id) | Head::Impl(id) => match self.items.find(id) {
                Some(item) => item.is_hidden() || self.is_marker(item),
                None => false,
            },
            Head::Part(_) => self.normalizes && !self.written.contains(&ty),
            _ => false,
        }
    }

    fn is_marker(&self, item: &Item) -> bool {
        matches!(item.self_head(), Some(Head::Named(ty)) if self.items.is_returned(ty))
    }

    fn replacement(
        &self,
        to: &mut Interner,
        from: &Table,
        ty: Ty,
        moved: &[Ty],
    ) -> Result<Option<Ty>, Unrevealed> {
        let entry = Arguments::of(from, ty, moved).ok_or(Unrevealed::IllFormed)?;
        match entry.head {
            Head::Named(id) | Head::Impl(id) => self.real(to, id, &entry),
            Head::Part(part) => Ok(self.part(to, part, &entry)),
            _ => Ok(None),
        }
    }

    fn real(
        &self,
        to: &mut Interner,
        id: ItemId,
        at: &Arguments,
    ) -> Result<Option<Ty>, Unrevealed> {
        let Some(item) = self.items.find(id) else {
            return Ok(None);
        };
        if !item.is_hidden() {
            return Ok(self.marker(to, item, at));
        }

        let (table, real) = self.items.real_of(id).ok_or(Unrevealed::Unknown(id))?;
        let mut fitted = None;
        if fitting::may_take_a_part(table, real) && fitting::takes_a_part(table, real) {
            fitted = fitting::fitted(self.items, to, item, at.clone());
        }
        let given = fitted.as_ref().unwrap_or(at);
        match given.instantiate(to, table, real, self.blank) {
            None => Err(Unrevealed::IllFormed),
            instance => Ok(instance),
        }
    }

    /// An interface may give a hidden type an impl of `Send` or `Sync`, which says what its real type has.
    fn marker(&self, to: &mut Interner, item: &Item, at: &Arguments) -> Option<Ty> {
        if let ItemKind::Impl(it) = item.kind()
            && self.is_marker(item)
        {
            let subject = at.instantiate(to, item.table(), it.self_ty(), self.blank)?;
            let marker = self.items.implemented_by(item.id())?;
            return to.try_add(Head::BuiltIn(marker), &[], &[subject]);
        }
        None
    }

    /// It leaves a part that is taken at lifetimes.
    fn part(&self, to: &mut Interner, index: u32, entry: &Arguments) -> Option<Ty> {
        if !entry.lifetimes.is_empty() {
            return None;
        }
        let whole = *entry.terms.first()?;
        let (item, at) = impl_at(self.items, to.table(), whole, self.blank)?;
        let part = at.instantiate(to, item.table(), part_of_impl(item, index)?, self.blank)?;
        // A family numbers its parts apart from the trait around it.
        if at.head != Head::Impl(item.id()) {
            return Some(part);
        }
        Some(fitting::fitted_part(self.items, to, (whole, &at), index, part).unwrap_or(part))
    }
}

/// The impl that a witness is, or that a family has in one, with its arguments.
fn impl_at<'a>(
    items: &'a Items,
    table: &Table,
    witness: Ty,
    blank: Lifetime,
) -> Option<(&'a Item, Arguments)> {
    let given = Arguments::as_is(table, witness)?;
    let index = match given.head {
        Head::Impl(id) => return Some((items.find(id)?, given)),
        Head::Apply(index) => index,
        _ => return None,
    };

    let mut all = Arguments::as_is(table, *given.terms.first()?)?;
    let Head::Impl(outer) = all.head else {
        return None;
    };
    let family = items.family(items.implemented_by(outer)?, index)?;
    let item = items.find(family.impl_in(outer))?;

    all.lifetimes
        .resize(items.find(outer)?.generics().lifetimes().len(), blank);
    all.lifetimes.extend_from_slice(&given.lifetimes);
    all.terms.extend_from_slice(given.terms.get(1..)?);
    if all.terms.len() == item.generics().parameters().len() {
        Some((item, all))
    } else {
        None
    }
}

fn part_of_impl(item: &Item, index: u32) -> Option<Ty> {
    let (table, ItemKind::Impl(it)) = (item.own_table(), item.kind()) else {
        return None;
    };
    for &(part, witness) in it.witnesses() {
        if part == index {
            return Some(witness);
        }
    }
    for &argument in table.children_at(it.implements()?) {
        if table.head_at(argument) == Head::Binding(index) {
            return table.children_at(argument).first().copied();
        }
    }
    None
}
