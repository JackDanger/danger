// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` is a type of its own while bodies are typed and borrow checked.
//!
//! Its one field has the real type, which until then only the function that returns it sees. The
//! real type then takes its place, so a caller's code depends on it, and a caller's proof may.
//!
//! A function may return several. Those that are written are numbered first, in order, and then one for
//! each associated type that they leave open.

pub(crate) mod revealed;

ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, sort_at };
ghost { from Rattle.types.specs.Fits use FitsKind };
ghost { from Rattle.types.specs.Internal.Hidden use AreImplsOfReturned };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasParametersOf };
ghost { from Rattle.types.specs.Layout.Storage use Table };
ghost { from Rattle.types.specs.Checks.Strict use returned_impl_name };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::item::has_types;
use crate::{
    Definition, Field, Form, Head, Item, ItemKind, Items, Level, Lifetime, Origin, ProofView,
    Table, Ty, Variant,
};
use base::checked::to_u32;
use base::{ItemId, Name, SmallVec};
use walk::{Postorder, Step};

/// The first type's name, inside the function. Source can't spell it.
pub const RETURNED: &str = "returned-type";

impl Item {
    /// The type of the first `impl Trait` in a function's result.
    #[inline]
    pub fn returned_type(&self) -> Option<ItemId> {
        let ItemKind::Function(signature) = self.kind() else {
            return None;
        };
        let table = self.own_table();
        let output = *table.children_at(signature.ty()).first()?;
        if matches!(table.head_at(output), Head::Scalar(_) | Head::Parameter(_)) {
            return None;
        }

        let id = self.id().child(RETURNED);
        if table.contains_at(output, Head::Named(id)) {
            Some(id)
        } else {
            None
        }
    }

    /// The type as its own function sees it. The table has the same generics, and `field`.
    pub fn with_field(&self, table: Table, field: Ty) -> Option<Item> {
        let kind = self.kind_with_field(field)?;
        let (path, generics) = (self.path().clone(), self.generics().clone());
        Item::try_new(path, self.visibility(), None, table, generics, kind)
    }

    fn kind_with_field(&self, field: Ty) -> Option<ItemKind>
        ensures { IfSome result λ kind. (table : Table) → Has table field → FitsKind table kind }
    {
        let ItemKind::Type(opaque) = self.kind() else {
            return None;
        };
        // It is pinned with the whole, so that a future can be polled.
        let only = Field::new(Name::new("0"), 0, self.visibility(), true, field);
        Some(ItemKind::Type(Definition::new(
            Origin::Derived,
            ProofView::Plain,
            false,
            false,
            None,
            opaque.variances().to_vec(),
            opaque.drop_uses().to_vec(),
            vec![Variant::new(Name::new(""), Form::Braces, vec![only], false)],
        )))
    }

    /// Of a type that `with_field` gave.
    pub fn only_field(&self) -> Option<Ty>
        ensures { HasItsTypes self.now → HasAny self.now.table result }
    {
        match self.kind() {
            ItemKind::Type(it) => Some(it.variants().first()?.fields().first()?.ty()),
            _ => None,
        }
    }

    /// Numbers the inferred lifetimes in that field's type from `first` on, and gives each its number's
    /// value. Also gives the next number. `None` unless the item is a type.
    pub fn with_field_lifetimes<F: Drop + Fn(u32) -> Lifetime>(
        &self,
        unfilled: Ty,
        first: u32,
        value_of: &F,
    ) -> Option<(Item, u32)>
        requires unfilled { Has self.now.table unfilled }
        requires callable { ((arguments : _) → F-Fn.pre value_of.now arguments) }
    {
        let (mut table, mut count) = (self.own_table().clone(), first);
        let field = table.push_filled(self.table(), unfilled, value_of, &mut count);
        let kind = self.kind_with_field(field)?;
        let (path, generics) = (self.path().clone(), self.generics().copy());
        let item = Item::from_parts(path, self.visibility(), None, table, generics, kind);
        Some((item, count))
    }
}

impl Items {
    /// The `'a`, if the item is the type of a returned `impl Trait + 'a`.
    pub fn promised_by(&self, id: ItemId) -> Option<Lifetime> {
        match self.find(id)?.kind() {
            ItemKind::Type(it) => it.promised(),
            _ => None,
        }
    }
}

impl Table {
    /// A copy of its first types.
    pub fn first(&self, len: u32) -> Table {
        let mut first = self.clone();
        first.truncate(len);
        first
    }

    /// Gives `None` if it lacks one of the children.
    pub fn try_push(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Option<Ty> {
        if has_types(self, children) {
            Some(self.push_with_levels(head, lifetimes, levels, children))
        } else {
            None
        }
    }

    /// Gives `None` if `from` lacks the type, or this table lacks one of its generic parameters.
    pub fn try_push_copy(&mut self, from: &Table, ty: Ty) -> Option<Ty> {
        if from.has(ty) && self.missing_parameter(from).is_none() {
            Some(self.push_copy_at(from, ty))
        } else {
            None
        }
    }

    pub fn push_copy_at(&mut self, from: &Table, ty: Ty) -> Ty
        requires ty { Has from.now ty }
        requires parameters { HasParametersOf self.old from.now }
        ensures grows { Grows self.old self.new }
        ensures has { Has self.new result }
    {
        // A part that repeats is copied once.
        let (mut walk, mut copies) = (Postorder::new(ty), vec![None; from.len() as usize]);
        loop {
            match walk.step() {
                Step::Enter(part) if matches!(from.head_at(part), Head::Parameter(_)) => {
                    walk.finish(part)
                }
                Step::Enter(part) if let Some(copy) = copies[part.index() as usize] => {
                    walk.finish(copy)
                }
                Step::Enter(part) => walk.open(part, from.children_at(part)),
                Step::Leave(part) => {
                    let copy = self.push_with_levels(
                        from.head_at(part),
                        from.lifetimes_at(part),
                        from.levels(part),
                        walk.results(),
                    );
                    copies[part.index() as usize] = Some(copy);
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// A parameter of `from` that is past this table's end.
    pub fn missing_parameter(&self, from: &Table) -> Option<Ty>
        ensures none { result ≡ None → HasParametersOf self.now from.now }
        ensures some { IfSome result (λ ty. ¬ Has self.now ty) }
    {
        for index in self.len()..from.len() {
            let ty = Ty::from_index(index);
            if matches!(from.head_at(ty), Head::Parameter(_)) {
                return Some(ty);
            }
        }
        None
    }

    /// A copy of one of its types. Each part whose head is in `old` becomes the type at that index of `new`.
    pub fn push_replaced(&mut self, ty: Ty, old: &[Head], new: &[Ty]) -> Ty
        requires { Has self.old ty × HasAll self.old new.now }
        ensures grows { Grows self.old self.new }
        ensures has { Has self.new result }
    {
        let mut walk = Postorder::new(ty);
        loop {
            match walk.step() {
                Step::Enter(part) if let Some(it) = replacement(self.head_at(part), old, new) => {
                    walk.finish(it)
                }
                Step::Enter(part) if !self.contains_any(part, old) => walk.finish(part),
                Step::Enter(part) => walk.open(part, self.children_at(part)),
                Step::Leave(part) => {
                    let lifetimes = SmallVec::from_slice(self.lifetimes_at(part));
                    let levels = SmallVec::from_slice(self.levels(part));
                    let copy = self.push_with_levels(
                        self.head_at(part),
                        lifetimes.as_slice(),
                        levels.as_slice(),
                        walk.results(),
                    );
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    fn has_inferred(&self, ty: Ty) -> bool
        requires { Has self.now ty }
    {
        self.any_part(ty, |part| {
            self.lifetimes_at(part).contains(&Lifetime::Inferred)
        })
    }

    /// This table starts as a copy of `from`.
    fn push_filled<F: Drop + Fn(u32) -> Lifetime>(
        &mut self,
        from: &Table,
        ty: Ty,
        value_of: &F,
        count: &mut u32,
    ) -> Ty
        requires ty { Has from.now ty }
        requires copy { Grows from.now self.old }
        requires callable { ((arguments : _) → F-Fn.pre value_of.now arguments) }
        ensures grows { Grows self.old self.new }
        ensures has { Has self.new result }
    {
        // A part's lifetimes are numbered before its children's, so it waits with its first number.
        let mut walk = Postorder::new((ty, 0));
        loop {
            match walk.step() {
                Step::Enter((part, _)) if !from.has_inferred(part) => walk.finish(part),
                Step::Enter((part, _)) => {
                    walk.open_with((part, *count), from.children_at(part), 0);
                    *count = count_inferred(from.lifetimes_at(part), *count);
                }
                Step::Leave((part, first)) => {
                    let lifetimes = fill_inferred(from.lifetimes_at(part), first, value_of);
                    let copy = self.push_with_levels(
                        from.head_at(part),
                        lifetimes.as_slice(),
                        from.levels(part),
                        walk.results(),
                    );
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    pub fn contains_at(&self, ty: Ty, head: Head) -> bool
        requires { Has self.now ty }
    {
        self.any_part(ty, |part| self.head_at(part) == head)
    }

    pub fn contains_any(&self, ty: Ty, heads: &[Head]) -> bool
        requires { Has self.now ty }
    {
        self.any_part(ty, |part| heads.contains(&self.head_at(part)))
    }
}

fn replacement(head: Head, old: &[Head], new: &[Ty]) -> Option<Ty>
    ensures { (table : Table) → HasAll table new.now → HasAny table result }
{
    for index in 0..new.len() {
        if index < old.len() && old[index] == head {
            return Some(new[index]);
        }
    }
    None
}

/// Counts on from `first`.
pub(crate) fn count_inferred(lifetimes: &[Lifetime], first: u32) -> u32 {
    let mut count = first;
    for &lifetime in lifetimes {
        if lifetime == Lifetime::Inferred {
            // Each becomes a row of a table, so too many would fill it.
            count = to_u32(count as usize + 1);
        }
    }
    count
}

/// Numbers the inferred lifetimes from `first` on, and gives each its number's value.
pub(crate) fn fill_inferred<F: Drop + Fn(u32) -> Lifetime>(
    lifetimes: &[Lifetime],
    first: u32,
    value_of: &F,
) -> SmallVec<Lifetime>
    requires { ((arguments : _) → F-Fn.pre value_of.now arguments) }
{
    let (mut filled, mut number) = (SmallVec::new(), first);
    for &lifetime in lifetimes {
        if lifetime == Lifetime::Inferred {
            filled.push(value_of(number));
            number = to_u32(number as usize + 1);
        } else {
            filled.push(lifetime);
        }
    }
    filled
}

pub fn returned_type_name(index: usize) -> String {
    if index == 0 {
        return format!("{}", RETURNED);
    }
    format!("{}-{}", RETURNED, to_u32(index) as u64 + 1)
}

/// The name of one of the type's impls, inside the type.
pub fn returned_impl_name(index: usize) -> String
    ensures name { result ≡ returned_impl_name index }
    ensures few { index ≤ 4294967295 }
{
    format!("impl-{}", to_u32(index) as u64 + 1)
}

impl Items {
    /// An impl's trait.
    pub fn implemented_by(&self, owner: ItemId) -> Option<ItemId> {
        let item = self.find(owner)?;
        let ItemKind::Impl(it) = item.kind() else {
            return None;
        };
        match item.own_table().head_at(it.implements()?) {
            Head::Bound { trait_id, .. } => Some(trait_id),
            _ => None,
        }
    }

    pub fn is_returned(&self, ty: ItemId) -> bool
        ensures { IsTrue result → sort_at self.now ty ≡ Some Sort.Data }
    {
        let Some(item) = self.find_known(ty) else {
            return false;
        };
        matches!(item.kind(), ItemKind::Type(it) if matches!(it.origin(), Origin::Opaque(_)))
    }

    /// Whether it is an impl of such a type.
    pub fn is_returned_impl(&self, id: ItemId) -> bool {
        matches!(self.find(id).map(|it| it.kind()), Some(ItemKind::Impl(it)) if matches!(it.origin(), Origin::Opaque(_)))
    }

    /// The function that a type is an `impl Trait` of.
    pub fn returner_of(&self, ty: ItemId) -> Option<ItemId> {
        match self.find(ty)?.kind() {
            ItemKind::Type(it) if let Origin::Opaque(function) = it.origin() => Some(function),
            _ => None,
        }
    }

    /// Whether a function's written result has an `impl Trait`. An `async fn`'s signature doesn't show that.
    #[inline]
    pub fn returns_hidden(&self, function: &Item) -> bool {
        match function.kind() {
            ItemKind::Function(it) if it.is_async() => self
                .find_child(function.id(), RETURNED)
                .is_some(),
            _ => function.returned_type().is_some(),
        }
    }

    pub fn returned_types(&self, function: ItemId) -> Vec<ItemId> {
        let mut all = Vec::new();
        while let Some(item) = self.find_child(function, &returned_type_name(all.len())) {
            all.push(item.id());
        }
        all
    }

    /// Which of those a type is.
    pub fn returned_index(&self, function: ItemId, ty: ItemId) -> Option<usize> {
        if self.returner_of(ty)? == function {
            for index in 0..limits::MAX_RETURNED_TYPES {
                if function.child(&returned_type_name(index)) == ty {
                    return Some(index);
                }
            }
        }
        None
    }

    /// Whether a type mentions a returned one.
    pub fn names_returned(&self, table: &Table, ty: Ty) -> bool
        requires { Has table.now ty }
    {
        table.any_part(
            ty,
            |part| matches!(table.head_at(part), Head::Named(id) if self.is_returned(id)),
        )
    }

    /// The impls of each type that a function returns, in order.
    pub fn returned_impls(&self, function: ItemId) -> Vec<ItemId> {
        let mut all = Vec::new();
        for ty in self.returned_types(function) {
            all.append(&mut self.impls_of_returned(ty));
        }
        all
    }

    /// Of a function's real witnesses, those that this type's impls forward to.
    pub fn witnesses_for(&self, ty: ItemId, all: &[(ItemId, Ty)]) -> Vec<(ItemId, Ty)> {
        let (impls, mut own) = (self.impls_of_returned(ty), Vec::new());
        for &(owner, witness) in all {
            if impls.contains(&owner) {
                own.push((owner, witness));
            }
        }
        own
    }

    pub fn impls_of_returned(&self, ty: ItemId) -> Vec<ItemId>
        ensures { AreImplsOfReturned self.now ty result }
    {
        let mut impls = Vec::new();
        while let Some(item) = self.find_child(ty, &returned_impl_name(impls.len())) {
            impls.push(item.id());
        }
        impls
    }
}
