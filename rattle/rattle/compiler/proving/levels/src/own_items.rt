// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that a function's bodies add: its closures, and the aliases for its `impl Trait`s.
//!
//! Their headers come from inferred types, so they have no levels. A copy gives each position a numbered
//! unknown, and a second copy gives it the level that was found.

use crate::{Solution, Tree};
use base::{ItemId, checked};
use types::{
    Head, Impl, Item, ItemKind, Items, LangItem, Level, Lifetime, Origin, Outlives, Owner,
    Parameter, Signature, Table, Ty,
};
use walk::{Postorder, Step};

#[derive(Drop)]
pub struct OwnItems {
    pub items: Vec<Item>,
    pub(crate) unknowns: u32,
}

/// A part of a closure's headers. Its impls and their methods share the unknowns in it.
#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
enum Role {
    Captures,
    Arguments,
    Result,
    Calling,
    /// Of another trait.
    Implementing(ItemId),
}

#[derive(Clone, Copy)]
struct Layer<'t> {
    head: Head,
    lifetimes: &'t [Lifetime],
    children: &'t [Ty],
}

impl<'t> Layer<'t> {
    fn of(table: &'t Table, ty: Ty) -> Option<Self> {
        if !table.has(ty) {
            return None;
        }
        Some(Layer {
            head: table.head_at(ty),
            lifetimes: table.lifetimes_at(ty),
            children: table.children_at(ty),
        })
    }
}

/// An item's table, and one that has only its generics' types so far.
#[derive(Drop)]
struct Tables<'t> {
    old: &'t Table,
    new: Table,
}

impl<'t> Tables<'t> {
    fn of(item: &'t Item) -> Self {
        let generics = item.generics();
        let mut end = generics.parameter_count();
        for parameter in generics.parameters() {
            if let Parameter::Witness(bound) = parameter {
                end = end.max(bound.index().saturating_add(1));
            }
        }
        for bound in generics.outlives() {
            if let Outlives::Type(ty, _) = bound {
                end = end.max(ty.index().saturating_add(1));
            }
        }
        Tables {
            old: item.own_table(),
            new: item.own_table().first(end),
        }
    }

    /// Equal types share an entry.
    fn add(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Option<Ty> {
        for index in 0..self.new.len() {
            let ty = Ty::from_index(index);
            if self.new.head_at(ty) == head
                && self.new.lifetimes_at(ty) == lifetimes
                && self.new.levels(ty) == levels
                && self.new.children_at(ty) == children
            {
                return Some(ty);
            }
        }
        self.new.try_push(head, lifetimes, levels, children)
    }

    fn into_new(self) -> Table {
        let Tables { new, .. } = self;
        new
    }
}

#[derive(Drop)]
struct Copier<'s> {
    known: &'s Items,
    own: &'s [Item],
    /// If there are none, the unknowns stay.
    found: Option<&'s [Level]>,
    first_of: Vec<(ItemId, Role, u32)>,
    next: u32,
    count: u32,
}

impl OwnItems {
    pub fn with_unknowns(known: &Items, own: &[Item]) -> Option<Self> {
        Copier::new(known, own, None).copy_all()
    }

    /// As they were elaborated, so each of those levels is the logic's.
    pub fn unchanged(own: &[Item]) -> Self {
        OwnItems {
            items: own.to_vec(),
            unknowns: 0,
        }
    }

    pub(crate) fn with_levels(known: &Items, own: &[Item], found: &[Level]) -> Option<Self> {
        Copier::new(known, own, Some(found)).copy_all()
    }
}

/// A copy of a header, whose table gains some of its body's types at the levels that were found.
pub fn with_types_of_body(
    header: &Item,
    body: &Table,
    solution: &Solution,
    types: &[(Ty, Tree)],
) -> Option<(Item, Vec<Ty>)> {
    let mut tables = Tables {
        old: body,
        new: header.own_table().clone(),
    };
    let mut copies = Vec::new();
    for whole in types {
        copies.push(copy_solved(&mut tables, solution, *whole)?);
    }
    let item = with_kind(header, tables.into_new(), header.kind().clone())?;
    Some((item, copies))
}

fn copy_solved(tables: &mut Tables<'_>, solution: &Solution, whole: (Ty, Tree)) -> Option<Ty> {
    let mut walk = Postorder::new(whole);
    loop {
        match walk.step() {
            Step::Enter((ty, tree)) => {
                let mut children = Vec::new();
                for child in Layer::of(tables.old, ty)?.children {
                    children.push((*child, solution.child(tree, children.len())));
                }
                walk.open((ty, tree), &children);
            }
            Step::Leave((ty, tree)) => {
                let (layer, mut levels) = (Layer::of(tables.old, ty)?, Vec::new());
                for level in solution.levels(tree) {
                    levels.push(Some(*level));
                }
                let copy = tables.add(layer.head, layer.lifetimes, &levels, walk.results())?;
                walk.finish(copy);
            }
            Step::Done => return Some(walk.result()),
        }
    }
}

/// An impl's name, such as `impl-async-block`, doesn't count.
fn is_of_async_block(item: &Item) -> bool {
    let found = item.path().as_str().rsplit_once(body::ASYNC_BLOCK_FUNCTION);
    matches!(found, Some((before, _)) if before.ends_with("::"))
}

/// Whether it is a closure's struct or impl, which its function uses only at its own levels.
pub(crate) fn is_of_closure(own: &[Item], head: Head) -> bool {
    let (Head::Named(id) | Head::Impl(id)) = head else {
        return false;
    };
    own.iter().any(|item| {
        item.id() == id
            && match item.kind() {
                ItemKind::Type(it) =>
                    matches!(it.origin(), Origin::Closure(_) | Origin::Coroutine(_)),
                _ => true,
            }
    })
}

impl<'s> Copier<'s> {
    fn new(known: &'s Items, own: &'s [Item], found: Option<&'s [Level]>) -> Self {
        Copier {
            known,
            own,
            found,
            first_of: Vec::new(),
            next: 0,
            count: 0,
        }
    }

    fn copy_all(mut self) -> Option<OwnItems> {
        let mut items = Vec::new();
        for item in self.own {
            items.push(match item.kind() {
                ItemKind::Alias(real) => self.alias(item, *real)?,
                // A returned closure's levels are found first, and then it is made public.
                _ if let Some(it) = self.known.find(item.id()).filter(|it| it.is_public()) =>
                    it.clone(),
                _ if is_of_async_block(item) => item.clone(),
                ItemKind::Impl(it) => self.implementation(item, it)?,
                ItemKind::Function(it) if matches!(it.owner(), Owner::Impl(_)) => self.method(
                    item, it,
                )?,
                _ => item.clone(),
            });
        }
        Some(OwnItems {
            items,
            unknowns: self.count,
        })
    }

    fn alias(&mut self, item: &Item, real: Ty) -> Option<Item> {
        let mut tables = Tables::of(item);
        self.next = self.count;
        let copy = self.copy(&mut tables, real)?;
        with_kind(item, tables.into_new(), ItemKind::Alias(copy))
    }

    fn implementation(&mut self, item: &Item, it: &Impl) -> Option<Item> {
        let (old, mut tables) = (item.own_table(), Tables::of(item));
        let bound = Layer::of(old, it.implements()?)?;
        let closure = named(old, it.self_ty())?;

        let mut parts = Vec::new();
        for (position, part) in bound.children.iter().enumerate() {
            let layer = Layer::of(old, *part)?;
            parts.push(match (position, layer.head, layer.children) {
                (0, _, _) => self.copy_as(closure, Role::Captures, &mut tables, *part)?,
                (_, Head::Binding(_), [output]) => {
                    let output = self.copy_as(closure, Role::Result, &mut tables, *output)?;
                    tables.add(layer.head, layer.lifetimes, &[], &[output])?
                }
                _ => self.copy_as(closure, Role::Arguments, &mut tables, *part)?,
            });
        }

        let Head::Bound { trait_id, .. } = bound.head else {
            return None;
        };
        let role = match self.known.find(trait_id)?.lang() {
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce) => Role::Calling,
            _ => Role::Implementing(trait_id),
        };
        self.begin(closure, role);
        let levels = self.levels_for(bound.head)?;
        let implements = tables.add(bound.head, bound.lifetimes, &levels, &parts)?;

        let members = it.members().to_vec();
        let header = Impl::new(*parts.first()?, Some(implements), members, it.origin());
        with_kind(item, tables.into_new(), ItemKind::Impl(header))
    }

    /// Its signature has the result, the receiver, and then the arguments if it is a call.
    fn method(&mut self, item: &Item, it: &Signature) -> Option<Item> {
        // `Drop`'s second method names no closure.
        if it.receiver().is_none() {
            return Some(item.clone());
        }

        let (old, mut tables) = (item.own_table(), Tables::of(item));
        let signature = Layer::of(old, it.ty())?;
        let [result, receiver, arguments @ ..] = signature.children else {
            return None;
        };

        let passed = Layer::of(old, *receiver)?;
        let (closure, receiver) = match (passed.head, passed.children) {
            (Head::Reference(_), [target]) => {
                let closure = named(old, *target)?;
                let target = self.copy_as(closure, Role::Captures, &mut tables, *target)?;
                let head = passed.head;
                (closure, tables.add(head, passed.lifetimes, &[], &[target])?)
            }
            _ => {
                let closure = named(old, *receiver)?;
                (
                    closure,
                    self.copy_as(closure, Role::Captures, &mut tables, *receiver)?,
                )
            }
        };

        // A `clone` returns the closure.
        if arguments.is_empty() {
            self.begin(closure, Role::Captures);
        } else {
            self.begin(closure, Role::Result);
        }
        let mut parts = vec![self.copy(&mut tables, *result)?, receiver];
        for tuple in arguments {
            parts.push(self.copy_as(closure, Role::Arguments, &mut tables, *tuple)?);
        }

        let ty = tables.add(signature.head, signature.lifetimes, &[], &parts)?;
        let header = Signature::new(
            it.owner(),
            it.receiver(),
            ty,
            it.implementation().clone(),
            it.is_async(),
            it.inline(),
        );
        with_kind(item, tables.into_new(), ItemKind::Function(header))
    }

    /// Goes on with the unknowns of this part.
    fn begin(&mut self, closure: ItemId, role: Role) {
        for &(owner, other, first) in &self.first_of {
            if owner == closure && other == role {
                self.next = first;
                return;
            }
        }
        self.first_of.push((closure, role, self.count));
        self.next = self.count;
    }

    fn copy_as(
        &mut self,
        closure: ItemId,
        role: Role,
        tables: &mut Tables<'_>,
        ty: Ty,
    ) -> Option<Ty> {
        self.begin(closure, role);
        self.copy(tables, ty)
    }

    fn copy(&mut self, tables: &mut Tables<'_>, ty: Ty) -> Option<Ty> {
        let mut walk = Postorder::new(ty);
        loop {
            match walk.step() {
                Step::Enter(part) => walk.open(part, Layer::of(tables.old, part)?.children),
                Step::Leave(part) => {
                    let layer = Layer::of(tables.old, part)?;
                    let levels = self.levels_for(layer.head)?;
                    let copy = tables.add(layer.head, layer.lifetimes, &levels, walk.results())?;
                    walk.finish(copy);
                }
                Step::Done => return Some(walk.result()),
            }
        }
    }

    fn levels_for(&mut self, head: Head) -> Option<Vec<Option<Level>>> {
        let (is_own, mut levels) = (is_of_closure(self.own, head), Vec::new());
        for index in 0..checked::to_u32(self.level_count(head)?) {
            levels.push(Some(if is_own {
                Level::declared(index)?
            } else {
                self.take_next()?
            }));
        }
        Some(levels)
    }

    fn level_count(&self, head: Head) -> Option<usize> {
        let id = match head {
            Head::Named(id) | Head::Impl(id) | Head::BuiltIn(id) => id,
            Head::Bound { trait_id, .. } => trait_id,
            other => return Some(matches!(other, Head::Function { .. }) as usize),
        };
        let own = self.own.iter().find(|it| it.id() == id);
        Some(own.or(self.known.find(id))?.generics().levels().len())
    }

    fn take_next(&mut self) -> Option<Level> {
        let number = self.next;
        self.next = number.checked_add(1)?;
        self.count = self.count.max(self.next);
        match self.found {
            Some(found) => found.get(number as usize).copied(),
            None => Some(Level::inferred(number)),
        }
    }
}

fn named(table: &Table, ty: Ty) -> Option<ItemId> {
    match Layer::of(table, ty)?.head {
        Head::Named(id) => Some(id),
        _ => None,
    }
}

fn with_kind(item: &Item, table: Table, kind: ItemKind) -> Option<Item> {
    let (path, generics) = (item.path().clone(), item.generics().clone());
    Item::try_new(path, item.visibility(), item.lang(), table, generics, kind)
}
