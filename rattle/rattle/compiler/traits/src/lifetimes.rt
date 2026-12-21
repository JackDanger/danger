// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The solver ignores lifetimes, so a witness that depends on them has to reach the borrow checker.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use IsIn, IsItem, IsTrait };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::bounds::are_equal;
use crate::check::self_type;
use crate::entry::check_flawless;
use crate::impls::implemented;
use crate::proved::Solver;
use crate::{Error, Impls};
use base::{ItemId, SmallVec, checked};
use types::proved::Inference;
use types::{Head, Impl, Item, ItemKind, Items, LangItem, Lifetime, Origin, Parameter, Table, Ty};
use walk::{Preorder, Seen};

/// For an impl of `Copy` that passed `check_item`: the impl with more witnesses, one for each field
/// in order. It is `None` if no field's depends on a lifetime.
pub fn with_field_witnesses(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Option<Item>
    requires { IsItem items.now id }
{
    let item = items.known(id);
    let (ItemKind::Impl(written), Some((copy, header))) = (item.kind(), implemented(item)) else {
        return None;
    };
    if items.known_lang(LangItem::Copy) != Some(copy) {
        return None;
    }

    inference.clear();
    let solver = Solver::new(items, impls, inference, id);
    let ty = self_type(&solver, inference, item, header)?;
    let witnesses = solver.field_witnesses(inference, copy, ty)?;
    if !solver.any_depends_on_lifetimes(inference, &witnesses) {
        return None;
    }

    let mut parts = Vec::new();
    for index in 0..witnesses.len() {
        parts.push((checked::to_u32(index), witnesses[index]));
    }
    Some(item.with_witnesses(written, inference, &parts))
}

/// For a static, an impl that only holds the witness that its type is `Sync`. It is `None` if that
/// depends on no lifetime.
pub fn with_sync_witness(items: &Items, impls: &Impls, item: &Item) -> Result<Option<Item>, Error>
    requires { IsIn items.now item.now }
{
    let &ItemKind::Static(declared) = item.kind() else {
        return Ok(None);
    };

    let mut inference = Inference::new();
    let holder = holder_of_sync(items, impls, &mut inference, item, declared);
    check_flawless(&inference)?;
    if let Some(limit) = inference.limit_reached() {
        return Err(Error::Reached(limit));
    }
    Ok(holder)
}

fn holder_of_sync(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    declared: Ty,
) -> Option<Item>
    requires item { IsIn items.now item.now }
    requires has { Has item.now.table declared }
    requires knows { Knows items.now inference.old.table }
{
    let solver = Solver::new(items, impls, inference, item.id());
    let mut goals = Vec::new();
    let ty = inference.instantiate_counting(item, declared, &[], &mut goals);
    solver.solve_fully(inference, goals);
    let witness = solver.witness(inference, items.known_lang(LangItem::Sync)?, ty)?;
    if !solver.depends_on_lifetimes(inference, witness) {
        return None;
    }

    let holder = Impl::new(declared, None, Vec::new(), Origin::Derived);
    Some(item.with_witnesses(&holder, inference, &[(0, witness)]))
}

impl<'a> Solver<'a> {
    /// Whether a witness may hold at only some lifetimes. It doesn't look at a closure's captures.
    pub fn depends_on_lifetimes(&self, inference: &Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
    {
        self.any_depends_on_lifetimes(inference, &[witness])
    }

    fn any_depends_on_lifetimes(&self, inference: &Inference, witnesses: &[Ty]) -> bool
        requires ready { IsReady self.now inference.now }
        requires witnesses { HasAll inference.now.table witnesses.now }
    {
        let (mut walk, mut seen) = (Preorder::over(witnesses), Seen::new());
        while let Some(witness) = walk.next() {
            let head = inference.head(witness);
            let depends = match head {
                Head::Impl(id) => asks_of_lifetimes(self.items(), id),
                Head::Parameter(_) | Head::Part(_) => self.assumes_of_lifetimes(inference, witness),
                _ => false,
            };
            if depends {
                return true;
            }
            if matches!(head, Head::Impl(_) | Head::BuiltIn(_)) && seen.is_new(witness) {
                walk.enter(inference.children(witness));
            }
        }
        false
    }

    fn assumes_of_lifetimes(&self, inference: &Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
    {
        for it in self.assumed() {
            if are_equal(inference, it.witness(), witness) {
                return has_lifetime(inference, it.bound());
            }
        }
        false
    }

    fn field_witnesses(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        ty: Ty,
    ) -> Option<Vec<Ty>>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { IfSome result (λ it. HasAll inference.new.table it) }
    {
        let (Head::Named(id), children) = inference.node(ty) else {
            return None;
        };
        let arguments = SmallVec::from_slice(children);
        let mut witnesses = Vec::new();
        for variant in self.items().known_definition(id).variants() {
            for field in variant.fields() {
                let mut goals = inference.take_goals();
                let field_ty = inference.instantiate(
                    self.items().known(id).table(),
                    field.ty(),
                    arguments.as_slice(),
                    &mut goals,
                );
                self.solve_fully(inference, goals);
                witnesses.push(self.witness(inference, trait_id, field_ty)?);
            }
        }
        Some(witnesses)
    }
}

fn has_lifetime(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    inference.any_part(ty, |part| !inference.lifetimes(part).is_empty())
}

/// A derived impl asks only what its type does.
fn asks_of_lifetimes(items: &Items, id: ItemId) -> bool
    requires { IsItem items.now id }
{
    let item = items.known(id);
    let Some((_, header)) = implemented(item) else {
        return false;
    };

    // A bound like `T: Gives<Out = U>` ties lifetimes together without naming one.
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter
            && (!item.table().lifetimes_at(*bound).is_empty()
                || item.table().children_at(*bound).len() > 1)
        {
            return true;
        }
    }
    items.known_impl(id).origin() == Origin::Written
        && (!item.generics().outlives().is_empty() || is_narrow(item.table(), header))
}

/// Whether a header names a particular lifetime, or repeats a parameter.
pub fn is_narrow(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let (mut lifetimes, mut types) = (SmallVec::new(), SmallVec::new());
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        for &lifetime in table.lifetimes_at(part) {
            let Lifetime::Declared(index) = lifetime else {
                return true;
            };
            if is_repeated(index, &mut lifetimes) {
                return true;
            }
        }

        match table.head_at(part) {
            Head::Parameter(index) => {
                if is_repeated(index, &mut types) {
                    return true;
                }
            }
            Head::Binding(_) => {}
            // An associated type has whatever lifetimes its impl gives it.
            Head::Part(_) => return true,
            // A parameter can't stand for a type that has a lifetime bound here.
            Head::Function { .. } | Head::Dyn => return true,
            _ => walk.enter(table.children_at(part)),
        }
    }
    false
}

fn is_repeated(index: u32, seen: &mut SmallVec<u32>) -> bool {
    let was_seen = seen.as_slice().contains(&index);
    seen.push(index);
    was_seen
}
