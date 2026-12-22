// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's methods that have no body and return a future, whose type a `dyn` leaves open.

use super::{BoundRef, FamilyRef, FunctionRef, HeadRef, OwnerRef, PartRef, TraitRef, TypeRef};
use crate::{FAMILY_TYPE, Head, LangItem};
use base::checked::to_u32;

/// Such a future takes no type, is `Drop`, and has no other bound but markers. Its output names neither `Self`
/// nor a `dyn` whose name would then hold itself.
#[derive(Clone, Copy)]
pub struct Awaited<'a> {
    /// The method's index.
    pub method: usize,
    pub family: FamilyRef<'a>,
    pub bounds: FamilyRef<'a>,
    /// Each after its index among the parts of `bounds`.
    pub drop: (u32, BoundRef<'a>),
    pub future: (u32, BoundRef<'a>),
}

/// One of a hidden type's bounds has it.
#[derive(Clone, Copy)]
pub struct HiddenFuture<'a> {
    pub witness: usize,
    /// The witnesses from here on are the two families, the future's `Drop`, and its `Future`.
    pub first: usize,
    pub it: Awaited<'a>,
}

impl HiddenFuture<'_> {
    /// The fields of the logic's `Awaited`.
    pub fn numbers(&self) -> [(&'static str, u64); 7] {
        let it = self.it;
        [
            ("witness", self.witness as u64),
            ("method", it.method as u64),
            ("family", it.family.index() as u64),
            ("type_part", it.family.part_in_mir(FAMILY_TYPE) as u64),
            ("drop_part", it.bounds.part_in_mir(it.drop.0) as u64),
            ("future_part", it.bounds.part_in_mir(it.future.0) as u64),
            ("first", self.first as u64),
        ]
    }
}

impl<'a> FunctionRef<'a> {
    /// The family that is the whole result of a trait's method, if source can't name it.
    pub(super) fn result_family(self) -> Option<FamilyRef<'a>> {
        let (OwnerRef::Trait(of, _), result) = (self.owner(), self.ty().children().next()?) else {
            return None;
        };
        let (Head::Part(_), Head::Apply(index)) = (result.head(), result.only_child()?.head())
        else {
            return None;
        };
        let (family, name) = (of.family(index)?, format!("{}-result", self.item().name()));
        if family.item().name() == name.as_str() {
            Some(family)
        } else {
            None
        }
    }
}

impl<'a> TraitRef<'a> {
    pub fn awaited(self) -> Vec<Awaited<'a>> {
        let mut all = Vec::new();
        if !self.get().has_family() {
            return all;
        }
        let methods = self.methods();
        for (index, &method) in methods.iter().enumerate() {
            if let Some(it) = self.awaited_from(index, method) {
                all.push(it);
            }
        }
        all
    }

    /// The one whose type or bounds are this part.
    pub fn awaited_at(self, part: u32) -> Option<Awaited<'a>> {
        self.family(part)?;
        for &it in &self.awaited() {
            if it.family.index() == part || it.bounds.index() == part {
                return Some(it);
            }
        }
        None
    }

    fn awaited_from(self, method: usize, function: FunctionRef<'a>) -> Option<Awaited<'a>> {
        let family = function.result_family()?;
        let bounds = self.family(family.index().saturating_add(1))?;
        if !family.parameters().is_empty() || has_other_bound(bounds) {
            return None;
        }
        let future = bound_in(bounds, LangItem::Future)?;
        if future.1.ty.names_self() || leads_to(future.1.ty, self) {
            return None;
        }
        Some(Awaited {
            method,
            family,
            bounds,
            drop: bound_in(bounds, LangItem::Drop)?,
            future,
        })
    }
}

fn bound_in<'a>(bounds: FamilyRef<'a>, lang: LangItem) -> Option<(u32, BoundRef<'a>)> {
    let parts = bounds.as_trait().parts();
    for (index, part) in parts.iter().enumerate() {
        if let PartRef::Witness(bound) = part
            && bound.of.item().lang() == Some(lang)
        {
            return Some((to_u32(index), *bound));
        }
    }
    None
}

/// Whether a trait that it mentions, or one that those mention in turn, is `target`.
fn leads_to<'a>(ty: TypeRef<'a>, target: TraitRef<'a>) -> bool {
    let (mut pending, mut seen) = (Vec::new(), Vec::new());
    for part in ty.children() {
        add_mentioned(part, &mut pending);
    }
    while let Some(of) = pending.pop() {
        if !seen.contains(&of.id()) {
            seen.push(of.id());
            add_members(of, &mut pending);
        }
    }
    seen.contains(&target.id())
}

fn add_members<'a>(of: TraitRef<'a>, all: &mut Vec<TraitRef<'a>>) {
    for method in &of.methods() {
        add_mentioned(method.ty(), all);
    }
    for part in &of.parts() {
        match part {
            PartRef::Witness(bound) => add_mentioned(bound.ty, all),
            PartRef::Family(family) => all.push(family.as_trait()),
            _ => {}
        }
    }
}

fn add_mentioned<'a>(ty: TypeRef<'a>, all: &mut Vec<TraitRef<'a>>) {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if let HeadRef::Bound { of, .. } = part.head_ref() {
            all.push(of);
        }
    }
}

fn has_other_bound(bounds: FamilyRef<'_>) -> bool {
    for part in &bounds.as_trait().parts() {
        if let PartRef::Witness(bound) = part
            && !bound.of.get().is_marker()
            && !matches!(
                bound.of.item().lang(),
                Some(LangItem::Drop | LangItem::Future)
            )
        {
            return true;
        }
    }
    false
}
