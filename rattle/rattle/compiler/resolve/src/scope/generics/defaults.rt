// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Defaults that need a witness, as in `struct Parser<I: Iterator, O = I::Item>`.
//!
//! Such a default is resolved after the item's bounds, and each use finds those witnesses again.

ghost { from Rattle.resolve.specs.Scopes use Continues, Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, KnowsTypesOf };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Results use IfOk };

use super::needs_later_bound;
use crate::error::Outcome;
use crate::scope::bound::nested::push_parts;
use crate::scope::object::HIDDEN;
use crate::scope::{self, Scope};
use crate::terms::{Arguments, Rebinding, TraitBound};
use crate::{Error, Feature};
use base::{ItemId, SmallVec, checked};
use syntax::{Generic, GenericKind, List, Type, TypeKind};
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, Sort, Ty};
use walk::{Postorder, Preorder, Step};

/// Where a part of a default is.
#[derive(Clone, Copy)]
struct Place {
    binders: u32,
    /// Whether the part is a bound, whose witness is to replace it.
    is_required: bool,
}

impl<'a> Scope<'a> {
    /// Resolves the next parameter's default, unless that has to wait for the bounds.
    pub(super) fn try_default(&mut self, types: &mut Inference, written: Type<'a>) -> Outcome<()>
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        let (parameter, elision) = (checked::to_u32(self.parameters.len()), self.elision);
        match self.ty(types, written) {
            Ok(ty) => self.add_default(types, parameter, ty),
            Err((_, error)) if needs_later_bound(error) && self.is_generic_as_written(written) =>
                self.recover(elision),
            Err(error) => return Err(error),
        }
        Ok(())
    }

    fn is_generic_as_written(&self, written: Type<'a>) -> bool {
        let mut pending = vec![written];
        while let Some(ty) = pending.pop() {
            if let TypeKind::Path(path) = ty.kind() {
                let first = path.segments().element(0).name().as_str();
                if first == "Self" || self.parameter_named(first).is_some() {
                    return true;
                }
            }
            push_parts(ty, &mut pending);
        }
        false
    }

    /// Resolves the defaults that waited.
    pub(crate) fn finish_defaults(
        &mut self,
        types: &mut Inference,
        generics: List<'a, Generic<'a>>,
    ) -> Outcome<()>
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        for index in 0..generics.len() {
            self.finish_default(types, generics.element(index))?;
        }
        Ok(())
    }

    fn finish_default(&mut self, types: &mut Inference, generic: Generic<'a>) -> Outcome<()>
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        if let GenericKind::Type {
            default: Some(written),
            ..
        } = generic.kind()
            && let Some(parameter) = self.parameter_named(generic.name().as_str())
            && self.defaults.iter().all(|it| it.0 != parameter)
        {
            let ty = self.ty(types, written)?;
            if self.names_parameter_from(types, ty, parameter) {
                return Err((written.span(), Error::LaterParameterInDefault));
            }
            self.add_default(types, parameter, ty);
        }
        Ok(())
    }

    /// Whether a type names a type or const parameter from `first` on.
    fn names_parameter_from(&self, types: &Inference, ty: Ty, first: u32) -> bool
        requires { Has types.now.table ty }
    {
        let mut walk = Preorder::new(ty);
        while let Some(part) = walk.next() {
            if let Head::Parameter(index) = types.head(part)
                && index >= first
                && let Some(scope::Generic::Type(_) | scope::Generic::Const(..)) = self
                    .parameters
                    .as_slice()
                    .get(index as usize)
            {
                return true;
            }
            walk.enter(types.children(part));
        }
        false
    }

    /// One of the item's defaults that needs a witness, at the arguments before it.
    pub(crate) fn default_with_witnesses(
        &mut self,
        types: &mut Inference,
        item: &Item,
        earlier: &Arguments,
        default: Ty,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires item { KnowsTypesOf (items_of self.old) item.now × Has item.now.table default }
        requires earlier { HasAll types.old.table earlier.now.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let all = with_stand_ins(types, item, earlier);
        let applied = all.apply(types, item.own_table(), default);

        let mut walk = Postorder::new((
            applied,
            Place {
                binders: 0,
                is_required: false,
            },
        ));
        loop {
            match walk.step() {
                Step::Enter((part, place)) => {
                    let (next, outside) = self.bound_for_stand_in(
                        types,
                        item.id(),
                        &all,
                        part,
                        place.binders,
                    );
                    let inside = Place {
                        binders: place
                            .binders
                            .saturating_add(u32::from(types.head(next).binds_lifetimes())),
                        is_required: false,
                    };
                    walk.open_with((next, outside), types.children(next), inside);
                }
                Step::Leave((part, place)) => {
                    let whole = self.finish_part(types, part, place, walk.results())?;
                    walk.finish(whole);
                }
                Step::Done => return self.without_stand_ins(types, walk.result()),
            }
        }
    }

    /// Replaces a witness's stand-in by its bound, under this many binders. Any other type stays.
    fn bound_for_stand_in(
        &self,
        types: &mut Inference,
        id: ItemId,
        all: &Arguments,
        ty: Ty,
        binders: u32,
    ) -> (Ty, Place)
        requires ready { IsReady self.now types.old }
        requires has { HasAll types.old.table all.now.terms × Has types.old.table ty }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { Has types.new.table result.0 }
    {
        if let Head::Part(index) = types.head(ty)
            && types.head(types.child(ty, 0)) == HIDDEN
            && let Some(bound) = self.bound_at(types, id, all, index as usize)
        {
            return (
                Rebinding::Add(binders).apply(types, bound, 0),
                Place {
                    binders,
                    is_required: true,
                },
            );
        }
        (
            ty,
            Place {
                binders,
                is_required: false,
            },
        )
    }

    /// A trait's part, or another item's parameter.
    fn bound_at(
        &self,
        types: &mut Inference,
        id: ItemId,
        all: &Arguments,
        index: usize,
    ) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires has { HasAll types.old.table all.now.terms }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        let item = self.items().find_known(id)?;
        let declared = match item.kind() {
            ItemKind::Trait(_) => self.items().part_bound(item, index)?,
            _ => self.items().parameter_bound(item, index)?,
        };
        Some(all.apply_bound(types, item.table(), declared).ty)
    }

    fn finish_part(
        &mut self,
        types: &mut Inference,
        part: Ty,
        place: Place,
        children: &[Ty],
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table part × HasAll types.old.table children.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let whole = with_children(self.items(), types, part, children);
        if !place.is_required {
            return Ok(whole);
        }
        let ty = self.without_stand_ins(types, whole)?;
        match types.head(ty) {
            Head::Bound { trait_id, .. } if self.items().has(trait_id, Sort::Trait) => Ok(
                self.require(types, TraitBound { trait_id, ty })?.witness,
            ),
            _ => Err(Error::Internal),
        }
    }

    /// Normalizes a type that should have no stand-in left.
    fn without_stand_ins(&mut self, types: &mut Inference, ty: Ty) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        if types.contains(ty, HIDDEN) {
            return Err(Error::Unsupported(Feature::DefaultOfLaterBound));
        }
        Ok(self.normalize(types, ty))
    }
}

fn with_children(items: &Items, types: &mut Inference, ty: Ty, children: &[Ty]) -> Ty
    requires { Has types.old.table ty × HasAll types.old.table children.now }
    ensures keeps { Adds items.now types.old types.new }
    ensures has { Has types.new.table result }
{
    if types.children(ty) == children {
        return ty;
    }
    let (head, mut parts) = Arguments::with_head(types, ty);
    parts.terms = SmallVec::from_slice(children);
    parts.make_counted(items, types, head)
}

/// Fills the item's other parameters with stand-ins. Each is `HIDDEN`, except that witness `n` is part `n`
/// of that. A trait's witnesses are already parts of its own.
fn with_stand_ins(types: &mut Inference, item: &Item, earlier: &Arguments) -> Arguments
    requires { HasAll types.old.table earlier.now.terms }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAll types.new.table result.terms }
{
    let (mut all, hidden) = (earlier.after(0, 0), types.leaf(HIDDEN));
    all.levels = SmallVec::from_slice(earlier.levels.as_slice());
    let first_part = match item.kind() {
        ItemKind::Trait(_) => item.generics().parameters().len(),
        _ => item.generics().written_count(),
    };
    for index in earlier.terms.len()..item.generics().parameters().len() {
        all.push(if index < first_part {
            hidden
        } else {
            types.make(Head::Part(checked::to_u32(index)), &[], &[hidden])
        });
    }
    all
}
