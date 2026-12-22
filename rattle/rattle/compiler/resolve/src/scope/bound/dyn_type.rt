// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Written `dyn` types.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Steps.Written use IsNext };
ghost { from Rattle.resolve.specs.Terms use Adds, AreBounds, HasTrait, IsBound };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::definitions::supertraits::is_any_static;
use crate::error::{Outcome, at};
use crate::scope::Scope;
use crate::scope::object::HIDDEN;
use crate::scope::written::{Frame, Next, Task, call, done};
use crate::terms::{TraitBound, sorted};
use base::{ItemId, SmallVec, Span};
use syntax::{Bound, Ident, List, Path};
use types::proved::Inference;
use types::{GhostMembers, Head, LangItem, Lifetime, Ty};

/// A `dyn`, as far as it has been read.
#[derive(Drop)]
pub(crate) struct Object<'a> {
    pub(super) written: List<'a, Bound<'a>>,
    pub(super) position: usize,
    lifetime: Option<Lifetime>,
    default: Lifetime,
    bounds: Vec<TraitBound>,
    last_span: Option<Span>,
}

impl<'a> Object<'a> {
    pub(crate) fn new(written: List<'a, Bound<'a>>, default: Lifetime) -> Self
        ensures { length result.bounds ≡ 0 }
    {
        Object {
            written,
            position: 0,
            lifetime: None,
            default,
            bounds: Vec::new(),
            last_span: None,
        }
    }
}

impl<'a> Scope<'a> {
    pub(crate) fn next_dyn_bound(
        &mut self,
        types: &mut Inference,
        mut object: Object<'a>,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires object { AreBounds (items_of self.old) types.old.table object.bounds }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        let Some((path, lifetimes)) = self.take_dyn_trait(&mut object)? else {
            return done(self.dyn_type(
                types,
                object.bounds,
                object.lifetime,
                object.default,
                object.last_span,
            )?);
        };
        let bound = self.open_bound(path, Some(lifetimes), true)?;
        let hidden = types.leaf(HIDDEN);
        call(
            Task::Bound(bound, hidden),
            Frame::DynBound(Box::new(object), bound.item.id(), path.span()),
        )
    }

    /// The next trait, after reading any lifetime before it.
    fn take_dyn_trait(
        &mut self,
        object: &mut Object<'a>,
    ) -> Outcome<Option<(Path<'a>, List<'a, Ident<'a>>)>>
        ensures keeps { Stays self.old self.new }
        ensures bounds { object.new.bounds ≡ object.old.bounds }
    {
        while object.position < object.written.len() {
            let bound = object.written.element(object.position);
            object.position += 1;
            match bound {
                Bound::Lifetime(name) if object.lifetime.is_some() => {
                    return Err((name.span(), Error::WrongArguments));
                }
                Bound::Use { span, .. } => return Err((span, Error::MisplacedBound)),
                Bound::Lifetime(name) => object.lifetime = Some(self.lifetime(name)?),
                Bound::Trait {
                    is_optional: true,
                    path,
                    ..
                } => return Err((path.span(), Error::OptionalBound)),
                Bound::Trait {
                    lifetimes,
                    path,
                    ..
                } => return Ok(Some((path, lifetimes))),
            }
        }
        Ok(None)
    }

    pub(crate) fn after_dyn_bound(
        &mut self,
        types: &mut Inference,
        mut object: Object<'a>,
        span: Span,
        bound: TraitBound,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires object { AreBounds (items_of self.old) types.old.table object.bounds }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        at(span, self.add_dyn_bound(types, bound, &mut object.bounds))?;
        object.last_span = Some(span);
        self.next_dyn_bound(types, object)
    }

    /// The `dyn` of these bounds, which include their supertraits.
    pub(crate) fn listing(
        &self,
        types: &mut Inference,
        bounds: Vec<TraitBound>,
        lifetime: Lifetime,
    ) -> Outcome<Ty>
        requires { AreBounds (items_of self.now) types.old.table bounds }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        self.dyn_type(
            types,
            bounds,
            Some(lifetime),
            lifetime,
            Some(Span::new(0, 0)),
        )
    }

    fn dyn_type(
        &self,
        types: &mut Inference,
        written: Vec<TraitBound>,
        lifetime: Option<Lifetime>,
        default: Lifetime,
        last_span: Option<Span>,
    ) -> Outcome<Ty>
        requires { AreBounds (items_of self.now) types.old.table written }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let mut bounds = written;
        for &trait_id in &self.implicit_in_dyn(&bounds) {
            let head = Head::Bound {
                trait_id,
                binds: 0,
                has_self: false,
            };
            if !has_head(types, &bounds, head) {
                bounds.push(TraitBound::listed(self.items(), types, trait_id));
            }
        }

        if let Some(span) = last_span
            && self.misplaces_unconditional(&bounds)
        {
            return Err((span, Error::MisplacedUnconditional));
        }

        let elided = if is_any_static(self.items(), &bounds) {
            Lifetime::Static
        } else {
            default
        };
        Ok(types.make(
            Head::Dyn,
            &[lifetime.unwrap_or(elided)],
            self.in_dyn_order(&bounds).as_slice(),
        ))
    }

    /// `Unconditional` gives each of a `dyn`'s traits its default ghost members. Only for the `Fn`
    /// traits is that known to mean no `requires`.
    fn misplaces_unconditional(&self, bounds: &[TraitBound]) -> bool
        requires { All (λ it. HasTrait (items_of self.now) it.trait_id) bounds.now }
    {
        let (mut is_marked, mut is_callable, mut has_other_ghosts) = (false, false, false);
        for &bound in bounds {
            let id = bound.trait_id;
            is_callable |= self.is_callable(id);
            match self.items().present(id).lang() {
                Some(LangItem::Unconditional) => is_marked = true,
                Some(LangItem::Drop | LangItem::Fn | LangItem::FnMut | LangItem::DynFnOnce) => {}
                _ => {
                    has_other_ghosts |= self.items().present_trait(id).ghosts()
                        != GhostMembers::Absent
                }
            }
        }
        is_marked && (!is_callable || has_other_ghosts)
    }

    /// The settings may add `Drop`, and to a closure's traits `Unconditional`.
    fn implicit_in_dyn(&self, bounds: &[TraitBound]) -> Vec<ItemId>
        requires { All (λ it. HasTrait (items_of self.now) it.trait_id) bounds.now }
        ensures { All (HasTrait (items_of self.now)) result }
    {
        let mut implicit = Vec::new();
        if let Some(drop) = self.implicit_drop() {
            implicit.push(drop);
        }

        if let Some(marker) = self.implicit_unconditional() {
            for &bound in bounds {
                if self.is_callable(bound.trait_id) {
                    implicit.push(marker);
                    break;
                }
            }
        }
        implicit
    }

    /// The order that bounds are written in doesn't matter. `Drop` and then the markers go last.
    fn in_dyn_order(&self, bounds: &[TraitBound]) -> SmallVec<Ty>
        requires { All (λ it. HasTrait (items_of self.now) it.trait_id) bounds.now }
        ensures { (table : _) → All (λ it. Has table it.ty) bounds.now → HasAll table result }
    {
        let mut keyed = Vec::with_capacity(bounds.len());
        for &bound in bounds {
            keyed.push((
                (self.rank_in_dyn(bound.trait_id), bound.trait_id.to_bits()),
                bound.ty,
            ));
        }
        sorted(keyed)
    }

    fn rank_in_dyn(&self, trait_id: ItemId) -> u8
        requires { HasTrait (items_of self.now) trait_id }
    {
        let is_drop = self.items().lang(LangItem::Drop) == Some(trait_id);
        if self.items().present_trait(trait_id).is_marker() {
            2
        } else {
            is_drop as u8
        }
    }
}

fn has_head(types: &Inference, bounds: &[TraitBound], head: Head) -> bool
    requires { All (λ it. Has types.now.table it.ty) bounds.now }
{
    for &bound in bounds {
        if types.head(bound.ty) == head {
            return true;
        }
    }
    false
}
