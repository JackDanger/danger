// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library's impls of `Drop`, in place of the built-in rule.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use KnowsNode };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use AddsGoals };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };

use crate::check::self_head;
use crate::impls::candidate;
use crate::named::trait_of_impl;
use crate::parts::require;
use crate::proved::Solver;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Access, Copies, Goal, Head, LangItem, Lifetime, Ty};
use walk::{Postorder, Step};

impl<'a> Solver<'a> {
    /// If this is a built-in `Drop`, the library's impl for that, which has a proof. The witnesses of the
    /// type's parts stay as they are.
    pub fn library_drop(&self, inference: &mut Inference, witness: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let items = self.items();
        let drop = items.lang(LangItem::Drop)?;
        let (rule, children) = inference.node(witness);
        if rule != Head::BuiltIn(drop) {
            return None;
        }
        // A parameter that is dropped by `Copy` stays so at an aggregate.
        if let (&[_, by], Some(copy)) = (children, items.lang(LangItem::Copy))
            && inference.head(by) == Head::BuiltIn(copy)
        {
            return self.drop_for_copy(inference, witness);
        }

        let ty = children[0];
        let (shape, parts) = inference.node(ty);
        let mut arguments = SmallVec::from_slice(parts);
        match shape {
            Head::Reference(Access::Unique) => {
                let head = Head::Impl(items.known_lang(LangItem::DropForMut)?);
                Some(inference.make(head, &[Lifetime::Inferred], &[arguments.as_slice()[0]]))
            }
            head @ Head::Reference(Access::Pinned) => {
                let head = Head::Impl(self.impl_for_parts(drop, head, 1)?);
                Some(inference.make(head, &[Lifetime::Inferred], &[arguments.as_slice()[0]]))
            }
            head @ (Head::Tuple | Head::Array) => {
                arguments.extend_from_slice(&children[1..]);
                let id = self.impl_for_parts(drop, head, arguments.len())?;
                Some(inference.make(Head::Impl(id), &[], arguments.as_slice()))
            }
            _ => None,
        }
    }

    /// The impl that has this head and so many parameters.
    fn impl_for_parts(&self, trait_id: ItemId, head: Head, count: usize) -> Option<ItemId>
        ensures { IfSome result (λ id. KnowsNode self.now.items.now (Head.Impl id) count) }
    {
        for &id in self.impls().for_head(trait_id, head) {
            if let Some((item, header)) = candidate(self.items(), id, trait_id)
                && self_head(item, header) == head
                && item.generics().parameters().len() == count
            {
                return Some(id);
            }
        }
        None
    }

    /// With the library's impl for a built-in `Drop`, and for each one inside it. A type may hold this
    /// witness, so an aggregate is dropped by its parts.
    pub(super) fn with_drops_by_parts(&self, inference: &mut Inference, witness: Ty) -> Ty
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { Has inference.new.table result }
    {
        let mut walk = Postorder::new((witness, inference.head(witness)));
        let mut copies = Copies::new();
        loop {
            match walk.step() {
                Step::Enter((part, _)) if let Some(copy) = copies.find(inference.resolve(part)) => {
                    walk.finish(copy)
                }
                Step::Enter((part, _)) => {
                    if !is_of_aggregate(inference, part)
                        && let Some(named) = self.drop_for_copy(inference, part)
                    {
                        walk.finish(named);
                        continue;
                    }
                    let named = self.library_drop(inference, part).unwrap_or(part);
                    let (head, children) = inference.node(named);
                    match head {
                        Head::Impl(_) => walk.open_with((named, head), children, head),
                        _ => walk.finish(named),
                    }
                }
                Step::Leave((named, head)) => {
                    let copy = inference.with_children(named, head, walk.results());
                    copies.note(inference.resolve(named), copy);
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// The library's `Drop` for a `Copy` type, whatever its parts are.
    fn drop_for_copy(&self, inference: &mut Inference, witness: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let items = self.items();
        let (rule, children) = inference.node(witness);
        if rule != Head::BuiltIn(items.lang(LangItem::Drop)?) {
            return None;
        }

        let ty = children[0];
        let copy = self.witness(inference, items.known_lang(LangItem::Copy)?, ty)?;
        Some(inference.make(
            Head::Impl(items.known_lang(LangItem::DropForCopy)?),
            &[],
            &[ty, copy],
        ))
    }

    /// The trait `Drop`, if this is one of its impls and not for a named type.
    fn as_library_drop(&self, id: ItemId) -> Option<ItemId>
        ensures { IfSome result (IsTrait self.now.items.now) }
    {
        let drop = self.items().known_lang(LangItem::Drop)?;
        if trait_of_impl(self.items(), id) == Some(drop)
            && !matches!(self.items().find(id)?.self_head(), Some(Head::Named(_)))
        {
            Some(drop)
        } else {
            None
        }
    }

    /// Undoes [`Self::with_drops_by_parts`], since a type that holds the witness has the built-in ones.
    /// Its `arguments` came from a search, so they stay shared.
    pub(super) fn without_library_drops(
        &self,
        inference: &mut Inference,
        witness: Ty,
        arguments: &[Ty],
        next: &mut Vec<Goal>,
    ) -> Ty
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { Has inference.new.table result }
    {
        let mut walk = Postorder::new((witness, inference.head(witness)));
        let mut copies = Copies::new();
        'parts: loop {
            match walk.step() {
                Step::Enter((part, _))
                    if !arguments.contains(&part)
                        && let Some(copy) = copies.find(inference.resolve(part)) => {
                    walk.finish(copy)
                }
                Step::Enter((part, _)) => {
                    let (Head::Impl(id), false) = (inference.head(part), arguments.contains(&part))
                    else {
                        walk.finish(part);
                        continue;
                    };
                    match self.as_library_drop(id) {
                        Some(drop) => {
                            let ty = inference.part(part, 0, next);
                            let bound = inference.bound(self.items(), drop, &[ty]);
                            walk.finish(require(inference, bound, next));
                        }
                        None => {
                            let (head, children) = inference.node(part);
                            walk.open_with((part, head), children, head);
                        }
                    }
                }
                Step::Leave((part, head)) => {
                    let copy = inference.with_children(part, head, walk.results());
                    copies.note(inference.resolve(part), copy);
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }
}

fn is_of_aggregate(inference: &Inference, witness: Ty) -> bool
    requires { Has inference.now.table witness }
{
    match inference.children(witness).first() {
        Some(&ty) => matches!(
            inference.head(ty),
            Head::Tuple | Head::Array | Head::MaybeUninit
        ),
        None => false,
    }
}
