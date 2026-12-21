// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a `dyn Fn` is a closure too. The library has those impls, but none can be written for every
//! `dyn for<'a> Fn(&'a T)`. So its witness is built in, and elaboration writes the impl that a body needs.

ghost { from Rattle.traits.specs.Assumptions use HasAsked };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::{Asked, Solver};
use crate::bounds::open;
use crate::impls::candidate;
use crate::matching::{Fit, match_header};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Item, ItemKind, LangItem, Ty};

impl Solver<'_> {
    /// The `dyn`'s bound, if this trait calls the pointer through one that binds lifetimes. Only the first bound
    /// of that trait counts, since elaboration and the borrow checker go by that one.
    pub(super) fn ranked_call(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        pointer: Ty,
    ) -> Option<Ty>
        requires { Has inference.now.table pointer }
        ensures { HasAny inference.now.table result }
    {
        let (Head::Named(id), true) = (inference.head(pointer), has_body(self.item)) else {
            return None;
        };
        let listed = self.items.lang(listed_for(
            self.items.find(id)?.lang()?,
            self.items.find(trait_id)?.lang()?,
        )?)?;
        for &bound in inference.children(inference.child(pointer, 0)) {
            if let Head::Bound {
                trait_id,
                binds,
                ..
            } = inference.head(bound)
                && trait_id == listed
            {
                return (binds > 0).then_some(bound);
            }
        }
        None
    }

    /// Whether the program has written an impl that could fit, which comes first.
    pub(super) fn has_own_impl(&self, inference: &Inference, asked: &Asked, head: Head) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        let mut room = Vec::new();
        for &id in self.impls.for_bound(inference, asked, head, &mut room) {
            if !self.is_in_library(id) && self.could_fit(inference, asked, id) {
                return true;
            }
        }
        false
    }

    fn could_fit(&self, inference: &Inference, asked: &Asked, id: ItemId) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        let Some((item, header)) = candidate(self.items, id, asked.trait_id) else {
            return false;
        };
        let (self_fit, others_fit) = match_header(
            inference,
            item.table(),
            header,
            asked.self_ty,
            asked.whole,
            &mut SmallVec::new(),
        );
        self_fit.max(others_fit) != Fit::No
    }

    /// Its parts are the pointer, the arguments and the result.
    pub(super) fn call_through(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        listed: Ty,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now × Has inference.old.table listed }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let bound = open(inference, listed);
        let arguments = inference.child(bound, 0);
        let output = inference.child(*inference.children(bound).get(1)?, 0);
        if !inference.unify(inference.child(asked.whole?, 1), arguments) {
            return None;
        }
        let parts = [asked.self_ty, arguments, output];
        Some(inference.make(Head::BuiltIn(asked.trait_id), &[], &parts))
    }
}

/// Any other item would store the witness as it is.
fn has_body(item: &Item) -> bool {
    use ItemKind::{Const, Function, Static, ThreadLocal};
    matches!(item.kind(), Const(_) | Function(_) | Static(_) | ThreadLocal(_))
}

/// What a `dyn` has to list for this pointer to it to have this trait.
fn listed_for(pointer: LangItem, called: LangItem) -> Option<LangItem> {
    use LangItem::{BoxDyn, DynFnOnce, Fn, FnMut, FnOnce, MutDyn, RefDyn};
    match (pointer, called) {
        (BoxDyn | MutDyn | RefDyn, Fn) | (BoxDyn | MutDyn, FnMut) => Some(called),
        (BoxDyn, FnOnce) => Some(DynFnOnce),
        _ => None,
    }
}
