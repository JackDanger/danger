// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses an ordering that an atomic operation can't have, where the call names its variant.

ghost { from Rattle.elaborate.specs.Internal.Walking use HasExpr, IsReady, Keeps };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::walk::Walk;
use base::{ItemId, Span};
use typeck::{Expr, ExprKind};
use types::{Head, LangItem};

// The variants of `core::sync::atomic::Ordering`.
const RELAXED: u32 = 0;

const RELEASE: u32 = 1;

const ACQUIRE: u32 = 2;

const ACQ_REL: u32 = 3;

impl<'a> Walk<'a> {
    pub(crate) fn check_orderings(&mut self, function: ItemId, arguments: &[Expr])
        requires known { IsReady self.old × All (HasExpr self.old) arguments.now }
        ensures { Keeps self.old self.new }
    {
        if let Some((span, error)) = self.wrong_ordering(function, arguments) {
            self.cx.report(span, error);
        }
    }

    fn wrong_ordering(&self, function: ItemId, arguments: &[Expr]) -> Option<(Span, Error)>
        requires { IsReady self.now × All (HasExpr self.now) arguments.now }
    {
        for position in 0..arguments.len() {
            let argument = arguments[position];
            if let ExprKind::Construct(variant, _) = self.tree.kind(argument)
                && let Some(name) = self.atomic_operation(function, argument)
                && let Some(error) = refusal(name, position, variant)
            {
                return Some((self.tree.span(argument), error));
            }
        }
        None
    }

    /// The function's name, if it is `core`'s and this argument is an ordering.
    fn atomic_operation(&self, function: ItemId, argument: Expr) -> Option<&'a str>
        requires { IsReady self.now × HasExpr self.now argument }
    {
        let Head::Named(id) = self.cx.types.head(self.tree.ty(argument)) else {
            return None;
        };
        let item = self.cx.types.find(function)?;
        let core = self.cx.crate_of(LangItem::RefSlice)?;
        if item.krate() != core {
            return None;
        }

        let atomic = ItemId::root(core).child("sync").child("atomic");
        if id != atomic.child("Ordering") {
            return None;
        }
        Some(item.name())
    }
}

/// A method's receiver is at position 0. A comparison that fails only loads.
fn refusal(operation: &str, position: usize, variant: u32) -> Option<Error> {
    let (checked, is_wrong, error) = match operation {
        "store" => (
            2,
            variant == ACQUIRE || variant == ACQ_REL,
            Error::StoreAcquires,
        ),
        "load" => (1, releases(variant), Error::LoadReleases),
        "fetch_update" => (2, releases(variant), Error::LoadReleases),
        "compare_exchange" | "compare_exchange_weak" => (4, releases(variant), Error::LoadReleases),
        "fence" | "compiler_fence" => (0, variant == RELAXED, Error::RelaxedFence),
        _ => return None,
    };
    if position == checked && is_wrong {
        Some(error)
    } else {
        None
    }
}

fn releases(variant: u32) -> bool {
    variant == RELEASE || variant == ACQ_REL
}
