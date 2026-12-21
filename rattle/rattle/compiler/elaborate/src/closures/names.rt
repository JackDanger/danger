// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The closure that stands for a function's name gets no code, and so needs no proof of a call,
//! unless it may be called as a closure.

ghost { from Rattle.elaborate.specs.Internal.Drafting use IsWhole };
ghost {
  from Rattle.elaborate.specs.Internal.Typing use Extends, Fits, HasCaptures, HasMethod, HasTy
};

use crate::closures::captures::Captures;
use crate::context::Context;
use crate::context::lang::TraitMethod;
use crate::derived::uncalled_method;
use crate::draft::Draft;
use base::Span;
use types::{Head, LangItem, Ty};

pub(crate) fn code_of(
    cx: &mut Context<'_>,
    span: Span,
    it: &Captures,
    own: TraitMethod,
    draft: Draft,
) -> Draft
    requires known { HasCaptures cx.old.types it.now × HasMethod cx.old.types own }
    requires draft { Fits cx.old.types draft × IsWhole draft }
    ensures typed { Extends cx.old.types cx.new.types × Fits cx.new.types result × IsWhole result }
{
    if !it.is_name || may_be_called(cx, it.closure) {
        return draft;
    }
    uncalled_method(cx, span, it.closure, own)
}

/// Whether the closure, or a reference to it, is in any other type, bound or witness, but for
/// copying and dropping it.
fn may_be_called(cx: &Context<'_>, closure: Ty) -> bool
    requires known { HasTy cx.now.types closure }
{
    for index in 0..cx.types.count() {
        let whole = Ty::from_index(index);
        if holds_for_use(cx, whole, cx.types.head(closure)) {
            return true;
        }
    }
    false
}

fn holds_for_use(cx: &Context<'_>, whole: Ty, closure: Head) -> bool
    requires known { HasTy cx.now.types whole }
{
    if let Head::Bound { trait_id, .. } | Head::BuiltIn(trait_id) = cx.types.head(whole)
        && (cx.types.lang(LangItem::Copy) == Some(trait_id)
            || cx.types.lang(LangItem::Drop) == Some(trait_id))
    {
        return false;
    }
    if matches!(cx.types.head(whole), Head::Reference(_))
        || matches!(cx.types.head(whole), Head::Impl(id) if cx.types.lang(LangItem::DropForCopy) == Some(id))
    {
        return false;
    }
    for &part in cx.types.children(whole) {
        if behind_references(cx, part) == closure {
            return true;
        }
    }
    false
}

fn behind_references(cx: &Context<'_>, whole: Ty) -> Head
    requires known { HasTy cx.now.types whole }
{
    let mut ty = whole;
    while let (Head::Reference(_), &[pointee]) = (cx.types.head(ty), cx.types.children(ty)) {
        ty = pointee;
    }
    cx.types.head(ty)
}
