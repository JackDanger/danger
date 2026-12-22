// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Roughly how large a type is. A wrong guess only wastes memory or time.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy, HasTys };
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Context;
use limits::{MAX_TYPES_IN_SIZE_GUESS, UNKNOWN_SIZE_GUESS};
use types::{Definition, Head, LangItem, Scalar, Ty};

const WORD: u32 = 8;

/// In bytes. An enum counts as all of its variants.
pub(crate) fn guess_size(cx: &mut Context<'_>, whole: Ty) -> u32
    requires known { HasTy cx.old.types whole }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (mut size, mut pending) = (0u32, vec![(whole, 1u32)]);
    for _ in 0..MAX_TYPES_IN_SIZE_GUESS {
        let Some((ty, copies)) = pending.pop() else {
            return size;
        };
        size = size.saturating_add(take_apart(cx, ty, copies, &mut pending));
    }
    size.saturating_add(UNKNOWN_SIZE_GUESS)
}

/// Adds the parts of this many copies of a type, each with its own number, and gives the bytes that remain.
fn take_apart(cx: &mut Context<'_>, ty: Ty, copies: u32, pending: &mut Vec<(Ty, u32)>) -> u32
    requires known { HasTy cx.old.types ty × All (λ it. HasTy cx.old.types it.0) pending.old }
    ensures typed {
        Extends cx.old.types cx.new.types × All (λ it. HasTy cx.new.types it.0) pending.new
    }
{
    let (own, each) = (
        own_size(cx, ty),
        copies.saturating_mul(copies_of_parts(cx, ty)),
    );
    for &part in &parts(cx, ty) {
        pending.push((part, each));
    }
    copies.saturating_mul(own)
}

/// Without its parts.
fn own_size(cx: &Context<'_>, ty: Ty) -> u32
    requires known { HasTy cx.now.types ty }
{
    match cx.types.head(ty) {
        Head::Scalar(Scalar::Int(int)) => int.mask().count_ones() / 8,
        Head::Scalar(Scalar::Bool) => 1,
        Head::Scalar(Scalar::Unit) | Head::Never => 0,
        Head::Scalar(_) | Head::Reference(_) | Head::Pointer { .. } | Head::Function { .. } => WORD,
        Head::Array | Head::MaybeUninit | Head::Tuple | Head::Closure(_) => 0,
        _ if cx.lang_of(ty) == Some(LangItem::NonNull) => WORD,
        _ => match cx.definition(ty) {
            Some(it) if is_wide(it) => UNKNOWN_SIZE_GUESS,
            Some(it) if it.is_enum() => 1,
            Some(it) if !it.variants().is_empty() => 0,
            _ => UNKNOWN_SIZE_GUESS,
        },
    }
}

/// Whether it has too many variants or fields to look at.
fn is_wide(it: &Definition) -> bool {
    let mut count: usize = 0;
    for variant in it.variants() {
        count = count.saturating_add(variant.fields().len().max(1));
        if count > MAX_TYPES_IN_SIZE_GUESS as usize {
            return true;
        }
    }
    false
}

fn copies_of_parts(cx: &Context<'_>, ty: Ty) -> u32
    requires known { HasTy cx.now.types ty }
{
    match cx.array_length(ty) {
        Some(length) => u32::try_from(length).unwrap_or(u32::MAX),
        None if cx.types.head(ty) == Head::Array => UNKNOWN_SIZE_GUESS,
        None => 1,
    }
}

/// The types that it holds directly.
fn parts(cx: &mut Context<'_>, ty: Ty) -> Vec<Ty>
    requires known { HasTy cx.old.types ty }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    let mut parts = Vec::new();
    if matches!(cx.definition(ty), Some(it) if is_wide(it)) {
        return parts;
    }
    if let Some((element, _)) = cx.types.as_array(ty) {
        parts.push(element);
    } else if let Head::MaybeUninit | Head::Tuple | Head::Closure(_) | Head::Named(_) = cx
        .types
        .head(ty)
    {
        for variant in 0..cx.variant_count(ty) {
            parts.extend_from_slice(cx.fields(ty, variant).as_slice());
        }
    }
    parts
}
