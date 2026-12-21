// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a head alone says of an entry's term.

ghost { from Rattle.limits.specs.TheConstants use MAX_BUILT_IN_PARTS };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasable use HasArity, HasView, IsTraitItem };
ghost {
  from Rattle.lower.specs.Internal.Erasures.Erasing use IsNoLangType, IsTaken, contents, known_by
};
ghost { from Rattle.lower.specs.Internal.Erasures.Interning use is_plain, plain_type, term_for };
ghost { from Rattle.lower.specs.Internal.Families use arity_of, id_of };
ghost { from Rattle.lower.specs.Internal.Ready use world_by };
ghost { from Rattle.lower.specs.Internal.Vectors use named_form };
ghost { from Rattle.lower.specs.Known use Known, trait_in };
ghost { from Rattle.lower.specs.Order use past_bindings };
ghost { from Rattle.lower.specs.Terms use format_of, is_marker_trait, parameter_shows, scalar_of };
ghost { from Rattle.lower.types use context-Error as Error };
ghost { from Rattle.mir.specs.Meaning use format_of as mir_format_of, term_of, ty_of };
ghost { from Rattle.types.specs.Arity use HasItsChildren };
ghost { from Rattle.types.specs.Closure.Closed use KnowsItem };
ghost { use Rattle.types.specs.Checks.Kinds as kinds };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from Rattle.types.specs.Closure.Mentions use bound_of };
ghost { use Rattle.types.specs.Checks.Settled as settled };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost {
  from Rattle.types.types use
    head-Head as Head, item-Generics as Generics, item-ItemKind as ItemKind
};
ghost { from RattleLemmas.Options use IfSome, IsSome, MatchOption, and_then as option_and_then };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use MatchResult };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::built_in::BuiltIn;
use crate::checked::nth;
use crate::{Context, Error};
use base::ItemId;
use mir::{List, Term, TermIndex};
use types::{
    FloatTy, Head, IntTy, Item, ItemKind, LangItem, Parameter, Part, Scalar, Table, Trait, Ty,
};

pub(crate) fn trait_item<'a>(cx: &Context<'a>, id: ItemId) -> (&'a Item, &'a Trait)
    requires { IsTrait cx.now.items.now id }
    ensures found { item_at cx.now.items.now id ≡ Some result.0.now }
    ensures kind { result.0.now.kind ≡ ItemKind.Trait result.1.now }
    ensures known { KnowsItem cx.now.items.now result.0.now }
{
    let item = cx.items.find(id).unwrap();
    let ItemKind::Trait(it) = item.kind() else {
        unreachable!()
    };
    (item, it)
}

pub(crate) fn trait_in(table: &Table, bound: Ty) -> Option<ItemId>
    requires { Has table.now bound }
    ensures value { result ≡ trait_in table.now bound }
    ensures kinds { result ≡ kinds.trait_in table.now bound }
{
    match table.head_at(bound) {
        Head::Bound { trait_id, .. } => Some(trait_id),
        _ => None,
    }
}

/// An argument of a bound, or the type that a binding gives.
pub(crate) fn past_bindings(table: &Table, argument: Ty) -> Ty
    requires { Has table.now argument }
    ensures value { result ≡ past_bindings table.now argument }
    ensures has { Has table.now result }
{
    let mut value = argument;
    while let (Head::Binding(_), &[inner]) = (table.head_at(value), table.children_at(value)) {
        value = inner;
    }
    value
}

pub(crate) fn shown_by(table: &Table, parameter: &Parameter) -> Option<ItemId>
    requires { HasAny table.now (bound_of parameter.now) }
    ensures value {
        (known : Known) (generics : Generics)
        → result ≡ parameter_shows known generics table.now parameter.now
    }
    ensures kinds { result ≡ option_and_then (kinds.trait_in table.now) (bound_of parameter.now) }
{
    match parameter {
        Parameter::Witness(bound) => trait_in(table, *bound),
        _ => None,
    }
}

pub(crate) fn trait_of_impl(cx: &Context<'_>, id: ItemId) -> Option<ItemId>
    requires { HasView cx.now }
    ensures { result ≡ (known_by cx.now).impl_shows id }
{
    let item = cx.find(id)?;
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    trait_in(item.table(), it.implements()?)
}

/// The trait that this part of a witness for `whole` is a witness for.
pub(crate) fn trait_of_part(cx: &Context<'_>, whole: ItemId, index: u32) -> Option<ItemId>
    requires { IsTrait cx.now.items.now whole }
    ensures { result ≡ (known_by cx.now).part_shows whole index }
{
    let (item, it) = trait_item(cx, whole);
    match it.parts().get(index as usize)? {
        Part::Witness(bound) => trait_in(item.table(), *bound),
        Part::Family(id) => Some(*id),
        Part::Type(_) => None,
    }
}

/// What an entry needs besides its parts: a built-in impl takes its type's own arguments, even a
/// pointer's.
#[inline(always)]
pub(crate) fn contents(table: &Table, ty: Ty) -> &[Ty]
    requires { Has table.now ty × HasItsChildren table.now ty }
    ensures value { result.now ≡ contents table.now ty }
    ensures has { All (Has table.now) result.now }
{
    match (table.head_at(ty), table.children_at(ty)) {
        (Head::BuiltIn(_), &[of, ..]) => table.children_at(of),
        _ => &[],
    }
}

pub(crate) fn is_marker(cx: &Context<'_>, shows: Option<ItemId>) -> bool
    requires { IfSome shows (IsTraitItem cx.now) }
    ensures value { result ≡ is_marker_trait (known_by cx.now) shows }
    ensures settled { result ≡ settled.is_marker_trait (world_by cx.now) shows }
{
    match shows {
        Some(trait_id) => trait_item(cx, trait_id).1.is_marker(),
        None => false,
    }
}

/// Whether an item of the crate, or an impl of a trait, has this id.
pub(crate) fn is_taken(cx: &Context<'_>, id: ItemId) -> bool
    requires { HasView cx.now }
    ensures free {
        result ≡ false
        → ((known_by cx.now).has_item id ≡ false) × ((known_by cx.now).impl_shows id ≡ None)
    }
    ensures taken {
        IsTrue result
        → IsTrue ((known_by cx.now).has_item id) ⊎ IsSome ((known_by cx.now).impl_shows id)
    }
{
    cx.items.find(id).is_some() || trait_of_impl(cx, id).is_some()
}

/// A vector's form. No other has this head, since a tuple's form names its struct.
const SIMD: Head = Head::Tuple;

pub(crate) fn named_form(cx: &Context<'_>, id: ItemId, count: usize) -> Head
    ensures { result ≡ named_form (known_by cx.now) id count }
{
    let is_simd = cx.items.lang(LangItem::Simd) == Some(id);
    let is_vector = (count == 2) & is_simd;
    if is_vector { SIMD } else { Head::Named(id) }
}

pub(crate) fn built_in_type(cx: &Context<'_>, it: BuiltIn) -> Result<Head, Error>
    ensures {
        MatchResult result
          (λ form.
            (form ≡ Head.Named (id_of it))
            × IsNoLangType (known_by cx.now) (id_of it)
            × (arity_of it ≤ MAX_BUILT_IN_PARTS))
          (λ error.
            ((error ≡ Error.TooManyParts) × (MAX_BUILT_IN_PARTS < arity_of it))
            ⊎ IsTaken (known_by cx.now) (id_of it) error)
    }
{
    let id = it.checked_id()?;
    for lang in [
        LangItem::NonNull,
        LangItem::Table,
        LangItem::RefSlice,
        LangItem::MutSlice,
        LangItem::BoxDyn,
        LangItem::Simd,
    ] {
        if cx.items.lang(lang) == Some(id) {
            return Err(Error::IdTaken(id));
        }
    }
    Ok(Head::Named(id))
}

pub(crate) fn scalar_for(form: Head) -> Option<mir::Ty>
    ensures {
        MatchOption result
          (is_plain form ≡ false)
          λ ty. (is_plain form ≡ true) × (ty_of ty ≡ plain_type form)
    }
{
    match form {
        Head::Scalar(scalar) => Some(erase_scalar(scalar)),
        Head::Reference(_) => Some(mir::Ty::NonNull),
        Head::Pointer { .. } => Some(mir::Ty::RawPointer),
        _ => None,
    }
}

pub(crate) fn term_for<'t>(form: Head, arguments: &'t [TermIndex]) -> Term<'t>
    requires { HasArity form (length arguments.now) }
    ensures { term_of result ≡ term_for form arguments.now }
{
    match form {
        Head::Number(number) => Term::Const(number),
        Head::Array => Term::Array(nth(arguments, 0), nth(arguments, 1)),
        SIMD => Term::Simd(nth(arguments, 0), nth(arguments, 1)),
        Head::MaybeUninit => Term::MaybeUninit(mir::Ty::Term(nth(arguments, 0))),
        Head::Part(index) => Term::Part(nth(arguments, 0), index),
        Head::Apply(_) if let [family, own @ ..] = arguments => Term::Apply(
            *family,
            List::new(own),
        ),
        Head::Named(id) => Term::Named(id, List::new(arguments)),
        Head::Impl(id) => Term::Impl(id, List::new(arguments)),
        _ => Term::Type(scalar_for(form).unwrap_or(mir::Ty::Unit)),
    }
}

fn erase_scalar(scalar: Scalar) -> mir::Ty
    ensures { ty_of result ≡ scalar_of scalar }
{
    match scalar {
        Scalar::Unit => mir::Ty::Unit,
        Scalar::Bool => mir::Ty::Bool,
        // MIR has no scalar for it that mixes with `u32`, as the two pointers do, so it has no niche.
        // A struct with a valid range would slow a loop over text by about 23%, unoptimized.
        Scalar::Char => mir::Ty::Int(mir::IntTy::U32),
        Scalar::Int(IntTy::Usize) => mir::Ty::Usize,
        Scalar::Int(IntTy::Isize) => mir::Ty::Isize,
        Scalar::Int(IntTy::U8) => mir::Ty::Int(mir::IntTy::U8),
        Scalar::Int(IntTy::U16) => mir::Ty::Int(mir::IntTy::U16),
        Scalar::Int(IntTy::U32) => mir::Ty::Int(mir::IntTy::U32),
        Scalar::Int(IntTy::U64) => mir::Ty::Int(mir::IntTy::U64),
        Scalar::Int(IntTy::U128) => mir::Ty::Int(mir::IntTy::U128),
        Scalar::Int(IntTy::I8) => mir::Ty::Int(mir::IntTy::I8),
        Scalar::Int(IntTy::I16) => mir::Ty::Int(mir::IntTy::I16),
        Scalar::Int(IntTy::I32) => mir::Ty::Int(mir::IntTy::I32),
        Scalar::Int(IntTy::I64) => mir::Ty::Int(mir::IntTy::I64),
        Scalar::Int(IntTy::I128) => mir::Ty::Int(mir::IntTy::I128),
        Scalar::Float(format) => mir::Ty::Float(erase_format(format)),
        Scalar::MaybeNan(format) => mir::Ty::MaybeNan(erase_format(format)),
    }
}

fn erase_format(format: FloatTy) -> mir::Format
    ensures { mir_format_of result ≡ format_of format }
{
    match format {
        FloatTy::Binary32 => mir::Format::Binary32,
        FloatTy::Binary64 => mir::Format::Binary64,
    }
}
