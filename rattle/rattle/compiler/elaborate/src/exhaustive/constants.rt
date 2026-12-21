// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which variant a constant is. A pattern compares it by `==`, so only exhaustiveness needs to know.

ghost { from Rattle.elaborate.specs.Internal.Trees use Agree };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasAnyTy, HasTy };
ghost { from Rattle.typeck.specs.Ids use HasExpr, HasPattern };
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Context;
use base::Span;
use typeck::{ClosedTree, Expr, ExprKind, Pattern, PatternKind};
use types::{Head, LangItem, Origin, Ty};

/// What `Item::variant` gives for a constant with this value.
pub(crate) fn variant_of_value(
    cx: &mut Context<'_>,
    tree: &ClosedTree<'_>,
    value: Expr,
) -> Option<(u32, u32)>
    requires known { Agree cx.old.types tree.now × HasExpr tree.now value }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let mut fields = Vec::new();
    let variant = find_variant(cx, tree, value, &mut fields)?;

    // With any other `==`, a value might equal none of the constants that cover its type.
    while let Some(field) = fields.pop() {
        if !derives_equality(cx, tree.span(field), tree.ty(field)) {
            return None;
        }
    }
    Some(variant)
}

/// Adds the field of each struct on the way.
fn find_variant(
    cx: &Context<'_>,
    tree: &ClosedTree<'_>,
    value: Expr,
    fields: &mut Vec<Expr>,
) -> Option<(u32, u32)>
    requires known {
        Agree cx.now.types tree.now × HasExpr tree.now value × All (HasExpr tree.now) fields.old
    }
    ensures typed { All (HasExpr tree.now) fields.new }
{
    let mut part = value;
    loop {
        let ty = tree.ty(part);
        match tree.kind(part) {
            ExprKind::Const(id, _) => return cx.types.item(id).variant(),
            ExprKind::Called(inner) | ExprKind::Ascribe(inner, _) => part = inner,
            ExprKind::Construct(position, written) => match tree.fields(written) {
                [] => return Some((position, most_variants(cx, ty))),
                &[(_, field)] if is_plain_wrapper(cx, ty) => {
                    fields.push(field);
                    part = field;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

/// Whether a type has one variant, and its derives can see no named impl.
fn is_plain_wrapper(cx: &Context<'_>, ty: Ty) -> bool
    requires known { HasTy cx.now.types ty }
{
    let Head::Named(id) = cx.types.head(ty) else {
        return false;
    };
    most_variants(cx, ty) == 1 && cx.types.item(id).generics().imported().is_empty()
}

fn most_variants(cx: &Context<'_>, ty: Ty) -> u32
    requires known { HasTy cx.now.types ty }
{
    cx.variant_count(ty)
        .saturating_add(cx.is_non_exhaustive(ty) as u32)
}

fn derives_equality(cx: &mut Context<'_>, span: Span, ty: Ty) -> bool
    requires known { HasTy cx.old.types ty }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let Some(witness) = equality_of(cx, span, ty) else {
        return false;
    };
    matches!(cx.types.head(witness), Head::Impl(id) if cx.types.impl_of(id).origin() == Origin::Derived)
}

/// The witness of its lawful `==`, or else of its loose one.
fn equality_of(cx: &mut Context<'_>, span: Span, ty: Ty) -> Option<Ty>
    requires known { HasTy cx.old.types ty }
    ensures typed { Extends cx.old.types cx.new.types × HasAnyTy cx.new.types result }
{
    if let Some(lawful) = cx.witness(LangItem::PartialEq, ty) {
        return Some(lawful);
    }
    let loose = cx.types.lang(LangItem::LoosePartialEq)?;
    let equals = cx.method_of(span, loose)?;
    let arguments = cx.method_arguments(equals.id, ty, Some(ty))?;
    Some(*arguments.as_slice().last()?)
}

/// The position of its variant and how many there may be, if a pattern is such a constant.
pub(super) fn variant_of(
    cx: &Context<'_>,
    tree: &ClosedTree<'_>,
    pattern: Pattern,
) -> Option<(u32, u32)>
    requires known { Agree cx.now.types tree.now × HasPattern tree.now pattern }
{
    if let PatternKind::Equal(value) = tree.pattern_kind(pattern)
        && let ExprKind::Const(id, _) = tree.kind(value)
    {
        return cx.types.item(id).variant();
    }
    None
}

/// How many variants there may be, if a column has only such constants.
pub(super) fn variant_count_of(
    cx: &Context<'_>,
    tree: &ClosedTree<'_>,
    column: &[Pattern],
) -> Option<u32>
    requires known { Agree cx.now.types tree.now × All (HasPattern tree.now) column.now }
{
    let mut count = None;
    for &pattern in column {
        count = Some(variant_of(cx, tree, pattern)?.1);
    }
    count
}
