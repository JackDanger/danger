// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators' impls for numbers that core leaves out, since there would be thousands.

ghost { from Rattle.traits.specs.Assumptions use HasAsked };
ghost { from Rattle.types.specs.Table use Has };

use crate::solver::Asked;
use types::proved::Inference;
use types::{Access, Head, LangItem, Ty};

/// Those are the ones with an operand behind a `&`, and shifts by most types of amount.
pub(crate) fn may_be_left_out(inference: &Inference, lang: LangItem, asked: &Asked) -> bool
    requires { HasAsked inference.now.table asked.now }
{
    let Some(is_left_borrowed) = is_borrowed_number(inference, asked.self_ty) else {
        return false;
    };
    if matches!(lang, LangItem::Neg | LangItem::Not) {
        return is_left_borrowed;
    }

    let Some(bound) = asked.whole else {
        return false;
    };
    let Some(&right) = inference.children(bound).get(1) else {
        return false;
    };
    let Some(is_right_borrowed) = is_borrowed_number(inference, right) else {
        return false;
    };
    match lang {
        LangItem::Shl | LangItem::ShlAssign | LangItem::Shr | LangItem::ShrAssign => true,
        LangItem::Add
        | LangItem::AddAssign
        | LangItem::Sub
        | LangItem::SubAssign
        | LangItem::Mul
        | LangItem::MulAssign
        | LangItem::Div
        | LangItem::DivAssign
        | LangItem::Rem
        | LangItem::RemAssign
        | LangItem::BitAnd
        | LangItem::BitAndAssign
        | LangItem::BitOr
        | LangItem::BitOrAssign
        | LangItem::BitXor
        | LangItem::BitXorAssign => is_left_borrowed || is_right_borrowed,
        _ => false,
    }
}

/// It is `None` if the type can be neither a number nor a `&` to one.
fn is_borrowed_number(inference: &Inference, ty: Ty) -> Option<bool>
    requires { Has inference.now.table ty }
{
    let (number, is_borrowed) = match (inference.head(ty), inference.children(ty).first()) {
        (Head::Reference(Access::Shared), Some(&pointee)) => (pointee, true),
        _ => (ty, false),
    };
    matches!(inference.head(number), Head::Scalar(_) | Head::Unknown(_)).then_some(is_borrowed)
}
