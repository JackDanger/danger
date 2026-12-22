// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bodies of constants are expressions whose value a proof can compute, on every target.

ghost { from Rattle.body.specs.Ranges use HasVariable };

use base::ItemId;
use body::{BinaryOp, Callee, Place, Point, Ranged, Rvalue, Statement, Step, UnaryOp, Variable};
use statements::Summaries;
use types::{Access, ClosedItems, Head, IntTy, KindRef, LangItem, ProofView, Scalar};

/// The other constants that such a body uses.
#[never_panics]
pub(super) fn constants_in(
    items: ClosedItems<'_>,
    summaries: &Summaries,
    constant: ItemId,
    function: Ranged<'_>,
    described: &[ItemId],
) -> Option<Vec<ItemId>> {
    let mut used = Vec::new();
    if !has_plain_places(
        items,
        summaries,
        function,
        items.find(constant)?.krate(),
        described,
    ) {
        return None;
    }

    for index in 0..function.body().end().index() {
        match *function.statement(Point::from_index(index)) {
            Statement::Assign(variable, value) if computes(value, word_of(function, variable)) => {}
            Statement::Call(variable, callee, _) => {
                let Callee::Function(id, _) = function.callee(callee) else {
                    return None;
                };
                let item = items.find(id)?;
                match item.lang() {
                    Some(LangItem::TruncatingCast) if word_of(function, variable).is_none() => {}
                    Some(LangItem::RoundingCast) => {}
                    _ if item.get().constant().is_some() => used.push(id),
                    _ => return None,
                }
            }
            Statement::Write(..)
            | Statement::Scope(..)
            | Statement::Return(_)
            | Statement::Note(_) => {}
            _ => return None,
        }
    }
    Some(used)
}

/// Whether a goal sees each place as its expression, and gives it no name.
#[never_panics]
fn has_plain_places(
    items: ClosedItems<'_>,
    summaries: &Summaries,
    function: Ranged<'_>,
    krate: &str,
    described: &[ItemId],
) -> bool {
    let places = function.places();
    for index in 0..places.len() {
        let place = Place::from_index(index);
        let is_plain = match places.split(place) {
            None => !function.declaration(places.root(place)).site.has_name(),
            Some((_, Step::Deref)) => true,
            Some((parent, Step::Field(_))) => is_record(
                items,
                function.table().head_at(places.ty(parent)),
                krate,
                described,
            ),
            Some((_, Step::Payload { .. } | Step::Element(_))) => false,
        };
        let head = function.table().head_at(places.ty(place));
        if !is_plain || matches!(head, Head::Named(id) if summaries.is_unseen(id)) {
            return false;
        }
    }
    true
}

/// Whether a goal sees its values as records of their fields.
#[never_panics]
fn is_record(items: ClosedItems<'_>, head: Head, krate: &str, described: &[ItemId]) -> bool {
    let Head::Named(id) = head else {
        return head == Head::Tuple;
    };
    let Some(KindRef::Type(it)) = items.find(id).map(|item| item.kind()) else {
        return false;
    };
    !statements::is_recursive(it)
        && (it.get().proof_view() == ProofView::Plain
            || it.item().krate() == krate && !described.contains(&id))
}

/// `word` is the result's type, if that is a `usize` or an `isize`.
#[never_panics]
fn computes(value: Rvalue, word: Option<IntTy>) -> bool {
    match value {
        Rvalue::Unary(UnaryOp::Not, _) | Rvalue::Binary(BinaryOp::Shl, ..) => word.is_none(),
        Rvalue::Binary(BinaryOp::Shr | BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor, ..) =>
            word != Some(IntTy::Isize),
        Rvalue::Operand(_)
        | Rvalue::WideConstant(_)
        | Rvalue::Read(_)
        | Rvalue::Take(_)
        | Rvalue::Borrow(Access::Shared, _)
        | Rvalue::BorrowStatic(_)
        | Rvalue::Reborrow(_)
        | Rvalue::ToSlice(..)
        | Rvalue::Construct(..)
        | Rvalue::Repeat(..)
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::Cast(_) => true,
        _ => false,
    }
}

#[never_panics]
fn word_of(function: Ranged<'_>, variable: Variable) -> Option<IntTy>
    requires { HasVariable function.function.now variable }
{
    match function.table().head_at(function.declaration(variable).ty) {
        Head::Scalar(Scalar::Int(int)) if matches!(int, IntTy::Usize | IntTy::Isize) => Some(int),
        _ => None,
    }
}
