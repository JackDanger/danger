// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literals. A number gets its bits at the end, once its type is known.

ghost {
  from Rattle.typeck.specs.Ids use Builds, HasAnyTy, HasExpr, HasKind, HasNumber, HasTys, Ids
};
ghost { from Rattle.types.specs.Closure.Mentions use parameters_of_lang, sort_of_lang };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use crate::node::{Digits, Number};
use crate::{Callee, Error, Expr, ExprKind};
use base::{ItemId, Span, checked};
use resolve::{integer_bits, nearest_float};
use syntax::{Literal, LiteralToken, escapes};
use types::{Access, FloatTy, Head, IntTy, LangItem, Lifetime, Scalar, Ty, UnknownKind, WideBits};

impl<'src> Checker<'src> {
    pub(super) fn literal(
        &mut self,
        span: Span,
        token: LiteralToken<'src>,
        is_negative: bool,
        expected: Option<Ty>,
    ) -> Expr
        requires { HasAnyTy self.old.cx expected }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (digits, suffix, class) = match token.value() {
            Ok(Literal::Integer { value, suffix }) => {
                (Digits::Integer(value), suffix, UnknownKind::Integer)
            }
            Ok(Literal::Float { digits, suffix }) => (
                Digits::Decimal(Span::new(
                    self.at(token.span()).start(),
                    checked::to_u32(digits.len()),
                )),
                suffix,
                UnknownKind::Float,
            ),
            Ok(Literal::Byte(value)) => {
                (Digits::Integer(value as u128), "u8", UnknownKind::Integer)
            }
            Ok(Literal::Bool(_)) if is_negative => {
                return self.reject(span, Error::WrongOperand(self.cx.boolean()));
            }
            Ok(Literal::Bool(value)) => {
                return self
                    .cx
                    .add(ExprKind::Constant(value as u64), self.cx.boolean(), span);
            }
            Ok(it @ (Literal::String(_) | Literal::RawString(_))) if !is_negative => {
                return self.string(span, it, Some(LangItem::RefStr));
            }
            Ok(it @ (Literal::ByteString(_) | Literal::RawByteString(_))) if !is_negative => {
                return self.string(span, it, None);
            }
            Ok(it @ (Literal::CString(_) | Literal::RawCString(_))) if !is_negative => {
                return self.string(span, it, Some(LangItem::RefCStr));
            }
            Ok(Literal::Char(text))
                if !is_negative
                    && let Some(value) = escapes::character(text.as_bytes()) => {
                let ty = self.scalar(Scalar::Char);
                return self.cx.add(ExprKind::Constant(value as u64), ty, span);
            }
            Ok(_) => {
                return self.reject(
                    span,
                    Error::InvalidLiteral(syntax::LiteralError::InvalidByte),
                );
            }
            Err(error) => return self.reject(span, Error::InvalidLiteral(error)),
        };

        let ty = match (scalar_named(suffix), expected) {
            (Some(scalar), _) => self.scalar(scalar),
            _ if !suffix.is_empty() => return self.reject(span, Error::UnknownSuffix),
            (None, Some(wanted)) if class_of(self.cx.head(wanted)) == class => wanted,
            _ => self.cx.fresh(class),
        };

        let expr = self.cx.add(ExprKind::Constant(0), ty, span);
        let number = Number {
            expr,
            is_negative,
            digits,
        };
        if self.cx.unknown_kind(ty).is_some() {
            self.cx.keep_number(number)
        } else {
            self.settle(number)
        }
        expr
    }

    /// A byte string borrows a static array. A `&str` or a `&CStr`, the holder, has a slice of one.
    fn string(&mut self, span: Span, literal: Literal<'_>, holder: Option<LangItem>) -> Expr
        requires {
            IfSome holder λ it. (sort_of_lang it ≡ Sort.Data) × (parameters_of_lang it ≡ Some 0)
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(mut bytes) = escapes::bytes_of(literal) else {
            return self.reject(
                span,
                Error::InvalidLiteral(syntax::LiteralError::InvalidByte),
            );
        };
        if holder == Some(LangItem::RefCStr) {
            if bytes.contains(&0) {
                return self.reject(span, Error::ZeroInCString);
            }
            bytes.push(0);
        }

        let count = bytes.len() as u64;
        let id = self.cx.add_string(self.cx.own_id(), bytes);
        let Some(holder) = holder else {
            let (byte, length) = (
                self.scalar(Scalar::Int(IntTy::U8)),
                self.cx.leaf(Head::Number(count)),
            );
            let array_ty = self.cx.make(Head::Array, &[], &[byte, length]);
            let array = self.cx.add(ExprKind::Static(id), array_ty, span);
            return self.borrow(Access::Shared, array);
        };

        let (Some(_), Some(holder)) = (self.cx.lang(LangItem::RefSlice), self.cx.lang(holder))
        else {
            return self.reject(span, Error::MissingLangItem);
        };
        let ty = self
            .cx
            .make(Head::Named(holder), &[Lifetime::Inferred], &[]);
        self.cx.add(ExprKind::Text(id, count), ty, span)
    }

    pub(super) fn settle_numbers(&mut self)
        ensures { self.new.cx ≡ self.old.cx }
    {
        let mut index = 0;
        while let Some(&number) = self.cx.numbers().get(index) {
            self.settle(number);
            index += 1;
        }
    }

    fn settle(&mut self, number: Number)
        requires { HasNumber self.old.cx number }
        ensures { self.new.cx ≡ self.old.cx }
    {
        let ty = self.cx.ty(number.expr);
        let Head::Scalar(scalar) = self.cx.head(ty) else {
            return;
        };

        match self.bits(number, scalar) {
            Some(bits) => self
                .cx
                .set_kind(number.expr, constant_of(WideBits::new(bits))),
            None => self.report(self.cx.span(number.expr), Error::LiteralOutOfRange(ty)),
        }
    }

    fn bits(&self, number: Number, scalar: Scalar) -> Option<u128> {
        let float = match (scalar, number.digits) {
            (Scalar::Int(ty), Digits::Integer(magnitude)) => {
                return integer_bits(ty, number.is_negative, magnitude);
            }
            (Scalar::Float(format), Digits::Integer(magnitude)) => nearest_float(
                format,
                number.is_negative,
                magnitude.to_string().as_bytes(),
            ),
            (Scalar::Float(format) | Scalar::MaybeNan(format), Digits::Decimal(span)) =>
                nearest_float(format, number.is_negative, self.text_of(span)),
            _ => None,
        };
        Some(float? as u128)
    }

    // Numbers whose type is still open

    pub(super) fn first_around_open_number(&self) -> Option<Span> {
        for index in 0..self.cx.len() {
            let expr = self.cx.nth(index);
            let ty = self.cx.ty(expr);
            if self.has_open_number(self.cx.children(ty)) && self.cx.may_reach_assumption(ty) {
                return Some(self.cx.span(expr));
            }
        }
        None
    }

    fn has_open_number(&self, types: &[Ty]) -> bool
        requires { HasTys self.now.cx types.now }
    {
        self.cx.any_part(types, |part| {
            matches!(
                self.cx.unknown_kind(part),
                Some(UnknownKind::Integer | UnknownKind::Float)
            )
        })
    }

    pub(super) fn first_open_number(&self) -> Option<Span> {
        for index in 0..self.cx.len() {
            let expr = self.cx.nth(index);
            if self.gives_open_number(expr) {
                return Some(self.cx.span(expr));
            }
        }
        None
    }

    /// Whether it gives a number of open type to an item whose header may rest on an impl, where a
    /// guess would take an assumption. No goal stands for that impl.
    fn gives_open_number(&self, expr: Expr) -> bool
        requires { HasExpr self.now.cx expr }
    {
        if let ExprKind::Call(Callee::Item(id, run) | Callee::Dyn(id, run), _)
        | ExprKind::Function(id, run)
        | ExprKind::Const(id, run) = self.cx.kind(expr)
        {
            let arguments = self.cx.types(run);
            if self.takes_open_number(id, arguments) || self.holds_open_number(arguments) {
                return true;
            }
        }
        self.holds_open_number(&[self.cx.ty(expr)])
    }

    fn holds_open_number(&self, types: &[Ty]) -> bool
        requires { HasTys self.now.cx types.now }
    {
        self.cx.any_part(types, |part| match self.cx.head(part) {
            Head::Named(id) | Head::Impl(id) | Head::Bound { trait_id: id, .. } => {
                self.takes_open_number(id, self.cx.children(part))
            }
            _ => false,
        })
    }

    /// No header in the library rests on such an impl.
    fn takes_open_number(&self, id: ItemId, arguments: &[Ty]) -> bool
        requires { HasTys self.now.cx arguments.now }
    {
        if !self.has_open_number(arguments)
            || matches!(self.cx.items().find(id), Some(item) if item.is_in_library())
        {
            return false;
        }
        for &argument in arguments {
            if self.cx.may_reach_assumption(argument) {
                return true;
            }
        }
        false
    }
}

pub(super) fn constant_of(bits: WideBits) -> ExprKind
    ensures { (ids : Ids) → HasKind ids result }
{
    match bits.narrow() {
        Some(narrow) => ExprKind::Constant(narrow),
        None => ExprKind::WideConstant(bits),
    }
}

/// The literals that take this type where it is expected. Inference alone never gives a `MaybeNan`.
fn class_of(head: Head) -> UnknownKind {
    match head {
        Head::Scalar(Scalar::Int(_)) => UnknownKind::Integer,
        Head::Scalar(Scalar::Float(_) | Scalar::MaybeNan(_)) => UnknownKind::Float,
        _ => UnknownKind::Any,
    }
}

fn scalar_named(suffix: &str) -> Option<Scalar> {
    Some(match suffix {
        "u8" => Scalar::Int(IntTy::U8),
        "u16" => Scalar::Int(IntTy::U16),
        "u32" => Scalar::Int(IntTy::U32),
        "u64" => Scalar::Int(IntTy::U64),
        "u128" => Scalar::Int(IntTy::U128),
        "usize" => Scalar::Int(IntTy::Usize),
        "i8" => Scalar::Int(IntTy::I8),
        "i16" => Scalar::Int(IntTy::I16),
        "i32" => Scalar::Int(IntTy::I32),
        "i64" => Scalar::Int(IntTy::I64),
        "i128" => Scalar::Int(IntTy::I128),
        "isize" => Scalar::Int(IntTy::Isize),
        "f32" => Scalar::Float(FloatTy::Binary32),
        "f64" => Scalar::Float(FloatTy::Binary64),
        _ => return None,
    })
}
