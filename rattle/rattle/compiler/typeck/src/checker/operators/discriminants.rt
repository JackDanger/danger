// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts of an enum to an integer.

ghost { from Rattle.typeck.specs.Ids use Builds, HasData, HasExpr };

use crate::checker::Checker;
use crate::{Arm, Error, Expr, ExprKind, Origin, PatternKind};
use base::{ItemId, Span, checked};
use types::{Definition, Form, IntTy, LangItem, Scalar, Variant, Visibility};

pub(crate) fn can_be_cast(definition: &Definition) -> bool {
    definition.is_enum()
        && !definition.variants().is_empty()
        && !definition.has_written_drop()
        && definition.variants().iter().all(|it| is_fieldless(it))
        && numbers_only_units(definition)
}

fn is_fieldless(variant: &Variant) -> bool {
    variant.form() == Form::Unit
        || variant.fields().is_empty() && variant.complete_in() == Visibility::Public
}

/// Whether no variant with brackets has a written discriminant.
fn numbers_only_units(definition: &Definition) -> bool {
    let variants = definition.variants();
    definition.discriminants().iter().all(|written| {
        matches!(variants.get(written.0 as usize), Some(it) if it.form() == Form::Unit)
    })
}

fn tag_of(definition: &Definition) -> IntTy {
    definition.tag().unwrap_or(IntTy::Isize)
}

/// Whether there are several, and each is the first plus its position. Both have to fit on any
/// target.
fn are_consecutive(tag: IntTy, values: &[i128]) -> bool {
    let int = match tag {
        IntTy::Isize | IntTy::Usize => IntTy::I32,
        other => other,
    };
    for index in 0..values.len() {
        let (position, value) = (index as i128, values[index]);
        if values[0].checked_add(position) != Some(value)
            || int.bits_of(position).is_none()
            || int.bits_of(value).is_none()
        {
            return false;
        }
    }
    values.len() > 1
}

impl Checker<'_> {
    /// A constant if the operand is a variant, a cast if the discriminants are consecutive or its
    /// bytes are the discriminant, and otherwise a `match` with an arm for each variant.
    pub(crate) fn discriminant_of(&mut self, span: Span, id: ItemId, operand: Expr) -> Expr
        requires { HasExpr self.old.cx operand × HasData self.old.cx id }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let tag = tag_of(self.cx.definition(id).1);
        if let ExprKind::Construct(variant, _) = self.cx.kind(operand) {
            return self.discriminant(span, tag, self.cx.discriminant(id, variant));
        }

        let Some(values) = self.cx.all_discriminants(id) else {
            return self.discriminant(span, tag, None);
        };
        let ty = self.scalar(Scalar::Int(tag));
        let is_bare = self.cx.definition(id).1.bare_tag(&values).is_some()
            && self.cx.lang(LangItem::RawTag).is_some();
        if is_bare || are_consecutive(tag, &values) {
            return self.cx.add(ExprKind::Cast(operand), ty, span);
        }

        let mut arms = Vec::new();
        for variant in 0..values.len() {
            let fields = self.cx.add_subpatterns(&[]);
            let kind = PatternKind::Construct(checked::to_u32(variant), fields);
            let pattern = self.cx.add_pattern(kind, self.cx.ty(operand), span);
            let number = self.discriminant(span, tag, Some(values[variant]));
            arms.push(Arm::new(pattern, None, number));
        }

        // This uses the operand, which a `match` alone wouldn't.
        let value = self
            .cx
            .add(ExprKind::Value(operand), self.cx.ty(operand), span);
        let kind = ExprKind::Match(Origin::AsIs, value, self.cx.add_arms(&arms));
        self.cx.add(kind, ty, span)
    }

    fn discriminant(&mut self, span: Span, tag: IntTy, value: Option<i128>) -> Expr
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(bits) = value.and_then(|it| tag.bits_of(it)) else {
            return self.reject(span, Error::Unresolved(resolve::Error::Uncomputed));
        };
        let ty = self.scalar(Scalar::Int(tag));
        self.cx.add(ExprKind::Constant(bits), ty, span)
    }
}
