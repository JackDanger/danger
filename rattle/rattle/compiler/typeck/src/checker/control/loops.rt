// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops and labeled blocks.

ghost { from Rattle.typeck.specs.Forms use Continues };
ghost {
  from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyLabel, HasAnyTy, HasExpr, HasLabel, HasTy
};

use super::{Arms, Entered, Join, Source};
use crate::checker::Checker;
use crate::checker::patterns::has_ref;
use crate::checker::steps::{Rest, Step};
use crate::context::{Frame, Target};
use crate::{Expr, ExprKind, Label, Origin};
use base::Span;
use syntax::{Block, Ident};
use types::Ty;

impl<'src> Checker<'src> {
    pub(crate) fn enter(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        is_loop: bool,
        ty: Option<Ty>,
    ) -> Entered
        requires { HasAnyTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasLabel self.new.cx result.label }
    {
        let name = match written {
            Some(ident) => self.at(ident.span()),
            None => Span::new(0, 0),
        };
        let target = Target {
            outer: self.cx.frame().innermost,
            is_loop,
            needs_label: !is_loop,
            ty,
            is_reached: false,
        };
        let label = self.cx.add_target(name, target);
        self.set_innermost(Some(label));
        Entered {
            span,
            label,
            outer_names: self.cx.names().len(),
            was_unreachable: self.is_unreachable,
        }
    }

    fn set_innermost(&mut self, innermost: Option<Label>)
        requires { HasAnyLabel self.old.cx innermost }
        ensures { self.new.cx ≡ self.old.cx }
    {
        self.cx.set_frame(Frame {
            innermost,
            ..self.cx.frame()
        });
    }

    fn set_needs_label(&mut self, label: Label, needs_label: bool)
        requires { HasLabel self.old.cx label }
        ensures { self.new.cx ≡ self.old.cx }
    {
        self.cx.set_target(
            label,
            Target {
                needs_label,
                ..self.cx.target(label)
            },
        );
    }

    /// For a loop that has no value.
    pub(crate) fn leave(&mut self, entered: Entered)
        requires { HasLabel self.old.cx entered.label }
        ensures { self.new.cx ≡ self.old.cx }
    {
        self.set_innermost(self.cx.target(entered.label).outer);
        self.cx.truncate_names(entered.outer_names);
        self.is_unreachable = entered.was_unreachable;
    }

    /// Gives `start`, with whether a `break` has reached it.
    fn leave_with_value(&mut self, label: Label, start: Join) -> Join
        requires { HasLabel self.old.cx label × HasTy self.old.cx start.ty }
        ensures { (self.new.cx ≡ self.old.cx) × HasTy self.new.cx result.ty }
    {
        let target = self.cx.target(label);
        self.set_innermost(target.outer);
        Join {
            is_reached: target.is_reached,
            ..start
        }
    }

    pub(crate) fn labeled_block(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        block: Block<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let start = self.new_join(expected);
        let entered = self.enter(span, written, false, Some(start.ty));
        let for_tail = if self.expects_nothing() {
            expected
        } else {
            Some(start.ty)
        };
        self.block(block, for_tail, Rest::LabeledBlock(entered, start))
    }

    /// Whether the form around the current expression asks nothing of its type. Others, such as a `let`,
    /// expect a type that is yet to be inferred, and a `break` decides that before the tail is checked.
    fn expects_nothing(&self) -> bool {
        let mut depth = 0usize;
        while let Some(rest) = self.waiting_rest(depth) {
            match rest {
                Rest::Tail(_)
                | Rest::BlockWithItems { .. }
                | Rest::UnsafeBlock { .. }
                | Rest::Unary(..) => depth = depth.saturating_add(1),
                _ => return takes_any_type(rest),
            }
        }
        false
    }

    pub(crate) fn after_labeled_block(&mut self, entered: Entered, start: Join, value: Expr) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasTy self.old.cx start.ty
            × HasExpr self.old.cx value
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let mut join = self.leave_with_value(entered.label, start);
        let body = self.arrive_inside(&mut join, value);
        self.is_unreachable = entered.was_unreachable;
        let kind = ExprKind::Labeled(entered.label, self.coerce_jump(join, body));
        self.cx.add(kind, self.joined(join), entered.span)
    }

    /// The tail is coerced while the block's variables are alive, even if it wasn't told its type.
    fn arrive_inside(&mut self, join: &mut Join, block: Expr) -> Expr
        requires { HasTy self.old.cx join.old.ty × HasExpr self.old.cx block }
        ensures { Builds self.old.cx self.new.cx result × HasTy self.new.cx join.new.ty }
    {
        match self.cx.kind(block) {
            ExprKind::Block(statements, tail) if !self.is_jump(block) && self.expects_nothing() => {
                let value = self.arrive(join, tail);
                let kind = ExprKind::Block(statements, value);
                self.cx.add(kind, self.cx.ty(value), self.cx.span(block))
            }
            _ => self.arrive(join, block),
        }
    }

    pub(crate) fn plain_loop(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        block: Block<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let start = self.new_join(expected);
        let entered = self.enter(span, written, true, Some(start.ty));
        self.coerced_block(block, self.cx.unit(), Rest::LoopBody(entered, start))
    }

    pub(crate) fn loop_after_body(&mut self, entered: Entered, start: Join, body: Expr) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasTy self.old.cx start.ty
            × HasExpr self.old.cx body
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let join = self.leave_with_value(entered.label, start);
        self.is_unreachable = entered.was_unreachable;
        let kind = ExprKind::Loop(Origin::AsIs, entered.label, body);
        self.cx.add(kind, self.joined(join), entered.span)
    }

    /// `loop { if condition { body } else { break } }`
    pub(crate) fn while_loop(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        source: Source<'src>,
        block: Block<'src>,
    ) -> Step
        ensures { Continues self.old.cx self.new.cx result }
    {
        let entered = self.enter(span, written, true, None);
        self.set_needs_label(entered.label, true);
        self.condition(source, Rest::WhileCondition(entered, block))
    }

    pub(crate) fn while_after_condition(
        &mut self,
        entered: Entered,
        block: Block<'src>,
        condition: Expr,
    ) -> Step
        requires { HasLabel self.old.cx entered.label × HasExpr self.old.cx condition }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.set_needs_label(entered.label, false);
        self.coerced_block(block, self.cx.unit(), Rest::WhileBody(entered, condition))
    }

    pub(crate) fn while_after_body(&mut self, entered: Entered, condition: Expr, body: Expr) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasExpr self.old.cx condition
            × HasExpr self.old.cx body
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.leave(entered);

        let (Entered { span, label, .. }, unit) = (entered, self.cx.unit());
        let stop = self.plain_break(span, label);
        let step = self.cx.add(ExprKind::If(condition, body, stop), unit, span);
        self.cx
            .add(ExprKind::Loop(Origin::While, label, step), unit, span)
    }

    pub(crate) fn plain_break(&mut self, span: Span, label: Label) -> Expr
        ensures { Builds self.old.cx self.new.cx result }
    {
        let nothing = self.unit(span);
        let jump = self
            .cx
            .add(ExprKind::Break(label, nothing), self.cx.never(), span);
        self.cx
            .add(ExprKind::NeverToAny(jump), self.cx.unit(), span)
    }
}

fn takes_any_type(rest: Rest<'_>) -> bool {
    match rest {
        Rest::LetInferred(_, source) => has_ref(source.pattern),
        Rest::Tested(_, pattern) => has_ref(pattern),
        Rest::Scrutinee(_, arms, _) => any_has_ref(arms),
        Rest::Pointer(..)
        | Rest::IndexBase(..)
        | Rest::Index(..)
        | Rest::FieldBase(..)
        | Rest::Borrowed(..)
        | Rest::BinaryLeft(..)
        | Rest::ComparedLeft(..)
        | Rest::Cast(_)
        | Rest::Callee(_)
        | Rest::Receiver(..)
        | Rest::Statement(_)
        | Rest::IfBody(..)
        | Rest::IfElse(..)
        | Rest::ArmBody(..)
        | Rest::LabeledBlock(..) => true,
        _ => false,
    }
}

fn any_has_ref(arms: Arms<'_>) -> bool {
    for index in 0..arms.len() {
        if has_ref(arms.element(index).pattern()) {
            return true;
        }
    }
    false
}
