// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a guard may do, and how much of that later arms can see.

ghost { from Rattle.elaborate.specs.Internal.Walking use HasArm, HasExpr, IsReady };
ghost { from RattleLemmas.Quantifiers use All };

use crate::walk::Walk;
use typeck::{Arm, Callee, Expr, ExprKind};
use types::Head;

/// Each allows those before it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Effect {
    Reads,
    Calls,
    Assigns,
}

impl Walk<'_> {
    /// At most. Any form that isn't usual in a guard is taken to assign.
    pub(crate) fn effect_of(&self, guard: Expr) -> Effect
        requires known { IsReady self.now × HasExpr self.now guard }
    {
        let (mut effect, mut waiting) = (Effect::Reads, vec![guard]);
        while let Some(expr) = waiting.pop() {
            if !self.only_reads(expr) {
                effect = Effect::Calls;
            }
            if !self.add_operands(expr, &mut waiting) {
                return Effect::Assigns;
            }
        }
        effect
    }

    /// Apart from its operands. A form that can make or move a value may run its `drop`.
    fn only_reads(&self, expr: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now expr }
    {
        match self.tree.kind(expr) {
            ExprKind::Const(id, _) => self.cx.types.literal(id).is_some(),
            ExprKind::Constant(_)
            | ExprKind::WideConstant(_)
            | ExprKind::ConstParameter(_)
            | ExprKind::Variable(_)
            | ExprKind::Static(_)
            | ExprKind::Field(..)
            | ExprKind::Deref(_)
            | ExprKind::Index(..)
            | ExprKind::Borrow(..)
            | ExprKind::Unary(..)
            | ExprKind::Binary(..)
            | ExprKind::Cast(_)
            | ExprKind::And(..)
            | ExprKind::Or(..) => true,
            _ => false,
        }
    }

    /// Says whether it knows the form.
    fn add_operands(&self, expr: Expr, operands: &mut Vec<Expr>) -> bool
        requires known { HasExpr self.now expr × All (HasExpr self.now) operands.old }
        ensures { All (HasExpr self.now) operands.new }
    {
        match self.tree.kind(expr) {
            ExprKind::Constant(_)
            | ExprKind::WideConstant(_)
            | ExprKind::Text(..)
            | ExprKind::Const(..)
            | ExprKind::ConstParameter(_)
            | ExprKind::Variable(_)
            | ExprKind::Static(_)
            | ExprKind::ThreadLocal(_)
            | ExprKind::Function(..)
            | ExprKind::Closure(_) => {}
            ExprKind::Field(inner, _)
            | ExprKind::Deref(inner)
            | ExprKind::OverloadedDeref(inner)
            | ExprKind::Elements(inner)
            | ExprKind::Borrow(_, inner)
            | ExprKind::Reserve(inner)
            | ExprKind::Reborrow(inner)
            | ExprKind::ToSlice(inner, _)
            | ExprKind::Unary(_, inner)
            | ExprKind::Cast(inner)
            | ExprKind::Value(inner)
            | ExprKind::Called(inner)
            | ExprKind::Let(_, inner) => operands.push(inner),
            ExprKind::Index(left, right)
            | ExprKind::OverloadedIndex(left, right)
            | ExprKind::Binary(_, left, right)
            | ExprKind::And(left, right)
            | ExprKind::Or(left, right) => operands.extend_from_slice(&[left, right]),
            ExprKind::Call(callee, arguments) => {
                if let Callee::Pointer(function) | Callee::Value(function) = callee {
                    operands.push(function);
                }
                operands.extend_from_slice(self.tree.exprs(arguments));
            }
            ExprKind::Construct(_, fields) => {
                for &(_, field) in self.tree.fields(fields) {
                    operands.push(field);
                }
            }
            ExprKind::Match(_, scrutinee, arms) => {
                operands.push(scrutinee);
                for arm in self.tree.arms(arms) {
                    operands.push(arm.body());
                    if let Some(guard) = arm.guard() {
                        operands.push(guard);
                    }
                }
            }
            _ => return false,
        }
        true
    }

    /// Whether a guard that may write through a raw pointer runs between two tests of the subject.
    pub(crate) fn writes_between_tests(&self, arms: &[Arm]) -> bool
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
    {
        let (mut has_tested, mut has_written) = (false, false);
        for arm in arms {
            if self.has_test(arm.pattern()) {
                if has_written {
                    return true;
                }
                has_tested = true;
            }
            if let Some(guard) = arm.guard()
                && has_tested
                && self.effect_of(guard) != Effect::Reads
            {
                if self.first_to_choose(arm.pattern()).is_some() {
                    return true;
                }
                has_written = true;
            }
        }
        false
    }

    /// Whether a place is behind a raw pointer, or the function makes one to it.
    pub(crate) fn has_raw_pointer(&self, place: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now place }
    {
        let mut current = place;
        while let Some(base) = self.tree.base_of(current) {
            if matches!(self.tree.kind(current), ExprKind::Deref(_))
                && matches!(self.cx.types.head(self.tree.ty(base)), Head::Pointer { .. })
            {
                return true;
            }
            current = base;
        }
        match self.tree.kind(current) {
            ExprKind::Variable(variable) => self.tree.is_addressed(variable),
            kind => matches!(kind, ExprKind::ThreadLocal(_)),
        }
    }
}
