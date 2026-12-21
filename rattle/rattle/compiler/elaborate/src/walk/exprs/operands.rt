// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluating operands in order, and which of them are used where they are.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use OwesValue, OwesValues, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    HasExpr, HasField, HasValue, HasVariable, IsReady, Keeps
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::context::Copying;
use crate::op::Value;
use crate::place::Use;
use crate::walk::Walk;
use crate::walk::exprs::Unfinished;
use crate::walk::places::Need;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use typeck::{Expr, ExprKind, Variable};

const MOST_IN_PLACE: usize = 16;

impl<'a> Walk<'a> {
    /// A value that later operands can't change.
    pub(crate) fn operand(&mut self, todo: &mut Tasks<'a>, expr: Expr)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { OwesValue self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.operand_or_last(todo, expr, false);
    }

    /// A value for the very next statement.
    pub(crate) fn last_operand(&mut self, todo: &mut Tasks<'a>, expr: Expr)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { OwesValue self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.operand_or_last(todo, expr, true);
    }

    pub(crate) fn operand_or_last(&mut self, todo: &mut Tasks<'a>, expr: Expr, is_last: bool)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { OwesValue self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        match self.start_operand(expr, is_last) {
            Ok(value) => todo.give_value(self, value),
            Err(rest) => self.finish_operand(todo, expr, rest),
        }
    }

    /// Gives the value if no other expression has to be evaluated for it.
    pub(crate) fn start_operand(&mut self, expr: Expr, is_last: bool) -> Result<Value, Unfinished>
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfOk result (HasValue self.new) }
    {
        let (ty, span) = (self.tree.ty(expr), self.tree.span(expr));
        if is_last && self.tree.kind(expr).is_place() {
            let need = if self.cx.is_copy(ty) {
                Need::Read
            } else {
                Need::Move
            };
            return match self.short_path(expr) {
                Some(place) => Ok(self.consume(span, place)),
                None => Err(Unfinished::Place(need)),
            };
        }

        if let Some(bits) = self.cx.bits_of(self.tree, expr) {
            return Ok(Value::Constant(ty, bits));
        }
        if let ExprKind::Variable(variable) = self.tree.kind(expr)
            && self.stays_the_same(variable)
            && self.cx.copying(ty) == Copying::Always
        {
            return Ok(Value::Copy(self.mention(variable, span.start())));
        }
        Err(Unfinished::Value)
    }

    /// Whether it surely can't be assigned from here on. A `pin` parameter needs no `mut` for that.
    fn stays_the_same(&self, variable: Variable) -> bool
        requires known { IsReady self.now × HasVariable self.now variable }
    {
        let (declared, draft) = (self.tree.variable(variable), &self.open.draft);
        !declared.is_mutable()
            && !declared.is_pinned()
            && !matches!(draft.variable(variable), Some(it) if draft.places().is(it, Use::Unassigned))
    }

    pub(crate) fn finish_operand(&mut self, todo: &mut Tasks<'a>, expr: Expr, rest: Unfinished)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { OwesValue self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (ty, span) = (self.tree.ty(expr), self.tree.span(expr));
        if let Unfinished::Place(need) = rest {
            then!(self, todo, [Task::Place(expr, need), Task::Consume(span)]);
        } else if self.cx.is_unit(ty) {
            todo.give_value(self, Value::Constant(ty, 0));
            todo.push(self, Task::Expr(None, expr));
        } else {
            let temporary = self.temporary(span, ty);
            if self.needs_release(ty) {
                todo.push(self, Task::Pending(temporary));
            } else {
                todo.give_value(self, Value::Move(temporary));
            }
            todo.push(self, Task::Expr(Some(temporary), expr));
        }
    }

    /// Evaluates these in order. Variables at the end are used where they are.
    pub(crate) fn operands(&mut self, todo: &mut Tasks<'a>, exprs: &[Expr])
        requires known { IsReady self.old × All (HasExpr self.old) exprs.now }
        requires todo { OwesValues (length exprs.now) self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        for index in 0..exprs.len() {
            let (expr, later) = (exprs[index], &exprs[index + 1..]);
            match self.start_operand(expr, self.is_used_in_place(expr, later)) {
                Ok(value) => todo.give_value(self, value),
                Err(rest) => {
                    self.leave_operands(todo, later);
                    return self.finish_operand(todo, expr, rest);
                }
            }
        }
    }

    /// Leaves a task for each, since an earlier operand is not finished.
    fn leave_operands(&self, todo: &mut Tasks<'a>, exprs: &[Expr])
        requires known { IsReady self.now × All (HasExpr self.now) exprs.now }
        requires todo { OwesValues (length exprs.now + 1) self.now todo.old }
        ensures { OwesValue self.now todo.new }
    {
        for index in (0..exprs.len()).rev() {
            let (expr, later) = (exprs[index], &exprs[index + 1..]);
            if self.is_used_in_place(expr, later) {
                todo.push(self, Task::LastOperand(expr));
            } else {
                todo.push(self, Task::Operand(expr));
            }
        }
    }

    /// Evaluates these in order, as values that later ones can't change.
    pub(super) fn field_operands(&mut self, todo: &mut Tasks<'a>, fields: &[(u32, Expr)])
        requires known { IsReady self.old × All (HasField self.old) fields.now }
        requires todo { OwesValues (length fields.now) self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        for index in (0..fields.len()).rev() {
            todo.push(self, Task::Operand(fields[index].1));
        }
    }

    /// Whether nothing runs between an operand and its use. Only a short list is searched.
    pub(crate) fn is_used_in_place(&self, expr: Expr, later: &[Expr]) -> bool
        requires known {
            IsReady self.now × HasExpr self.now expr × All (HasExpr self.now) later.now
        }
    {
        if later.len() > MOST_IN_PLACE {
            return false;
        }
        for &other in later {
            if !self.is_plain(other) {
                return false;
            }
        }
        later.is_empty() || self.is_plain(expr)
    }

    /// Whether an operator's operand is a reference to a number, which stays borrowed until the operator runs.
    pub(crate) fn is_lent(&self, operand: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now operand }
    {
        matches!(self.tree.kind(operand), ExprKind::Deref(_))
            && self.tree.written(operand) != operand
    }

    pub(super) fn is_plain(&self, expr: Expr) -> bool
        requires known { HasExpr self.now expr }
    {
        matches!(
            self.tree.kind(expr),
            ExprKind::Constant(_) | ExprKind::Variable(_)
        )
    }
}
