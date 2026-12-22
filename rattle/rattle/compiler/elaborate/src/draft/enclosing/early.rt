// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a variable's `dyn` before its call, if something that the call's scope can't hold needs the type.
//!
//! An immutable variable keeps its value, so the call then copies the pointer that the earlier one gave.

ghost {
  from Rattle.elaborate.specs.Internal.Drafting use
    CanInsert, Declares, Edits, Has, HasOp, IsPosition, IsSimple
};
ghost { from RattleLemmas.Options use IfSome };

use super::declares;
use crate::draft::{Declared, Draft};
use crate::op::{Callee, Name, Op, Rvalue, Value};
use crate::place::{Origin, Place, Step};
use crate::walk::unnamed;
use base::Span;
use typeck::Opening;
use types::Ty;

type Entry = (Op, Span, Name);

impl Draft {
    /// This comes before `enclose_openings`. The places that it adds aren't in `openings`.
    pub fn open_early(&mut self, openings: &[(Opening, Vec<bool>)])
        ensures { Edits self.old self.new }
    {
        for (opening, needs) in openings {
            self.leave_outermost(needs, opening.call);
            if let Some(name) = opening.variable {
                self.open_before_calls(opening.object, name, needs);
            }
        }
    }

    fn open_before_calls(&mut self, object: Ty, name: Span, needs: &[bool])
        ensures { Edits self.old self.new }
    {
        // Statements are added only before the present one, so this counts those that are left.
        let (mut left, mut latest) = (self.ops.len(), None);
        while left > 0 {
            let position = self.ops.len() - left;
            if self.opens(position, object)
                && !matches!(latest, Some(earlier) if self.follows(earlier, position))
            {
                latest = self.open_before(position, name, needs).or(Some(position));
            }
            left -= 1;
        }
    }

    /// It gives the position of the new call. The variable has to have its value by then.
    fn open_before(&mut self, call: usize, name: Span, needs: &[bool]) -> Option<usize>
        requires { IsPosition self.old call }
        ensures { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
    {
        let start = self.first_need(self.scope_left_out(call, needs)?, call, needs);
        let variable = self.pointer_to(self.opened_place(call)?, name)?;
        if !self.is_in_scope(variable, start) || self.is_written(variable, start, call) {
            return None;
        }
        let (copies, declared) = self.copy_opening(call)?;
        Some(self.insert_scope(start, &copies, declared, name))
    }

    /// The outermost scope with a variable that needs the opening, and that is used before the call, or
    /// in a statement around the call whose end can be reached without it.
    fn scope_left_out(&self, call: usize, needs: &[bool]) -> Option<usize> {
        for &scope in &self.open_at(call) {
            let variables = self.declared_at(scope, needs);
            if !variables.is_empty() && self.is_left_out(&variables, scope, call) {
                return Some(scope);
            }
        }
        None
    }

    fn is_left_out(&self, variables: &[Declared], scope: usize, call: usize) -> bool {
        let end = match self.barrier(scope, call) {
            Some(outer) => self.extent(outer, outer),
            None => call,
        };
        for variable in variables {
            if self.is_used_in(variable.place, scope, end) {
                return true;
            }
        }
        false
    }

    /// The last position from which a scope can hold each use of the type in `scope`.
    fn first_need(&self, scope: usize, call: usize, needs: &[bool]) -> usize
        requires { IsPosition self.now call }
        ensures { result ≤ self.now.ops }
    {
        let mut first = scope.min(call);
        while first < call && !self.uses_any(first, needs, &[]) {
            first += 1;
        }
        self.barrier(scope, first).unwrap_or(first)
    }

    /// The outermost statement inside `scope` whose end a scope from `position` can't cross.
    fn barrier(&self, scope: usize, position: usize) -> Option<usize>
        ensures { IfSome result (IsPosition self.now) }
    {
        for &outer in &self.open_at(position) {
            match self.op(outer)?.0 {
                _ if outer <= scope => {}
                Op::Scope(_) => {}
                Op::Block if !self.is_left_before(outer, position) => {}
                _ => return Some(outer),
            }
        }
        None
    }

    /// The immutable variable of this name, if only pointers lead from it to the place. In a guard, the
    /// name stands for a part of what is matched.
    fn pointer_to(&self, place: Place, name: Span) -> Option<Place>
        requires { Has self.now place }
    {
        let mut current = place;
        loop {
            match self.places.origin(current) {
                Origin::Inside(parent, Step::Deref) => current = parent,
                Origin::Variable(local) if local.name == name && !local.is_mutable => {
                    return Some(current);
                }
                _ => return None,
            }
        }
    }

    fn is_in_scope(&self, variable: Place, position: usize) -> bool {
        for &outer in &self.open_at(position) {
            if let Some((Op::Scope(scope), _, _)) = self.op(outer)
                && declares(self.variables_of(scope), variable)
            {
                return true;
            }
        }
        declares(&self.parameters, variable)
            || declares(self.variables_of(self.outermost_scope()), variable)
    }

    /// The call and then the statements before it that make its operand, with new temporaries.
    fn copy_opening(&mut self, call: usize) -> Option<(Vec<Entry>, Vec<Declared>)>
        ensures edits { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
        ensures has {
            IfSome result (λ it. CanInsert self.new it.0 × Declares self.new it.1)
        }
    {
        let (Op::Call(pointer, ..), span, _) = self.op(call)? else {
            return None;
        };
        let (mut position, mut target) = (call, self.add_twin(pointer, span));
        let (mut copies, mut declared) = (Vec::new(), Vec::new());
        loop {
            let (copy, source) = self.copy_into(target.place, position)?;
            self.add_copy(&mut copies, copy);
            declared.push(target);
            let Some(next) = source else {
                return Some((copies, declared));
            };
            target = next;
            position = position.checked_sub(1)?;
        }
    }

    fn add_copy(&self, copies: &mut Vec<Entry>, copy: Entry)
        requires { CanInsert self.now copies.old × HasOp self.now copy.0 × IsSimple copy.0 }
        ensures { CanInsert self.now copies.new }
    {
        copies.push(copy);
    }

    /// With the new temporary that the copy reads, if the statement reads one.
    fn copy_into(&mut self, target: Place, position: usize) -> Option<(Entry, Option<Declared>)>
        requires { Has self.old target }
        ensures edits { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
        ensures has {
            IfSome result λ it.
              HasOp self.new it.0.0 × IsSimple it.0.0 × IfSome it.1 (λ x. Has self.new x.place)
        }
    {
        let (op, span, name) = self.op(position)?;
        let Value::Move(temporary) = self.source_at(position)? else {
            return Some(((self.copy_of_first(op, target)?, span, name), None));
        };
        let source = self.add_twin(temporary, span);
        let copy = self.copy_of_later(op, target, source.place)?;
        Some(((copy, span, name), Some(source)))
    }

    /// It reads the variable.
    fn copy_of_first(&self, op: Op, target: Place) -> Option<Op>
        requires { HasOp self.now op × Has self.now target }
        ensures { IfSome result (λ it. HasOp self.now it × IsSimple it) }
    {
        match op {
            Op::Call(_, Callee::Item(id, types), operands) => Some(Op::Call(
                target,
                Callee::Item(id, types),
                operands,
            )),
            Op::Assign(_, Rvalue::Value(Value::Copy(place))) => Some(Op::Assign(
                target,
                Rvalue::Value(Value::Copy(place)),
            )),
            Op::Assign(_, Rvalue::Borrow(access, place)) => Some(Op::Assign(
                target,
                Rvalue::Borrow(access, place),
            )),
            Op::Assign(_, Rvalue::Reborrow(access, place)) => Some(Op::Assign(
                target,
                Rvalue::Reborrow(access, place),
            )),
            _ => None,
        }
    }

    fn copy_of_later(&mut self, op: Op, target: Place, source: Place) -> Option<Op>
        requires { HasOp self.old op × Has self.old target × Has self.old source }
        ensures edits { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
        ensures has { IfSome result (λ it. HasOp self.new it × IsSimple it) }
    {
        match op {
            Op::Call(_, Callee::Item(id, types), operands) => {
                let operands = self.with_first(operands, source);
                Some(Op::Call(target, Callee::Item(id, types), operands))
            }
            Op::Assign(_, Rvalue::Value(_)) => Some(Op::Assign(
                target,
                Rvalue::Value(Value::Move(source)),
            )),
            _ => None,
        }
    }

    /// A temporary of the same type, which no scope declares yet.
    fn add_twin(&mut self, place: Place, span: Span) -> Declared
        requires { Has self.old place }
        ensures edits { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
        ensures has { Has self.new result.place }
    {
        let local = unnamed(span);
        let twin = self.places.add_variable(local, self.places.ty(place));
        Declared { place: twin, local }
    }

    /// The statements come last first. It gives the position of that one.
    fn insert_scope(
        &mut self,
        start: usize,
        copies: &[Entry],
        declared: Vec<Declared>,
        whole: Span,
    ) -> usize
        requires {
            (start ≤ self.old.ops)
            × CanInsert self.old copies.now
            × Declares self.old declared
        }
        ensures { Edits self.old self.new × (self.old.ops ≤ self.new.ops) }
    {
        let later = self.ops.len() - start;
        for &(op, span, name) in copies {
            self.insert_plain(start, op, span, name);
            self.mark_uses(op);
        }
        let end = self.ops.len() - later;
        self.add_scope(start, end, declared, whole);
        end
    }
}
