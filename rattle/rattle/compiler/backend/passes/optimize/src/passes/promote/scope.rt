// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The promoted pointers whose storage has begun and not ended.

ghost { from Rattle.mir_optimizer.specs.Promote.Checking use entered, has, left_if, outer_of };
ghost { from Rattle.mir_optimizer.specs.Promote.Marking use Marks, mark_of, pointers_of };
ghost { from Rattle.mir_optimizer.specs.Promote.Plans use HasLocal, root_in };

use super::plan::Plan;
use crate::table::Table;
use mir::Local;
use stack::Stack;
use std::marker::Model;

/// A contract sees a list, with the innermost first.
#[derive(Drop)]
pub struct Scope {
    /// Each pointer, with the mark that it had before.
    begun: Stack<(Local, bool)>,
    /// Whether a pointer is in scope. It ends after the greatest that has been.
    marks: Table<bool>,
    ghost invariant: { Marks begun marks },
}

impl Model for Scope {
    ghost Value = { List ℕ };

    ghost Scope = {
        λ begun marks. pointers_of begun
    };
}

impl Scope {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        Scope {
            begun: Stack::new(),
            marks: Table::new(),
        }
    }

    #[inline]
    pub fn has(&self, pointer: Local) -> bool
        ensures { result ≡ has pointer self.now }
    {
        let Some(mark) = self.marks.try_get(pointer) else {
            return false;
        };
        mark
    }

    fn enter(&mut self, pointer: Local)
        ensures { self.new ≡ pointer ∷ self.old }
    {
        reach(&mut self.marks, pointer);
        self.begun.push((pointer, self.marks.item(pointer)));
        self.marks.put(pointer, true);
    }

    fn leave(&mut self)
        ensures { self.new ≡ outer_of self.old }
    {
        let Some((pointer, mark)) = self.begun.pop() else {
            return;
        };
        self.marks.put(pointer, mark);
    }
}

fn reach(marks: &mut Table<bool>, pointer: Local)
    ensures reaches { pointer < length marks.new }
    ensures same { (other : ℕ) → mark_of marks.new other ≡ mark_of marks.old other }
{
    while marks.len() <= pointer {
        marks.push(false);
    }
}

/// Gives whether the pointer is promoted, and so entered.
pub fn enter(plan: &Plan, pointer: Local, scope: &mut Scope) -> bool
    requires { HasLocal plan.now pointer }
    ensures enters { scope.new ≡ entered (root_in plan.now pointer) pointer scope.old }
    ensures undone { left_if result scope.new ≡ scope.old }
{
    let Some(_) = plan.root(pointer) else {
        return false;
    };
    scope.enter(pointer);
    true
}

#[inline]
pub fn leave_if(has_entered: bool, scope: &mut Scope)
    ensures { scope.new ≡ left_if has_entered scope.old }
{
    if has_entered {
        scope.leave();
    }
}
