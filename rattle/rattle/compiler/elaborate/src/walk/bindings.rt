// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declaring a pattern's variables, and patterns that are only a variable.

ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasPattern, HasVariable, IsReady, Keeps, scope_count
};

use crate::draft::ScopeId;
use crate::place::Place;
use crate::walk::Walk;
use typeck::{Pattern, PatternKind, Variable};

impl Walk<'_> {
    pub(crate) fn declare_bindings(&mut self, scope: ScopeId, pattern: Pattern)
        requires scope { scope < scope_count self.old }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        if let PatternKind::Binding(variable, _, None) = self.tree.pattern_kind(pattern) {
            return self.declare_variable(scope, variable);
        }
        for &(variable, _) in self.bindings(pattern).as_slice() {
            self.declare_variable(scope, variable);
        }
    }

    fn declare_variable(&mut self, scope: ScopeId, variable: Variable)
        requires scope { scope < scope_count self.old }
        requires known { IsReady self.old × HasVariable self.old variable }
        ensures { Keeps self.old self.new }
    {
        let (local, ty) = self.local_for(variable);
        let place = self.open.draft.declare(scope, local, ty);
        self.set_variable(variable, place);
    }

    pub(crate) fn release_bindings_later(&mut self, scope: ScopeId, pattern: Pattern)
        requires scope { scope < scope_count self.old }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        if let PatternKind::Binding(variable, _, None) = self.tree.pattern_kind(pattern) {
            let place = self.variable(variable);
            return self.release_later(scope, place);
        }
        for &(variable, _) in self.bindings(pattern).as_slice() {
            let place = self.variable(variable);
            self.release_later(scope, place);
        }
    }

    /// Whether it is `_` or a variable, and so has no test and no part.
    pub(crate) fn takes_any_value(&self, pattern: Pattern) -> bool
        requires known { HasPattern self.now pattern }
    {
        matches!(
            self.tree.pattern_kind(pattern),
            PatternKind::Wild | PatternKind::Binding(_, _, None)
        )
    }

    /// For a pattern with no parts.
    pub(crate) fn bind_whole(&mut self, pattern: Pattern, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        self.ascribe(pattern, place);
        if let PatternKind::Binding(variable, mode, _) = self.tree.pattern_kind(pattern) {
            self.bind_variable(self.tree.pattern_span(pattern), variable, mode, place);
        }
    }
}
