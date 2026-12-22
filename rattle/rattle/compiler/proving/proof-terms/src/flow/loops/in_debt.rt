// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop under a lock has to end if the lock has a level, even in a function that needn't.

use crate::Role;
use crate::builder::Builder;
use crate::terms::expr::{Binder, Braces, Expr, Node};

impl<'a> Builder<'a> {
    pub(super) fn has_measure(&mut self, name: &str) -> bool {
        if self.is_total() || !self.holds_a_lock() {
            return self.is_total();
        }

        let given = format!("{}-{name}-measure", self.name);
        let is_given = self.is_declared(&given);
        if !is_given {
            self.resources.lock_tables.missing_measures.push(given);
        }
        is_given
    }

    pub(crate) fn missing_measures_text(&self) -> String {
        let mut text = String::new();
        for name in &self.resources.lock_tables.missing_measures {
            text.push_str("  -- a loop under a lock with a level needs a measure: ");
            text.push_str(&format!("give `{name} {{𝓁}} : {name}-given {{𝓁}}`\n"));
        }
        text
    }

    /// Only a total function has to give one, so any other's is apart from its `given`.
    pub(super) fn given_measure(
        &mut self,
        name: &str,
        fields: &[(Binder<'a>, Expr<'a>)],
    ) -> Expr<'a> {
        let (x, name) = (self.exprs, format!("{name}-measure"));
        if self.is_total() {
            return self.declare_given(&name, fields, x.library("Natural"));
        }
        self.declare_given_apart(&name, fields, x.library("Natural"))
    }

    pub(crate) fn is_declared(&self, name: &String) -> bool {
        matches!(self.written, Some(it) if it.declared.contains(name))
    }

    /// For one that is optional, and so is no field of the function's `given`.
    pub(crate) fn declare_given_apart(
        &mut self,
        name: &str,
        fields: &[(Binder<'a>, Expr<'a>)],
        codomain: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let (universe, record) = (
            x.add(Node::UniverseAboveLevel(0)),
            x.record(Braces::Declared, fields),
        );
        let read = self.declare_plain(name, Role::Given, universe, record);
        self.declare_apart(name, x.arrow(read, codomain))
    }

    /// Declares its type, and gives what the author states.
    pub(super) fn declare_apart(&mut self, name: &str, ty: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let given = self.declare_plain(
            &format!("{name}-given"),
            Role::Given,
            x.add(Node::UniverseOfBody),
            ty,
        );

        let (modules, whole) = (self.modules, format!("{}-{name}", self.name));
        let stated = self.at_generics(x.global(&modules.invariants, &whole));
        self.check_given(&format!("{name}-given-check"), given, stated);
        stated
    }

    /// With no measure, this refutes that the turn had to make one fall.
    pub(super) fn need_not_end(&mut self, name: &str, must_end: Expr<'a>) -> Expr<'a> {
        if !self.takes_locks() {
            return must_end;
        }
        let is_free = self.ask_unowed(name);
        self.exprs.call("only_if_total", &[is_free, must_end])
    }
}
