// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions that a function's proof adds, and their names.

use crate::builder::state::Measure;
use crate::builder::{Builder, Declaration, Resources};
use crate::certificate::known::Entry;
use crate::terms::expr::{Expr, Node};
use crate::{Definition, Role};
use antt::Term;

impl<'a> Builder<'a> {
    pub(crate) fn subject(&self) -> Expr<'a> {
        self.exprs
            .global(&self.modules.subjects, &self.own_name("subject"))
    }

    /// Each function of an `async fn` has its own definition with this suffix.
    pub(crate) fn own_name(&self, suffix: &str) -> String {
        format!("{}-{suffix}", self.planned.name())
    }

    /// For what the author reads or writes, which goes by the `async fn` itself.
    pub(crate) fn written_name(&self, suffix: &str) -> String {
        format!("{}-{suffix}", self.name)
    }

    pub(crate) fn cite(&self, suffix: &str) -> Expr<'a> {
        self.exprs
            .global(&self.modules.needs, &format!("{}-{suffix}", self.name))
    }

    pub(crate) fn declaration_count(&self) -> usize {
        self.tables.repeated.count_unshared(self.declarations.len())
    }

    pub(crate) fn declare(
        &mut self,
        suffix: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        self.declare_as(format!("{}-{suffix}", self.name), role, ty, body)
    }

    pub(crate) fn has_declared(&self, suffix: &str) -> bool {
        let name = format!("{}-{suffix}", self.name);
        for earlier in &self.declarations {
            if earlier.name == name {
                return true;
            }
        }
        false
    }

    pub(crate) fn find_abbreviation(&self, ty: Expr<'a>, body: Expr<'a>) -> Option<Expr<'a>> {
        for earlier in &self.declarations {
            if earlier.role == Role::Abbreviation && earlier.ty == ty && earlier.body == body {
                return Some(self.exprs.global(&self.modules.needs, &earlier.name));
            }
        }
        None
    }

    pub(crate) fn declare_as(
        &mut self,
        name: String,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let global = self.exprs.global(
            if role == Role::Given {
                &self.modules.given
            } else {
                &self.modules.needs
            },
            &name,
        );
        self.declarations.push(Declaration {
            name,
            role,
            ty,
            body,
            is_unread: false,
            is_helper: false,
        });
        global
    }

    /// Something that the crate's functions share, if this one has declared it.
    pub(crate) fn find_shared(&self, name: &str) -> Option<Expr<'a>> {
        self.shared.iter().find(|it| it.name == name)?;
        Some(self.exprs.global(&self.modules.needs, name))
    }

    /// Its name has to decide its type and its body. There is none if they depend on the function. A contract
    /// that is read off a closure's body can't cite it.
    pub(crate) fn declare_shared(
        &mut self,
        name: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (ty, body) = (self.export_shared(ty)?, self.export_shared(body)?);
        Some(self.add_shared(name, role, ty, body))
    }

    pub(crate) fn add_shared(&mut self, name: &str, role: Role, ty: Term, body: Term) -> Expr<'a> {
        self.shared.push(Definition {
            name: String::from(name),
            role,
            ty,
            body,
        });
        self.exprs.global(&self.modules.needs, name)
    }

    /// Something that an author reads. It depends only on the function's generics and ghosts.
    pub(crate) fn declare_plain(
        &mut self,
        suffix: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let body = if self.has_ghosts() {
            self.exprs.function(&["ghosts"], body)
        } else {
            body
        };
        let body = if self.is_generic() {
            self.exprs.lambda(self.exprs.common("generics"), body)
        } else {
            body
        };
        let global = self.declare(suffix, role, self.for_any_generics(ty), body);
        self.at_generics(global)
    }

    /// Something in the logic. It takes the function's entry.
    pub(crate) fn declare_inner(
        &mut self,
        suffix: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let (x, (ty, body)) = (self.exprs, self.over_openings(suffix, ty, body));
        let (ty, body) = if self.takes_locks() {
            (
                x.pi(x.common("tracker"), x.library("Natural"), ty),
                x.function(&["tracker"], body),
            )
        } else {
            (ty, body)
        };
        let (ty, body) = if self.binds_account() {
            let settling = x.call("Settling", &[self.change_subject(), x.the("entry")]);
            (
                x.pi(x.common("settling"), settling, ty),
                x.function(&["settling"], body),
            )
        } else {
            (ty, body)
        };
        let name = self.own_name(&self.suffix_here(suffix));
        self.declare_at_entry(name, role, ty, body);
        self.cite_inner(suffix)
    }

    /// The same, if neither a goal nor a proof by hand looks inside it.
    pub(crate) fn declare_unread(
        &mut self,
        suffix: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let cited = self.declare_inner(suffix, role, ty, body);
        if let Some(it) = self.declarations.last_mut() {
            it.is_unread = !self.keeps_numbers;
        }
        cited
    }

    /// The newest definition is written only if another cites it.
    pub(crate) fn note_helper(&mut self) {
        if let Some(it) = self.declarations.last_mut() {
            it.is_helper = true;
        }
    }

    pub(crate) fn declare_at_entry(
        &mut self,
        name: String,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) {
        let (x, entry) = (self.exprs, self.exprs.common("entry"));
        let ty = x.pi(entry, x.call("Entry", &[self.subject()]), self.in_entry(ty));
        let ty = self.with_builtins(ty);
        self.declare_as(name, role, ty, x.lambda(entry, self.in_entry(body)));
    }

    pub(crate) fn with_builtins(&self, ty: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        self.in_any_setting(x.add(Node::InstancePi(
            x.common("builtins"),
            x.library("HasBuiltins"),
            ty,
        )))
    }

    pub(crate) fn cite_inner(&self, suffix: &str) -> Expr<'a> {
        self.cite_within(&self.openings.around(), suffix)
    }

    pub(crate) fn in_any_setting(&self, ty: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let ty = x.add(Node::InstancePi(x.common("setting"), x.library("Setting"), ty));
        x.add(Node::InstancePi(x.common("resources"), x.library("Resources"), ty))
    }

    pub(crate) fn is_generic(&self) -> bool {
        self.own_parameter_count() > 0 || self.has_implicit_generics()
    }

    pub(crate) fn for_any_generics(&self, ty: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let record = match self.future {
            Some(future) => self.future_generics(future.items),
            None => x.field(self.contract(self.own), "Generics"),
        };
        let ty = if self.has_ghosts() {
            x.pi(x.common("ghosts"), self.own_ghosts_type(), ty)
        } else {
            ty
        };
        if self.is_generic() {
            x.pi(x.common("generics"), record, ty)
        } else {
            ty
        }
    }

    pub(crate) fn at_generics(&self, global: Expr<'a>) -> Expr<'a> {
        let global = if self.is_generic() {
            self.exprs.apply(global, &[self.exprs.the("generics")])
        } else {
            global
        };
        if self.has_ghosts() {
            self.exprs.apply(global, &[self.exprs.the("ghosts")])
        } else {
            global
        }
    }

    pub(crate) fn needs_type(&self) -> Expr<'a> {
        self.at_generics(
            self.exprs
                .global(&self.modules.needs, &format!("{}-needs", self.name)),
        )
    }
}
