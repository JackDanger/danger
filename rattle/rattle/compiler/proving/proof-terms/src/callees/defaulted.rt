// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers and `dyn`s that always have the default contract: those in a field, and those in a
//! callee's signature that it isn't generic over, as in a trait's method or a closure.
//!
//! A function gives one contract to every mention of a type. So it has no choice for such a type, and has
//! no generated proof if its own caller does.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::Statement;
use crate::items::Callable;
use crate::terms::instances::Type;
use crate::walks::Preorder;
use types::{DataRef, Head, HeadRef, LangItem, TypeRef};

const PICKED_BY_CALLER: &str =
    "a function pointer or a `dyn` with the default contract, when a parameter of the same type may have any; mark the parameter's `Unconditional`";

/// Each function pointer and `dyn` that a type spells out.
fn code_in<'a>(ty: TypeRef<'a>) -> Vec<TypeRef<'a>> {
    let (mut walk, mut found) = (ty.parts(), Vec::new());
    while let Some(part) = walk.next() {
        if matches!(part.head(), Head::Function { .. } | Head::Dyn) {
            found.push(part);
        }
    }
    found
}

impl<'a> Builder<'a> {
    pub(crate) fn check_field_contracts(
        &mut self,
        data: DataRef<'a>,
        whole: &Type<'a>,
    ) -> Result<(), Unsupported> {
        let found = self.defaulted_fields(data, whole);
        self.check_defaulted(&found)
    }

    /// The function's own bounds are stated at its own contracts.
    pub(crate) fn check_callee_contracts(
        &mut self,
        called: &Called<'a>,
    ) -> Result<(), Unsupported> {
        if called.bound.is_some() {
            return Ok(());
        }
        let found = self.defaulted_by(called)?;
        self.check_defaulted(&found)
    }

    fn has_default_bounds(&self, object: &Type<'a>) -> bool {
        let is_unconditional = self.lists_unconditional(object);
        for bound in &object.parts {
            if !self.has_default_members(bound, is_unconditional) {
                return false;
            }
        }
        true
    }

    fn check_defaulted(&self, all: &[Type<'a>]) -> Result<(), Unsupported> {
        for code in all {
            let is_default = if code.head == Head::Dyn {
                self.has_default_bounds(code)
            } else {
                self.has_default_contract(code)
            };
            if !is_default {
                return self.unsupported(PICKED_BY_CALLER);
            }
        }
        Ok(())
    }

    /// The pointers and the bounds of `dyn`s that the author can't choose a contract for.
    pub(crate) fn defaulted_in_body(&mut self) -> Result<Vec<Type<'a>>, Unsupported> {
        let (table, mut all) = (self.function.table(), Vec::new());
        for ty in table.all() {
            match table.named(ty) {
                HeadRef::Named(data) => {
                    let whole = self.plain_type(ty);
                    all.append(&mut self.defaulted_fields(data, &whole));
                }
                HeadRef::Impl(_) => {
                    let witness = self.plain_type(ty);
                    for method in &self.methods_of(&witness).unwrap_or(Vec::new()) {
                        all.append(&mut self.defaulted_by(method)?);
                    }
                }
                HeadRef::BuiltIn(of) if of.item().lang() == Some(LangItem::Unconditional) => {
                    let witness = self.plain_type(ty);
                    add_pointers(&witness, &mut all);
                }
                _ => {}
            }
        }

        for point in self.function.body().points() {
            if let Statement::Call(_, callee, _) = self.function.statement(point)
                && let Some(called) = self.find_called(callee)?
            {
                all.append(&mut self.defaulted_by(&called)?);
            }
        }

        let mut subjects = Vec::new();
        for code in all {
            if code.head != Head::Dyn {
                subjects.push(code);
            } else if !self.lists_unconditional(&code) {
                subjects.extend_from_slice(&code.parts);
            }
        }
        Ok(subjects)
    }

    fn defaulted_fields(&mut self, data: DataRef<'a>, whole: &Type<'a>) -> Vec<Type<'a>> {
        let mut found = Vec::new();
        for (_, fields) in &self.seen(data).variants() {
            for field in fields {
                for code in code_in(*field) {
                    found.push(self.type_in(code, whole));
                }
            }
        }
        found
    }

    fn defaulted_by(&mut self, called: &Called<'a>) -> Result<Vec<Type<'a>>, Unsupported> {
        let mut found = Vec::new();
        for ty in called.function.declared.ty().children() {
            for code in code_in(ty) {
                if !self.is_generic_over(called.function, code)? {
                    found.push(self.type_of_callee(code, called));
                }
            }
        }
        Ok(found)
    }

    fn is_generic_over(
        &self,
        callee: Callable<'a>,
        code: TypeRef<'a>,
    ) -> Result<bool, Unsupported> {
        let mut terms = self.scope_of(callee)?;
        let own = terms.scope.own();
        let value = self.stated(terms.scope.evaluate(code, &own))?;
        let subjects = if code.head() == Head::Dyn {
            value.arguments().values.clone()
        } else {
            vec![value]
        };
        Ok(subjects.iter().any(|it| terms.scope.slot_for(it).is_some()))
    }
}

fn add_pointers<'a>(ty: &Type<'a>, all: &mut Vec<Type<'a>>) {
    let mut walk = Preorder::of(ty);
    while let Some(part) = walk.next() {
        match part.head {
            Head::Function { .. } => all.push(part.clone()),
            Head::BuiltIn(_) | Head::Reference(_) => walk.enter(&part.parts),
            _ => {}
        }
    }
}
