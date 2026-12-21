// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrow of a static that holds a cell reads nothing. It only shows that each function in the static's
//! first value keeps its pointer's contract.

use super::values::Claims;
use crate::builder::Builder;
use crate::handles::Variable;
use crate::ownership::values::Value;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::{Role, Unsupported};
use goals::Declared;

impl<'a> Builder<'a> {
    pub(super) fn borrow_cells(
        &mut self,
        declared: &Declared,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, reference) = (self.exprs, self.at_static(ty));
        let cells = self.import(&self.plan.cells(declared), &[]);
        let mir = self.import(&declared.mir(), &[]);

        let mut claims = Claims::new();
        let code = self.owns_its_code(declared, &reference, &mut claims)?;

        self.begin_callee();
        let (givens, is_valid) = (self.own_givens(), self.all_claims(&claims));
        let meaning = x.call(
            "cells_callee",
            &[givens, cells, is_valid, x.refl(), x.refl(), code],
        );
        self.static_step(mir, meaning, ty, variable);
        let valid = self.ask_claims(&claims);
        self.show_pointer_goals(valid);
        let reader = x.call("cells_reader", &[cells]);
        let (value, _) = self.value_borrowed(declared, &reference, None, reader)?;
        Ok(value)
    }

    /// The arguments of `cells_lends`.
    pub(super) fn lending_cells(
        &mut self,
        declared: &Declared,
        ty: &Type<'a>,
    ) -> Result<Vec<Expr<'a>>, Unsupported> {
        let (x, reference, mut claims) = (self.exprs, self.at_static(ty), Claims::new());
        let cells = self.import(&self.plan.cells(declared), &[]);
        let code = self.owns_its_code(declared, &reference, &mut claims)?;
        let (all, valid) = (self.all_claims(&claims), self.ask_claims(&claims));
        let givens = self.own_givens();
        Ok(vec![givens, cells, all, valid, x.refl(), x.refl(), code])
    }

    /// The logic's `OwnsItsCode`, given the claims.
    fn owns_its_code(
        &mut self,
        declared: &Declared,
        reference: &Type<'a>,
        claims: &mut Claims<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, plan) = (self.exprs, self.plan);
        let mir = self.found(plan.mir_with_cells(declared.id()), Flaw::IllTyped)?;
        let referent = &self.borrowed(reference)?.target;
        let pointers = self.first_pointers(mir, referent);
        if pointers.is_empty() {
            return Ok(x.function(&["valid", "value"], x.unit()));
        }

        let each = self.own_first_code(claims, (declared, mir), &pointers)?;
        let owns = x.call(
            "OwnsItsCode",
            &[self.import(&self.plan.cells(declared), &[])],
        );
        let claim = x.arrow(self.all_claims(claims), owns);
        let proof = x.function(&["valid", "value"], each);
        let suffix = format!("owns_code-{}", self.declaration_count());
        Ok(self.declare_inner(&suffix, Role::Lemma, claim, proof))
    }
}
