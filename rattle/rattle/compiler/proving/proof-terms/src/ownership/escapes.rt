// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loan that reaches the caller on only some paths. There its key never ends, and types lose it.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Statement;
use crate::handles::steps::Rule;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    pub(crate) fn leave_to_caller(&mut self, key: Expr<'a>) -> Result<(), Unsupported> {
        // What is lent can't be lengthened, so it gives its last values while the key is still there.
        for it in &self.state.variables.clone() {
            let whole = self.function.places().of(it.variable);
            if self.mentions(&it.ty, key) && self.may_be_lent(whole) {
                if self.is_discarded_next(it.variable) {
                    self.restore_inside(whole, None)?;
                    self.give_up_variable(it.variable)?;
                } else if self.is_in_local(it.variable) {
                    return self.unsupported(
                        "a reference that is lent while its own loan reaches the caller",
                    );
                }
            }
        }

        let (x, mut variables, mut lengthened) = (
            self.exprs,
            self.state.variables.clone(),
            Vec::new(),
        );
        for it in &mut variables {
            let whole = self.function.places().of(it.variable);
            let mut is_whole = !self.may_be_lent(whole);
            for part in &self.state.maybe_moved {
                is_whole = is_whole && (*part == whole || !self.contains(whole, *part));
            }
            if it.has_value
                && is_whole
                && let Some(longer) = self.without_key(&it.ty, key)
            {
                self.row(&longer).is_lengthened = true;
                it.ty = longer;
                lengthened.push(self.local(it.variable));
            }
        }
        self.state.variables = variables;
        self.walk.left_to_caller.push(key);
        self.state.alive.retain(|it| *it != key);
        self.step("leave_to_caller", &[key, x.list(&lengthened)]);

        let forever = self.key(None);
        for loan in &mut self.state.loans {
            if loan.key == key {
                loan.key = forever;
            }
        }
        Ok(())
    }

    pub(crate) fn is_discarded_next(&self, variable: crate::handles::Variable<'a>) -> bool {
        for step in self.derivation.steps().iter().skip(self.walk.step_count) {
            match *step.rule() {
                Rule::Discard(other) if other == variable => return true,
                Rule::Discard(_)
                | Rule::KeepPastScope(_)
                | Rule::RestoreInvariant(_)
                | Rule::GiveToCaller(_)
                | Rule::Shorten(..)
                | Rule::EndLifetime(_) => {}
                _ => break,
            }
        }
        false
    }

    /// There is none if the type lacks the key, or has it where it can't lose it.
    fn without_key(&mut self, ty: &Type<'a>, key: Expr<'a>) -> Option<Type<'a>> {
        if !self.mentions(ty, key) {
            return None;
        }

        let (general, mut changed) = (self.row(ty).general.clone(), Vec::new());
        let positions = self.elastic_lifetimes(&general);
        for (region, (_, is_elastic)) in self.lifetimes_in(ty).iter().zip(positions.iter()) {
            let mut keys = self.keys_in(*region);
            if keys.contains(&key) {
                if !*is_elastic {
                    return None;
                }
                keys.retain(|it| *it != key);
                changed.push((*region, self.exprs.list(&keys)));
            }
        }
        Some(self.with_lifetimes(ty, &changed))
    }

    /// A variable that had to keep the key can be dropped, but can give no value that has a lifetime.
    pub(crate) fn check_lengthened(
        &self,
        statement: Statement<'a>,
        rule: &Rule<'a>,
    ) -> Result<(), Unsupported> {
        if self.walk.left_to_caller.is_empty() || gives_no_lifetime(rule) {
            return Ok(());
        }
        let set = match &statement {
            Statement::Assign(it, _) => Some(it.get()),
            Statement::Call(it, ..) => Some(it.get()),
            Statement::Write(..) | Statement::Replace(..) | Statement::Return(_) => None,
            _ => return Ok(()),
        };

        let mentioned = self.function.mentioned_in(self.walk.point);
        for it in &self.state.variables {
            if !it.has_value
                || set == Some(it.variable.get())
                || !mentioned.contains(&it.variable.get())
            {
                continue;
            }
            for key in &self.walk.left_to_caller {
                if !self.state.alive.contains(key) && self.mentions(&it.ty, *key) {
                    return self.unsupported(
                        "a loan that reaches the caller on only some paths, in a value that is lent or hides its fields; borrow inside the branch that returns",
                    );
                }
            }
        }
        Ok(())
    }
}

fn gives_no_lifetime(rule: &Rule<'_>) -> bool {
    match rule {
        Rule::Read(lifetimes) => lifetimes.is_empty(),
        Rule::Take(lifetimes) => lifetimes.is_empty(),
        _ => false,
    }
}
