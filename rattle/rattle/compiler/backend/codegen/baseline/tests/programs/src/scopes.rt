// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a table with `with_witness`.

use crate::generator::Generator;
use crate::program::Fixed;
use crate::types::Type;
use mir::Operand::{Constant, Copy};
use mir::{List, Operand, Rvalue, Statement, Term, TermBuf, Ty};
use std::mem::replace;

/// Only the baseline compiles a scope, so only the seeds from here to `FIRST_O3_SEED` have any.
pub const FIRST_SCOPE_SEED: u64 = 900_000;

impl Generator {
    /// A scope numbers its terms and locals on from those outside. So nothing after it may add either.
    pub fn last_scope(&mut self, depth: u32) {
        if !self.has_scopes || depth == 0 || self.random.one_in(3) {
            return;
        }
        self.ty(self.result);
        let may_label = replace(&mut self.may_label, false);

        self.open();
        self.show_every_local();
        let afterwards = self.close();

        let turns = Constant(Ty::Usize, 1 + self.random.below(2) as u64);
        let loops = self.random.one_in(2);
        if loops {
            self.open_loop(turns);
        }

        let ty = self.any_type();
        let (value, mir_ty, witness) = (self.value(ty), self.ty(ty), self.witness(ty));
        let table = self.compute(Ty::NonNull, Rvalue::TablePointer(witness));
        let pointer = self.open_storage();
        self.store(Copy(pointer), mir_ty, value);

        self.open();
        let kept = self.load(Copy(pointer), mir_ty);
        self.show(kept, ty);
        let check = self.close();

        self.scope(table, Copy(pointer), depth);
        self.push(Statement::Block(check.as_body()));
        self.close_storage(pointer, mir_ty);

        if loops {
            self.close_loop();
        }
        self.push(Statement::Block(afterwards.as_body()));
        self.may_label = may_label;
    }

    /// The pointer is to a value of the table's type.
    fn scope(&mut self, table: Operand, pointer: Operand, depth: u32) {
        let (generic_count, locals) = (self.generic_count, self.locals.len());
        let known = (
            self.open_types.len(),
            self.type_terms.len(),
            self.witness_terms.len(),
        );
        let outside = replace(&mut self.terms, TermBuf::new());
        let witness = generic_count + outside.as_list().len() as u32;
        self.generic_count = witness + 1;

        // Like any parameter, the hidden type is followed by its witness.
        let term = self.add_term(Term::Part(witness, 0));
        self.add_term(Term::Apply(witness, List::new(&[])));
        let hidden = self.intern(Type::Parameter(term));
        self.open_types.push(hidden);

        let was_in_scope = replace(&mut self.is_in_scope, true);
        self.open();
        let value = self.load(pointer, Ty::Term(term));
        self.keep(value, hidden);
        self.statements(6, 2);
        self.show_every_local();

        let (returns, result) = (self.random.one_in(4), self.value(self.result));
        self.last_scope(depth - 1);
        if returns {
            self.push(Statement::Return(result));
        }
        let body = self.close();
        self.is_in_scope = was_in_scope;

        let (terms, variables) = (
            replace(&mut self.terms, outside),
            self.locals[locals..].to_vec(),
        );
        self.generic_count = generic_count;
        self.locals.truncate(locals);
        self.open_types.truncate(known.0);
        self.type_terms.truncate(known.1);
        self.witness_terms.truncate(known.2);

        self.push(Statement::WithWitness(
            table,
            Fixed::Sample.id(),
            terms.as_list(),
            List::new(&variables),
            body.as_body(),
        ));
    }
}
