// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generator's state, and how it writes locals and statements.

use crate::dense::{Dense, FIRST_DENSE_SEED};
use crate::optimized::FIRST_O3_SEED;
use crate::program::{Fixed, Program};
use crate::random::Random;
use crate::scopes::FIRST_SCOPE_SEED;
use crate::types::{Definition, Type, TypeId};
use base::ItemId;
use mir::{
    Body, BodyBuf, FunctionRef, IntTy, Intrinsic, List, Local, Operand, Place, Rvalue, Statement,
    TermBuf, TermIndex, Ty,
};

pub const WORD: Ty = Ty::Int(IntTy::U64);

/// A function that later ones may call.
#[derive(Drop)]
pub struct Callee {
    pub id: ItemId,
    pub type_count: u32,
    pub parameters: Vec<TypeId>,
    pub result: TypeId,
    /// If it has any, it is a coroutine, and takes a pointer to its tag last.
    pub labels: u32,
}

/// A body that is being written.
#[derive(Drop)]
pub struct Scope {
    body: BodyBuf,
    assigned: usize,
    labels: u32,
}

#[derive(Drop)]
pub struct Generator {
    pub random: Random,
    /// If not, the program needs no table at run time, which narrows down a failure.
    pub is_generic: bool,
    pub is_for_o3: bool,
    pub avoids_declined: bool,
    pub is_dense: bool,
    pub dense: Dense,
    /// This gives values that are too large for registers, often inside each other.
    pub prefers_large: bool,
    /// This gives fields of odd sizes, which share a register with their neighbors.
    pub prefers_bytes: bool,
    /// Whether values go into the checksum, instead of being printed.
    pub is_quiet: bool,
    pub has_scopes: bool,
    /// A scope's own terms have no layout until run time, which rules out some statements.
    pub is_in_scope: bool,
    pub program: Program,
    pub types: Vec<Type>,
    pub definitions: Vec<Definition>,
    pub callees: Vec<Callee>,
    pub static_type: TypeId,
    pub overflow_arguments: usize,
    prints: u64,

    // The item that is being written.
    pub generic_count: u32,
    pub open_types: Vec<TypeId>,
    pub terms: TermBuf,
    pub type_terms: Vec<(TypeId, TermIndex)>,
    pub witness_terms: Vec<(TypeId, TermIndex)>,

    // Its body, if it is a function.
    pub locals: Vec<Ty>,
    pub parameter_count: usize,
    pub result: TypeId,
    /// The locals that any statement may read or assign, starting with the parameters.
    pub assigned: Vec<(Local, TypeId)>,
    pub assigned_at_entry: usize,
    scopes: Vec<Scope>,
    pub exits: u32,
    pub calls_left: u32,
    pub labels: u32,
    pub may_label: bool,
}

impl Generator {
    pub fn new(seed: u64) -> Generator {
        Generator {
            random: Random::new(seed),
            is_generic: (seed % 4 != 0) != (seed >= FIRST_DENSE_SEED),
            is_dense: seed >= FIRST_DENSE_SEED,
            dense: Dense::new(),
            prefers_large: seed >= FIRST_DENSE_SEED && seed % 5 < 2,
            is_for_o3: seed >= FIRST_O3_SEED,
            avoids_declined: seed >= FIRST_O3_SEED && seed % 11 != 0,
            prefers_bytes: seed >= FIRST_O3_SEED && seed % 7 < 2,
            is_quiet: false,
            has_scopes: seed % 4 != 0 && seed >= FIRST_SCOPE_SEED && seed < FIRST_O3_SEED,
            is_in_scope: false,
            program: Program {
                functions: Vec::new(),
                declarations: Vec::new(),
            },
            types: Vec::new(),
            definitions: Vec::new(),
            callees: Vec::new(),
            static_type: 0,
            overflow_arguments: 0,
            prints: 0,
            generic_count: 0,
            open_types: Vec::new(),
            terms: TermBuf::new(),
            type_terms: Vec::new(),
            witness_terms: Vec::new(),
            locals: Vec::new(),
            parameter_count: 0,
            result: 0,
            assigned: Vec::new(),
            assigned_at_entry: 0,
            scopes: Vec::new(),
            exits: 0,
            calls_left: 0,
            labels: 0,
            may_label: false,
        }
    }

    pub fn open(&mut self) {
        let scope = Scope {
            body: BodyBuf::new(),
            assigned: self.assigned.len(),
            labels: self.labels,
        };
        self.scopes.push(scope);
    }

    pub fn close(&mut self) -> BodyBuf {
        let Scope {
            body,
            assigned,
            labels,
        } = self.scopes.pop().expect("a body is open");

        // Only the parameters have values at a label.
        let kept = if labels == self.labels {
            assigned
        } else {
            self.assigned_at_entry
        };
        self.assigned.truncate(kept);
        body
    }

    pub fn push(&mut self, statement: Statement<'_>) {
        let last = self.scopes.len() - 1;
        self.scopes[last].body.push(&statement);
    }

    /// Closes a body, and runs it if the condition holds.
    pub fn close_if(&mut self, condition: Operand) {
        let body = self.close();
        self.push(Statement::Cond(condition, body.as_body(), Body::empty()));
    }

    /// Opens a body in which the returned local points to storage.
    pub fn open_storage(&mut self) -> Local {
        self.open();
        self.local(Ty::NonNull)
    }

    pub fn close_storage(&mut self, pointer: Local, ty: Ty) {
        let body = self.close();
        self.push(Statement::WithStorage(pointer, ty, body.as_body()));
    }

    pub fn local(&mut self, ty: Ty) -> Local {
        self.locals.push(ty);
        self.locals.len() as u32 - 1
    }

    /// Assigns to a new local.
    pub fn compute(&mut self, ty: Ty, rvalue: Rvalue<'_>) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Assign(local, rvalue));
        Operand::Copy(local)
    }

    pub fn call(&mut self, ty: Ty, callee: FunctionRef<'_>, arguments: &[Operand]) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Call(local, callee, List::new(arguments)));
        Operand::Copy(local)
    }

    pub fn intrinsic(&mut self, ty: Ty, intrinsic: Intrinsic<'_>, operands: &[Operand]) -> Operand {
        self.compute(ty, Rvalue::Intrinsic(intrinsic, List::new(operands)))
    }

    pub fn load(&mut self, pointer: Operand, ty: Ty) -> Operand {
        self.compute(
            ty,
            Rvalue::Load(Place {
                pointer,
                ty,
                projections: List::new(&[]),
            }),
        )
    }

    pub fn store(&mut self, pointer: Operand, ty: Ty, value: Operand) {
        self.push(Statement::Store(
            Place {
                pointer,
                ty,
                projections: List::new(&[]),
            },
            value,
        ));
    }

    /// Prints a `u64`, after a number that says which statement printed it.
    pub fn print(&mut self, word: Operand) {
        if let Some(hash) = self.dense.hash {
            return self.add_to_hash(hash, word);
        }
        if self.is_quiet {
            return self.add_to_checksum(word);
        }

        self.prints += 1;
        let site = Operand::Constant(WORD, self.prints);
        self.call(
            Ty::Unit,
            FunctionRef::Function(Fixed::Print.id(), List::new(&[])),
            &[site, word],
        );
    }

    /// One of the locals of this type that have a value.
    pub fn find_local(&mut self, ty: TypeId) -> Option<Local> {
        let mut found = Vec::new();
        for &(local, own) in &self.assigned {
            if own == ty {
                found.push(local);
            }
        }

        if found.is_empty() {
            None
        } else {
            Some(self.random.pick(&found))
        }
    }

    /// Lets later statements use a value, sometimes by assigning it over another.
    pub fn keep(&mut self, value: Operand, ty: TypeId) {
        let value = if self.is_for_o3 && !self.is_dense {
            let mir_ty = self.ty(ty);
            self.maybe_black_box(value, mir_ty)
        } else {
            value
        };
        let local = self.destination(ty);
        self.push(Statement::Assign(local, Rvalue::Operand(value)));
    }

    /// A local that the next statement has to assign.
    pub fn destination(&mut self, ty: TypeId) -> Local {
        if let Some(local) = self.find_local(ty) {
            if self.random.one_in(2) {
                return local;
            }
        }

        let mir_ty = self.ty(ty);
        let local = self.local(mir_ty);
        self.assigned.push((local, ty));
        local
    }
}
