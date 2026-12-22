// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Writer` for tests, which aborts where a `Writer` takes a proof.

#![targets("x86_64-linux")]

mod paid;

use body::{
    Arguments, Callee, CalleeId, Coroutine, Declaration, Function, Level, Operand, Operands, Place,
    Site, Statement, Step, Types, Variable, Writer,
};
pub use paid::{one_await, one_call};
use types::{Generics, Lifetime, Table, Ty};

#[derive(Drop)]
pub struct Scribe {
    writer: Writer,
}

impl Scribe {
    ghost { from Rattle.body.specs.Writer.Planning use HasItsAwaits };
    ghost { from Rattle.body.specs.Storage use stored };
    ghost { from Rattle.body.specs.Writer.Writing use HasVariable };
    ghost { from RattleLemmas.Quantifiers use All };

    pub fn new() -> Self {
        Scribe {
            writer: Writer::new(),
        }
    }

    pub fn finish(
        &mut self,
        table: Table,
        generics: Generics,
        parameter_count: u32,
        result_ty: Ty,
    ) -> Function
        ensures { HasItsAwaits (stored result.tables) result.body }
    {
        assert!(self.writer.innermost().is_none(), "nothing is open");
        self.writer
            .finish(table, generics, parameter_count, result_ty)
    }

    pub fn finish_coroutine(
        &mut self,
        table: Table,
        generics: Generics,
        parameter_count: u32,
        result_ty: Ty,
        plan: Plan,
    ) -> Coroutine {
        let function = self.finish(table, generics, parameter_count, result_ty);
        assert!(function.parameter_count() <= function.variable_count());
        let Plan {
            frame,
            poll,
            shared,
            is_linear,
        } = plan;
        Coroutine::planned(function, frame, poll, shared, is_linear)
    }

    pub fn declare(&mut self, declaration: Declaration) -> Variable {
        self.writer.declare(declaration)
    }

    pub fn place_of(&self, variable: Variable) -> Place {
        assert!((variable.index() as usize) < self.writer.variable_count());
        self.writer.place_of(variable)
    }

    pub fn step(&mut self, parent: Place, step: Step, ty: Ty) -> Place {
        assert!((parent.index() as usize) < self.writer.place_count());
        self.writer.step(parent, step, ty)
    }

    pub fn flag(&mut self, place: Place) {
        assert!((place.index() as usize) < self.writer.place_count());
        self.writer.flag(place);
    }

    pub fn require_move(&mut self, place: Place) {
        self.writer.require_move(place);
    }

    pub fn operands(&mut self, operands: &[Operand]) -> Operands {
        self.writer.operands(operands)
    }

    pub fn types(&mut self, types: &[Ty]) -> Types {
        self.writer.types(types)
    }

    pub fn arguments(&mut self, lifetimes: &[Lifetime], terms: &[Ty]) -> Arguments {
        self.writer.arguments(lifetimes, terms)
    }

    pub fn callee(&mut self, callee: Callee) -> CalleeId {
        self.writer.callee(callee)
    }

    pub fn push(&mut self, site: Site, statement: Statement) {
        match statement {
            Statement::Scope(..)
            | Statement::Branch(..)
            | Statement::Switch(..)
            | Statement::Block(_)
            | Statement::Loop(_)
            | Statement::Await(..) => panic!("it has no body"),
            _ => self.writer.push(site, statement),
        }
    }

    pub fn begin_scope(&mut self, site: Site) {
        self.writer.begin_scope(site);
    }

    pub fn begin_branch(&mut self, site: Site, condition: Operand) {
        self.writer.begin_branch(site, condition);
    }

    /// Also begins the first arm.
    pub fn begin_switch(&mut self, site: Site, place: Place, keys: &[u64]) {
        self.writer.begin_switch(site, place, keys);
    }

    pub fn begin_arm(&mut self, keys: &[u64]) {
        assert!(keys.len() > 0);
        match self.writer.innermost() {
            Some(
                Level::Switch {
                    has_otherwise: false,
                },
            ) => self.writer.begin_arm(keys),
            _ => panic!("a switch is open"),
        }
    }

    pub fn begin_otherwise(&mut self) {
        match self.writer.innermost() {
            Some(
                Level::Branch {
                    has_otherwise: false,
                }
                | Level::Switch {
                    has_otherwise: false,
                },
            ) => self.writer.begin_otherwise(),
            _ => panic!("a branch or a switch is open"),
        }
    }

    pub fn begin_block(&mut self, site: Site) {
        self.writer.begin_block(site);
    }

    pub fn begin_loop(&mut self, site: Site) {
        self.writer.begin_loop(site);
    }

    pub fn begin_await(
        &mut self,
        site: Site,
        destination: Variable,
        future: Variable,
        polled: Variable,
        witness: Ty,
        kept: &[Variable],
    ) {
        self.check_declared(kept);
        assert!(!self.writer.has_ended());
        self.writer
            .begin_await(site, destination, future, polled, witness, kept);
    }

    fn check_declared(&self, variables: &[Variable])
        ensures { All (HasVariable self.now.writer) variables.now }
    {
        for variable in variables {
            assert!((variable.index() as usize) < self.writer.variable_count());
        }
    }

    pub fn begin_cancel(&mut self) {
        assert!(self.writer.innermost().is_none() && !self.writer.has_ended());
        self.writer.begin_cancel();
    }

    pub fn end(&mut self) {
        match self.writer.innermost() {
            None
            | Some(
                Level::Scope
                | Level::Switch {
                    has_otherwise: false,
                },
            ) => panic!("it can end"),
            _ => self.writer.end(),
        }
    }

    pub fn end_scope(&mut self, variables: &[Variable]) {
        match self.writer.innermost() {
            Some(Level::Scope) => self.writer.end_scope(variables),
            _ => panic!("a scope is open"),
        }
    }
}

/// What a coroutine has besides its function.
#[derive(Drop)]
pub struct Plan {
    pub frame: Ty,
    pub poll: Ty,
    pub shared: Vec<(Ty, Vec<Variable>)>,
    pub is_linear: bool,
}
