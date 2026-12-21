// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short ways to write a body.

use crate::library::id;
use base::Span;
use body::{
    Callee, Coroutine, Declaration, Function, Home, Operand, Place, Rvalue, Site, Statement,
    Variable,
};
use expecting::ExpectInInterner;
use scribe::{Plan, Scribe};
use types::{Access, Generics, Head, IntTy, Interner, Lifetime, Scalar, Ty};

#[derive(Drop)]
pub struct Sketch {
    pub types: Interner,
    pub builder: Scribe,
    locals: Vec<Variable>,
}

pub fn site() -> Site {
    Site::at(Span::new(0, 0))
}

impl Sketch {
    pub fn new(parameter_count: u32) -> Self {
        let mut builder = Scribe::new();
        builder.begin_scope(site());
        Sketch {
            types: Interner::new(parameter_count),
            builder,
            locals: Vec::new(),
        }
    }

    pub fn ty(&mut self, head: Head, children: &[Ty]) -> Ty {
        self.types.intern(head, &[], children)
    }

    pub fn named(&mut self, name: &str, arguments: &[Ty]) -> Ty {
        self.ty(Head::Named(id(name)), arguments)
    }

    pub fn reference(&mut self, access: Access, pointee: Ty) -> Ty {
        self.lending(Head::Reference(access), pointee)
    }

    pub fn slice(&mut self, element: Ty) -> Ty {
        self.lending(Head::Named(id("RefSlice")), element)
    }

    pub fn object(&mut self, bounds: &[Ty]) -> Ty {
        self.types.intern(Head::Dyn, &[Lifetime::Inferred], bounds)
    }

    fn lending(&mut self, head: Head, child: Ty) -> Ty {
        self.types.intern(head, &[Lifetime::Inferred], &[child])
    }

    pub fn unit(&mut self) -> Ty {
        self.ty(Head::Scalar(Scalar::Unit), &[])
    }

    pub fn int(&mut self, int: IntTy) -> Ty {
        self.ty(Head::Scalar(Scalar::Int(int)), &[])
    }

    pub fn declare(&mut self, ty: Ty, home: Home) -> Variable {
        let variable = self.builder.declare(Declaration {
            site: site(),
            ty,
            is_mutable: true,
            is_pinned: false,
            home,
        });
        if home == Home::InLocal {
            self.locals.push(variable);
        }
        variable
    }

    pub fn place(&self, variable: Variable) -> Place {
        self.builder.place_of(variable)
    }

    pub fn push(&mut self, statement: Statement) {
        self.builder.push(site(), statement);
    }

    pub fn assign(&mut self, variable: Variable, value: Rvalue) {
        self.push(Statement::Assign(variable, value));
    }

    pub fn call(&mut self, to: Variable, callee: Callee, operands: &[Operand]) {
        let (callee, operands) = (self.builder.callee(callee), self.builder.operands(operands));
        self.push(Statement::Call(to, callee, operands));
    }

    pub fn call_named(&mut self, to: Variable, name: &str, terms: &[Ty], operands: &[Operand]) {
        let arguments = self.builder.arguments(&[], terms);
        self.call(to, Callee::Function(id(name), arguments), operands);
    }

    /// Ends the outermost scope, which has the locals that aren't parameters.
    pub fn end_body(&mut self, parameter_count: u32) {
        let own = self.locals.get(parameter_count as usize..);
        self.builder
            .end_scope(own.expect("the parameters are declared"));
    }

    pub fn finish(mut self, generics: Generics, parameter_count: u32, returned: Ty) -> Function {
        self.end_body(parameter_count);
        self.finish_ended(generics, parameter_count, returned)
    }

    pub fn finish_ended(self, generics: Generics, parameter_count: u32, returned: Ty) -> Function {
        let Sketch {
            types,
            mut builder,
            ..
        } = self;
        builder.finish(types.finish(), generics, parameter_count, returned)
    }

    /// The body has ended.
    pub fn finish_coroutine(
        self,
        generics: Generics,
        parameter_count: u32,
        returned: Ty,
        plan: Plan,
    ) -> Coroutine {
        let Sketch {
            types,
            mut builder,
            ..
        } = self;
        builder.finish_coroutine(types.finish(), generics, parameter_count, returned, plan)
    }
}
