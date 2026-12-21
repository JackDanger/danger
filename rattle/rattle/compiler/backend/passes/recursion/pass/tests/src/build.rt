// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shorthand for writing functions.

use base::ItemId;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Local,
    Mode, Operand, PackedFunction, Rvalue, Statement, Ty,
};

pub const LONG: Ty = Ty::Int(IntTy::U64);

pub fn itself() -> ItemId {
    ItemId::from_bits(7)
}

pub fn function(
    generic_count: u32,
    parameters: &[Ty],
    returned: Ty,
    variables: &[Ty],
    body: &Code,
) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: generic_count,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: returned,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.out.as_body(),
    })
}

#[derive(Drop)]
pub struct Code {
    pub out: BodyBuf,
}

impl Code {
    pub fn new() -> Code {
        Code {
            out: BodyBuf::new(),
        }
    }

    pub fn then(mut self, statement: &Statement<'_>) -> Code {
        self.out.push(statement);
        self
    }

    pub fn set(self, target: Local, source: Operand) -> Code {
        self.then(&Statement::Assign(target, Rvalue::Operand(source)))
    }

    pub fn binary(self, target: Local, operator: BinaryOp, left: Operand, right: Operand) -> Code {
        self.then(&Statement::Assign(target, Rvalue::Binary(operator, LONG, left, right)))
    }

    pub fn less_one(self, target: Local, source: Local) -> Code {
        let one = Operand::Constant(LONG, 1);
        self.binary(
            target,
            BinaryOp::Sub(Mode::Strict),
            Operand::Copy(source),
            one,
        )
    }

    pub fn is_zero(self, target: Local, source: Local) -> Code {
        self.binary(
            target,
            BinaryOp::Eq,
            Operand::Copy(source),
            Operand::Constant(LONG, 0),
        )
    }

    pub fn branch(self, test: Local, on_true: Code, on_false: Code) -> Code {
        let (on_true, on_false) = (on_true.out, on_false.out);
        self.then(&Statement::Cond(Operand::Copy(test), on_true.as_body(), on_false.as_body()))
    }

    /// Returns the value if local 0 is zero.
    pub fn base_case(self, test: Local, value: Operand) -> Code {
        self.is_zero(test, 0)
            .branch(test, Code::new().give(value), Code::new())
    }

    pub fn block(self, inner: Code) -> Code {
        self.then(&Statement::Block(inner.out.as_body()))
    }

    pub fn exit(self, depth: u32) -> Code {
        self.then(&Statement::Exit(depth))
    }

    pub fn give(self, value: Operand) -> Code {
        self.then(&Statement::Return(value))
    }

    pub fn recur(self, target: Local, generics: &[GenericArg], arguments: &[Operand]) -> Code {
        let callee = FunctionRef::Function(itself(), List::new(generics));
        self.then(&Statement::Call(target, callee, List::new(arguments)))
    }
}
