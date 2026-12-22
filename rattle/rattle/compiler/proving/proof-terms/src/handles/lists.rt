// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a statement names by a range or a number of one of the function's tables.

ghost { from Rattle.body.specs.Ranges use HasArguments, HasCallee, IsInside };
ghost { from Rattle.proof_terms.specs.Internal.Handles use HasArms };
ghost { from Rattle.proof_terms.specs.Internal.Items use KnowsCalleeAt };
ghost { from Rattle.proof_terms.specs.Internal.Subject use body_of, items_seen_by };

use super::{Body, Callee, Function, Operand, Ty, Variable};

#[derive(Clone, Copy)]
pub(crate) struct Operands<'a> {
    of: Function<'a>,
    operands: body::Operands,
    ghost is_listed: { IsInside (body_of of).tables.operands operands.field-0 },
}

impl<'a> Operands<'a> {
    pub(super) fn new(of: Function<'a>, operands: body::Operands) -> Self
        requires { IsInside (body_of of).tables.operands operands.field-0 }
    {
        Operands { of, operands }
    }

    pub(super) fn all(self) -> Vec<Operand<'a>> {
        let mut all = Vec::new();
        for operand in self.of.ranged().operands(self.operands) {
            all.push(Operand::new(self.of, *operand));
        }
        all
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Variables<'a> {
    of: Function<'a>,
    variables: body::Variables,
    ghost is_listed: { IsInside (body_of of).tables.variables variables.field-0 },
}

impl<'a> Variables<'a> {
    pub(super) fn new(of: Function<'a>, variables: body::Variables) -> Self
        requires { IsInside (body_of of).tables.variables variables.field-0 }
    {
        Variables { of, variables }
    }

    pub(super) fn all(self) -> Vec<Variable<'a>> {
        Variable::each(self.of, self.of.ranged().variables(self.variables))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Arguments<'a> {
    of: Function<'a>,
    arguments: body::Arguments,
    callee: body::CalleeId,
    ghost is_listed: { HasArguments (body_of of) arguments },
}

impl<'a> Arguments<'a> {
    pub(super) fn new(of: Function<'a>, arguments: body::Arguments, callee: body::CalleeId) -> Self
        requires { HasArguments (body_of of) arguments }
    {
        Arguments {
            of,
            arguments,
            callee,
        }
    }

    /// The further levels of the function that they are for.
    pub(crate) fn levels(self) -> &'a [types::Level] {
        self.of.levels().of_callee(self.callee)
    }

    pub(super) fn terms(self) -> Vec<Ty<'a>> {
        let mut terms = Ty::each(self.of, self.of.ranged().terms(self.arguments));
        for (index, term) in terms.iter_mut().enumerate() {
            *term = term.at(self.of.levels().term_of_callee(self.callee, index));
        }
        terms
    }
}

#[derive(Clone, Copy)]
pub(crate) struct CalleeId<'a> {
    of: Function<'a>,
    callee: body::CalleeId,
    ghost is_listed: { HasCallee (body_of of) callee },
    ghost is_known: { KnowsCalleeAt (items_seen_by of) (body_of of) callee },
}

impl<'a> CalleeId<'a> {
    pub(super) fn new(of: Function<'a>, callee: body::CalleeId) -> Self
        requires listed { HasCallee (body_of of) callee }
        requires known { KnowsCalleeAt (items_seen_by of) (body_of of) callee }
    {
        CalleeId { of, callee }
    }

    pub(super) fn callee(self) -> Callee<'a> {
        Callee::new(self.of, self.callee, self.of.ranged().callee(self.callee))
    }

    pub(super) fn levels(self) -> &'a [types::Level] {
        self.of.levels().of_callee(self.callee)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Arms<'a> {
    of: Function<'a>,
    arms: body::Arms,
    ghost are_listed: { HasArms (body_of of) arms },
}

impl<'a> Arms<'a> {
    pub(super) fn new(of: Function<'a>, arms: body::Arms) -> Self
        requires { HasArms (body_of of) arms }
    {
        Arms { of, arms }
    }

    pub(super) fn all(self) -> Vec<Arm<'a>> {
        let mut all = Vec::new();
        for arm in self.of.ranged().arms(self.arms) {
            all.push(Arm {
                keys: self.of.ranged().keys(*arm),
                body: Body::new(self.of, arm.body()),
            });
        }
        all
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Arm<'a> {
    keys: &'a [u64],
    body: Body<'a>,
}

impl<'a> Arm<'a> {
    pub(super) fn keys(self) -> &'a [u64] {
        self.keys
    }

    pub(crate) fn body(self) -> Body<'a> {
        self.body
    }
}
