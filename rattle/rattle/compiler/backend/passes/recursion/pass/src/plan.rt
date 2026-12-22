// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's header, and the choices that need no proof.

use crate::owed::{Join, Operation, Word};
use base::{ItemId, checked};
use mir::{Body, Function, FunctionRef, GenericArg, Local, Preorder, Statement, Ty};
use std::ops::Range;

/// The most variables that are tried as the gatherer.
const MOST_GATHERERS: usize = 3;

#[derive(Drop)]
pub struct Header {
    pub id: ItemId,
    pub generic_count: u32,
    pub parameter_count: u32,
    pub result: Ty,
    pub tys: Vec<Ty>,
    ghost has_parameters: { parameter_count ≤ length tys },
}

impl Header {
    ghost { from Rattle.mir.specs.Items use written_function_of };
    ghost { from Rattle.mir.specs.Meaning use function_ref_of };
    ghost { from Rattle.recursion.specs.Views use Describes };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from native.List use get_elem? as slice_get };
    ghost { use RattleLanguage.Syntax as Syntax };
    ghost { from RattleRecursion.Turning use is_itself };
    ghost { from std.Option use none };

    pub fn of(id: ItemId, function: &Function<'_>) -> Header
        ensures { (result.id ≡ id) × Describes result (written_function_of function.now) }
    {
        let mut tys = Vec::new();
        for ty in function.parameters.clone() {
            tys.push(ty);
        }
        for ty in function.variables.clone() {
            tys.push(ty);
        }
        Header {
            id,
            generic_count: function.generics.parameter_count,
            parameter_count: checked::to_u32(function.parameters.len()),
            result: function.result,
            tys,
        }
    }

    #[total]
    pub fn type_of(&self, local: Local) -> Ty
        requires { local < length self.now.tys }
        ensures { slice_get self.now.tys local ≡ Some result }
    {
        self.tys[local as usize]
    }

    /// For a local that the body names, which may not be declared.
    pub fn declared_type(&self, local: Local) -> Option<Ty>
        ensures { result ≡ slice_get self.now.tys local }
    {
        self.tys.get(local as usize).copied()
    }

    pub fn variables(&self) -> Range<Local>
        ensures start { result.start ≡ self.now.parameter_count }
        ensures end { result.end ≡ length self.now.tys }
    {
        self.parameter_count..checked::to_u32(self.tys.len())
    }

    /// Itself, with the same generic arguments.
    pub fn is_itself(&self, callee: &FunctionRef<'_>) -> bool
        ensures {
            IsTrue result
            → (f : Syntax.Function) → Describes self.now f
            → is_itself none self.now.id f (function_ref_of callee.now) ≡ true
        }
    {
        let FunctionRef::Function(id, arguments) = callee else {
            return false;
        };
        if *id != self.id || arguments.len() != self.generic_count as usize {
            return false;
        }
        let mut expected: u32 = 0;
        for argument in arguments.clone() {
            if argument != GenericArg::Known(expected) {
                return false;
            }
            expected += 1;
        }
        true
    }
}

pub fn calls_itself(header: &Header, body: Body<'_>) -> bool {
    let mut destinations = Vec::new();
    add_destinations(header, body, &mut destinations);
    !destinations.is_empty()
}

/// Each operation, with a variable that holds only the result of a call, or that is never used.
pub fn joins(header: &Header, body: Body<'_>) -> Vec<Join> {
    let mut joins = Vec::new();
    let Some(word) = Word::of(header.result) else {
        return joins;
    };
    for gatherer in gatherers(header, body) {
        for operation in [Operation::Sum, Operation::Product, Operation::ExclusiveOr] {
            joins.push(Join {
                operation,
                word,
                gatherer,
            });
        }
    }
    joins
}

fn gatherers(header: &Header, body: Body<'_>) -> Vec<Local> {
    let mut found = Vec::new();
    add_destinations(header, body, &mut found);
    found.reverse();
    found.truncate(MOST_GATHERERS - 1);
    if let Some(last) = header.variables().last() {
        found.push(last);
    }
    found
}

/// Where the function's calls of itself put their results.
fn add_destinations(header: &Header, body: Body<'_>, found: &mut Vec<Local>) {
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::Call(destination, callee, _) => {
                if header.is_itself(callee) {
                    found.push(*destination);
                }
            }
            Statement::WithStorage(..) | Statement::WithWitness(..) => {}
            _ => walk.enter(statement, ()),
        }
    }
}
