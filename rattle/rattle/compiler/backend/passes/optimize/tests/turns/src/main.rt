// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Polymorphic recursion that passes its arguments on in another order gets few turns too.


use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::GenericArg::Known;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Operand,
    PackedFunction, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

fn main() {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Term(0), 1));
    terms.push(&Term::FixedArray(Ty::Term(1), 2));
    let turns = [
        [Known(1), Known(2), Known(3)],
        [Known(2), Known(4), Known(0)],
    ];
    let grow = function("grow", 3, &terms, &turns);

    let mut terms = TermBuf::new();
    for ty in [Ty::Int(IntTy::U8), Ty::Bool, Ty::Unit] {
        terms.push(&Term::Type(ty));
    }
    let start = function("main", 0, &terms, &[[Known(0), Known(1), Known(2)]]);

    let crates = vec![Bodies::new(vec![grow, start], Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (crate_id, pool) = (ItemId::root("app"), Pool::new(1));
    let optimized = optimize(crate_id, &crates[0], &library, Budget::large(), &pool);
    let is_few = optimized.functions().len() < 64;
    println!("fewer than 64 instances: {is_few}");
}

/// It calls `grow` with each list of arguments, and is never inlined.
fn function(
    name: &str,
    parameter_count: u32,
    terms: &TermBuf,
    calls: &[[GenericArg; 3]],
) -> Defined {
    let (crate_id, mut body) = (ItemId::root("app"), BodyBuf::new());
    for arguments in calls {
        let callee = FunctionRef::Function(crate_id.child("grow"), List::new(arguments));
        body.push(&Statement::Call(0, callee, List::empty()));
    }
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count,
            terms: terms.as_list(),
        },
        parameters: List::empty(),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: crate_id.child(name),
        name: Name::new(name),
        header: None,
        source: Some(Source::new(packed, Hint::NEVER)),
    }
}
