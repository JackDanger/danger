// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large function gets an instance at each type that the program writes, however many there are.
//! Instances that multiply by themselves still stop where the fuel ends.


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

const BYTE: Ty = Ty::Int(IntTy::U8);

const STATEMENTS: u32 = 1000;

fn main() {
    println!(
        "at 400 written types: {} instances",
        instances(written(400))
    );
    let is_within = instances(doubling(12)) < 400;
    println!("at types that double: within the fuel {is_within}");
}

fn written(types: u32) -> Vec<Defined> {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    for length in 0..types {
        let term = terms.push(&Term::FixedArray(BYTE, length as u64));
        call(&mut body, "large", &[Known(term)]);
    }
    let large = function("large", 1, &TermBuf::new(), padding());
    vec![plain(), large, function("main", 0, &terms, body)]
}

/// Each function calls the next at two types, so the last could have 2,048 instances.
fn doubling(levels: u32) -> Vec<Defined> {
    let (mut functions, mut terms) = (vec![plain()], TermBuf::new());
    terms.push(&Term::FixedArray(Ty::Term(0), 1));
    terms.push(&Term::FixedArray(Ty::Term(0), 2));
    for level in 0..levels {
        let (mut body, next) = (padding(), format!("level{}", level + 1));
        call(&mut body, &next, &[Known(1)]);
        call(&mut body, &next, &[Known(2)]);
        functions.push(function(&format!("level{level}"), 1, &terms, body));
    }
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(BYTE));
    call(&mut body, "level0", &[Known(0)]);
    functions.push(function("main", 0, &terms, body));
    functions
}

fn plain() -> Defined {
    function("plain", 0, &TermBuf::new(), BodyBuf::new())
}

fn padding() -> BodyBuf {
    let mut body = BodyBuf::new();
    for _ in 0..STATEMENTS {
        call(&mut body, "plain", &[]);
    }
    body
}

fn call(body: &mut BodyBuf, name: &str, arguments: &[GenericArg]) {
    let callee = FunctionRef::Function(ItemId::root("app").child(name), List::new(arguments));
    body.push(&Statement::Call(0, callee, List::empty()));
}

/// It is never inlined.
fn function(name: &str, parameter_count: u32, terms: &TermBuf, mut body: BodyBuf) -> Defined {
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
        id: ItemId::root("app").child(name),
        name: Name::new(name),
        header: None,
        source: Some(Source::new(packed, Hint::NEVER)),
    }
}

fn instances(functions: Vec<Defined>) -> usize {
    let own = functions.len();
    let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (crate_id, pool) = (ItemId::root("app"), Pool::new(1));
    let optimized = optimize(crate_id, &crates[0], &library, Budget::large(), &pool);
    optimized.functions().len().saturating_sub(own)
}
