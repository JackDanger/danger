// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function comes after the first one that calls it, whatever the order of the source.


use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Operand, PackedFunction,
    Statement, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::{Budget, rewrite};
use pool::Pool;

const BYTE: Ty = Ty::Int(IntTy::U8);

fn main() {
    let functions = vec![
        function("write", &[]),
        function("read", &[]),
        function("even", &["odd"]),
        function("parse", &["read", "even"]),
        function("odd", &["even"]),
        function("print", &["write", "read"]),
        function("main", &["parse", "print"]),
    ];
    let crates = [Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (id, pool) = (ItemId::root("program"), Pool::new(2));
    let lent = library.lend();
    let result = rewrite(id, &crates[0], lent, lent, Budget::large(), &pool);
    for it in result.changed() {
        println!("{}", it.name().as_str());
    }
}

/// Calls these in turn, and is never inlined.
fn function(name: &str, callees: &[&str]) -> Defined {
    let mut body = BodyBuf::new();
    for callee in callees {
        let named = FunctionRef::Function(ItemId::root(callee), List::empty());
        body.push(&Statement::Call(0, named, List::empty()));
    }
    body.push(&Statement::Return(Operand::Constant(BYTE, 0)));

    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::empty(),
        result: BYTE,
        variables: List::new(&[BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::root(name),
        name: Name::new(name),
        header: None,
        source: Some(Source::new(packed, Hint::NEVER)),
    }
}
