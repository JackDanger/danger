// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call through a table that the function itself names becomes direct, and is then inlined.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg, Generics, Impl, IntTy, List,
    Method, MethodBuf, PackedDeclaration, PackedFunction, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

fn main() {
    report(
        "the table's method",
        GenericArg::FromTable(Copy(1)),
        "Whole",
    );
    report(
        "its part's method",
        GenericArg::TablePart(Copy(1), 0),
        "Part",
    );
}

fn report(name: &str, witness: GenericArg, trait_name: &str) {
    let functions = vec![
        caller(witness, trait_name),
        constant("of_whole", 3),
        constant("of_part", 5),
    ];
    let declarations = vec![
        implementation("whole", "Whole", "of_whole", &["part"]),
        implementation("part", "Part", "of_part", &[]),
    ];
    let crates = vec![Bodies::new(functions, declarations, Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (id, pool) = (ItemId::root("program"), Pool::new(1));
    let optimized = optimize(id, &crates[0], &library, Budget::large(), &pool);

    let (before, after) = (run(&crates[0]), run(&optimized));
    println!(
        "{name}: {before} and then {after}, calls left: {}",
        calls(&optimized)
    );
}

fn run(bodies: &Bodies) -> String {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.declarations() {
        program.add_declaration(it.id, it.declaration.clone());
    }
    for it in bodies.functions() {
        let function = &it.source.as_ref().expect("it has a body").function;
        program.add_function(it.id, it.name.as_str(), function.clone());
    }
    format!(
        "{}",
        program.run(ItemId::root("main"), &[], &Options::new())
    )
}

fn calls(bodies: &Bodies) -> u32 {
    let main = bodies.functions()[0]
        .source
        .as_ref()
        .expect("it has a body");
    let mut count = 0;
    for statement in main.function.get().body {
        count += matches!(statement, Statement::Call(..)) as u32;
    }
    count
}

fn caller(witness: GenericArg, trait_name: &str) -> Defined {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    let whole = terms.push(&Term::Impl(ItemId::root("whole"), List::empty()));
    body.push(&Statement::Assign(1, Rvalue::TablePointer(whole)));
    let method = FunctionRef::Method(witness, ItemId::root(trait_name), 0, List::empty());
    body.push(&Statement::Call(0, method, List::empty()));
    body.push(&Statement::Return(Copy(0)));
    define("main", &terms, &body)
}

fn constant(name: &str, value: u64) -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Constant(BYTE, value)));
    define(name, &TermBuf::new(), &body)
}

/// Its variables are a byte and a pointer.
fn define(name: &str, terms: &TermBuf, body: &BodyBuf) -> Defined {
    let function = PackedFunction::new(&Function {
        generics: closed(terms),
        parameters: List::empty(),
        result: BYTE,
        variables: List::new(&[BYTE, Ty::NonNull]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::root(name),
        name: Name::new(name),
        header: None,
        source: Some(Source::new(function, Hint::UNMARKED)),
    }
}

/// It has one method, and these impls as its parts.
fn implementation(name: &str, trait_name: &str, method: &str, parts: &[&str]) -> Declared {
    let (mut terms, mut indices, mut methods) = (TermBuf::new(), Vec::new(), MethodBuf::new());
    for part in parts {
        indices.push(terms.push(&Term::Impl(ItemId::root(part), List::empty())));
    }
    methods.push(&Method {
        function: ItemId::root(method),
        arguments: List::empty(),
    });
    let declaration = PackedDeclaration::new(&Declaration::Impl(Impl {
        trait_id: ItemId::root(trait_name),
        generics: closed(&terms),
        parts: List::new(&indices),
        constants: List::empty(),
        methods: methods.as_list(),
    }));
    Declared {
        id: ItemId::root(name),
        name: Name::new(name),
        declaration,
    }
}

fn closed(terms: &TermBuf) -> Generics<'_> {
    Generics {
        parameter_count: 0,
        terms: terms.as_list(),
    }
}
