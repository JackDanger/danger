// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which methods keep their code, and which statics their bytes.

mod statics;

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::{
    BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg, Generics, Impl, IntTy, List,
    Method, MethodBuf, Operand, PackedDeclaration, PackedFunction, Place, Rvalue, Statement, Term,
    TermBuf, Ty,
};
use pool::Pool;
use pruning::{hollow, prune_from};

const BYTE: Ty = Ty::Int(IntTy::U8);

fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

fn function(
    name: &str,
    terms: &TermBuf,
    entry: Entry<'_>,
    body: &BodyBuf,
) -> Named<PackedFunction> {
    let variables = [BYTE, Ty::NonNull];
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: BYTE,
        variables: List::new(&variables),
        entry,
        body: body.as_body(),
    });
    Named::new(id(name), Name::new(name), packed)
}

fn call(body: &mut BodyBuf, callee: FunctionRef<'_>) {
    body.push(&Statement::Call(0, callee, List::new(&[])));
}

fn call_by_name(body: &mut BodyBuf, callee: &str) {
    call(body, FunctionRef::Function(id(callee), List::new(&[])));
}

/// A method that calls a function of its own.
fn method(name: &str, helper: &str) -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    call_by_name(&mut body, helper);
    function(name, &TermBuf::new(), Entry::Start, &body)
}

fn an_impl(name: &str, of: &str, part: &str, methods: &[&str]) -> Named<PackedDeclaration> {
    let (mut terms, mut all) = (TermBuf::new(), MethodBuf::new());
    let parts = [terms.push(&Term::Impl(id(part), List::empty()))];
    for method in methods {
        all.push(&Method {
            function: id(method),
            arguments: List::empty(),
        });
    }
    let declaration = Declaration::Impl(Impl {
        trait_id: id(of),
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parts: List::new(&parts),
        constants: List::empty(),
        methods: all.as_list(),
    });
    Named::new(
        id(name),
        Name::new(name),
        PackedDeclaration::new(&declaration),
    )
}

fn by_table(of: &str, index: u32) -> FunctionRef<'static> {
    let table = GenericArg::FromTable(Operand::Copy(1));
    FunctionRef::Method(table, id(of), index, List::empty())
}

fn main_function() -> Named<PackedFunction> {
    let mut terms = TermBuf::new();
    terms.push(&Term::Impl(id("Outer"), List::empty()));
    let mut body = BodyBuf::new();
    call(&mut body, by_table("Trait", 0));
    let pointer = Rvalue::FunctionPointer(by_table("Trait", 1));
    body.push(&Statement::Assign(1, pointer));
    let part = GenericArg::TablePart(Operand::Copy(1), 0);
    call(
        &mut body,
        FunctionRef::Method(part, id("Super"), 0, List::empty()),
    );
    call_by_name(&mut body, "coroutine");
    function("main", &terms, Entry::Start, &body)
}

fn selecting(name: &str, entry: Entry<'_>, index: u32) -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    body.push(&Statement::Label(0));
    call(&mut body, by_table("Trait", index));
    function(name, &TermBuf::new(), entry, &body)
}

const METHODS: [&str; 6] = [
    "called",
    "pointed",
    "resumed",
    "copied",
    "idle",
    "inherited",
];

fn program() -> Vec<Unit> {
    let tag = Place {
        pointer: Operand::Copy(1),
        ty: Ty::Int(IntTy::U32),
        projections: List::empty(),
    };
    let mut functions = vec![
        main_function(),
        selecting("coroutine", Entry::Resume(tag, 0, 1), 2),
        selecting("copy", Entry::Start, 3),
    ];
    for name in METHODS {
        let helper = format!("for {name}");
        functions.push(method(name, &helper));
        functions.push(method(&helper, &helper));
    }
    let declarations = vec![
        an_impl("Outer", "Trait", "Inner", &METHODS[..5]),
        an_impl("Inner", "Super", "Inner", &METHODS[5..]),
    ];
    vec![Unit::new(functions, declarations)]
}

fn has(units: &[Unit], name: &str) -> bool {
    for it in units[0].functions() {
        if it.id() == id(name) {
            return true;
        }
    }
    false
}

/// Prints the methods whose own function stays. Every method stays.
fn show(name: &str, others: Vec<ItemId>) {
    let hollowed = hollow(&program(), id("main"), &others, &Pool::new(1)).expect(
        "a method is idle",
    );
    let kept = prune_from(&hollowed, id("main"), others, &Pool::new(1)).expect(
        "the ids are distinct",
    );
    print!("{name}:");
    for method in METHODS {
        assert!(has(&kept, method));
        if has(&kept, &format!("for {method}")) {
            print!(" {method}");
        }
    }
    println!();
}

fn main() {
    show("from main", Vec::new());
    show("with a copy", vec![id("copy")]);
    let all = [id("copy"), id("idle")];
    let none = hollow(
        &[Unit::new(Vec::new(), Vec::new())],
        id("main"),
        &all,
        &Pool::new(1),
    )
    .is_none();
    println!("nothing to empty: {none}");
    statics::check();
}
