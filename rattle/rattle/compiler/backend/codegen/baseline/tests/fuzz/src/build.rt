// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles and links a program.

use base::{ItemId, Name};
use codegen::define::{Scratch, define_declaration, define_function, laid_out_terms};
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{Generics, List, Term};
use object::{Code, Contents, Declaration, Definition, Object, Runtime, Symbol};
use pool::Pool;
use runtime::RuntimeConfig;
use test_programs::{Fixed, Program};
use x64_backend::{Signature, Signatures};

/// At least `gap` bytes of unused code go between the recipes of types and impls, and the functions.
/// `zeros` go before the tables and the thread locals.
pub fn executable(program: &Program, zeros: u64, gap: usize) -> Vec<u8> {
    let main = declare(Symbol::Function(Fixed::Main.id()));
    let limits = CompilationConfig::default();
    let reserve = tables::stack_reserve();
    let objects = vec![
        runtime::object(
            main,
            &runtime::Calls::all(),
            &runtime::Fills::new(),
            RuntimeConfig::new(reserve as u64),
            reserve
        ),
        tables::object(limits),
        compile(program, zeros, gap),
    ];
    let file = link::link(&objects, &Pool::new(1)).expect("the program links");
    file.to_vec()
}

fn compile(program: &Program, zeros: u64, gap: usize) -> Object {
    let mut items = ItemMap::new(CompilationConfig::default());
    for (id, declaration) in &program.declarations {
        items.insert(*id, &declaration.get());
    }

    let mut definitions = vec![define_code(
        Symbol::Runtime(Runtime::Copy),
        x64_backend::copy_routine()
    )];
    definitions.push(define_code(
        Symbol::Runtime(Runtime::Fill),
        x64_backend::fill_routine(),
    ));
    definitions.push(define_code(
        Symbol::Runtime(Runtime::Compare),
        x64_backend::compare_routine(),
    ));
    definitions.push(define_code(
        Symbol::Runtime(Runtime::Remainder),
        x64_backend::remainder_routine(),
    ));
    for (id, declaration) in &program.declarations {
        add_declaration(&mut definitions, *id, declaration.get(), &items);
    }
    definitions.push(define_code(
        Symbol::Function(ItemId::root("-gap")),
        Code::new(vec![0xcc; gap.max(1)], Vec::new()),
    ));
    definitions.push(define(
        Symbol::Static(ItemId::root("-zeros")),
        Contents::Zeroed(zeros, 1),
    ));
    add_functions(&mut definitions, program, &items);

    Object::new(definitions, Vec::new())
}

fn add_declaration(
    definitions: &mut Vec<Definition>,
    id: ItemId,
    declaration: mir::Declaration<'_>,
    items: &ItemMap,
) {
    let own = [Term::Named(id, List::empty())];
    let layouts = layouts(&laid_out_terms(&declaration, &own), items);
    let declared = declare(Symbol::Recipe(id));
    define_declaration(
        &declared,
        id,
        &declaration,
        &layouts,
        &mut Scratch::new(),
        definitions,
    )
    .expect("the declaration compiles");
}

fn add_functions(definitions: &mut Vec<Definition>, program: &Program, items: &ItemMap) {
    let mut scratch = Scratch::new();
    let mut owned = Vec::new();
    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, items);
        owned.push((
            *id,
            Signature::new(function.parameters.clone(), function.result, &layouts),
        ));
    }

    let mut signatures = Signatures::new();
    for (id, signature) in &owned {
        signatures.insert(*id, signature);
    }

    for (id, packed) in &program.functions {
        let (id, function) = (*id, packed.get());
        let layouts = layouts(&function.generics, items);
        let declared = declare(Symbol::Function(id));
        define_function(
            &declared,
            id,
            &function,
            &layouts,
            &signatures,
            &mut scratch,
            definitions,
        )
        .expect("the function compiles");
    }
}

fn layouts<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("every item is there")
}

fn declare(symbol: Symbol) -> Declaration {
    Declaration::new(symbol, Name::new(&format!("{symbol:?}")), Vec::new())
}

fn define(symbol: Symbol, contents: Contents) -> Definition {
    Definition::new(declare(symbol), contents)
}

fn define_code(symbol: Symbol, code: Code) -> Definition {
    define(symbol, Contents::Code(code))
}
