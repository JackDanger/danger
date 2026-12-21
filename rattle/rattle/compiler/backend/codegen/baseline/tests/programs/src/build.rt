// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles and links a program.

use crate::program::{Fixed, Program};
use base::{ItemId, Name};
use codegen::define::{Scratch, define_compiled, define_declaration, laid_out_terms};
use layout::{Item, Items, Layouts, Missing};
use limits::CompilationConfig;
use mir::{Function, Generics, List, Term};
use object::{Code, Contents, Declaration, Definition, Object, Runtime, Symbol};
use pool::Pool;
use runtime::RuntimeConfig;
use x64_backend::{Compiled, Refusal, Signature, Signatures};

pub trait Backend {
    /// `None` leaves the function to the one-pass backend.
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled>;
}

#[derive(Debug, Drop)]
pub enum Unbuilt {
    Missing(Missing),
    Refused(Refusal),
    Link(link::Error),
}

impl From<Missing> for Unbuilt {
    fn from(missing: Missing) -> Unbuilt {
        Unbuilt::Missing(missing)
    }
}

impl From<Refusal> for Unbuilt {
    fn from(refusal: Refusal) -> Unbuilt {
        Unbuilt::Refused(refusal)
    }
}

/// A program's declarations, each after those that its layout needs.
#[derive(Drop)]
struct Declared {
    items: Vec<(ItemId, Item)>,
}

impl Declared {
    /// The driver keeps each type's layout with it, which hides some fields' types from a function.
    fn new(program: &Program, keeps_layouts: bool) -> Result<Declared, Missing> {
        let mut declared = Declared { items: Vec::new() };

        for (id, declaration) in &program.declarations {
            let mut item = Item::new(*id, &declaration.get());
            if keeps_layouts {
                item.lay_out(&mut &declared)?;
            }
            declared.items.push((*id, item));
        }
        Ok(declared)
    }
}

impl<'a> Items<'a> for &'a Declared {
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let declared: &'a Declared = *self;
        Some(&declared.items.iter().find(|it| it.0 == id)?.1)
    }

    fn limits(&self) -> CompilationConfig {
        CompilationConfig::default()
    }
}

pub fn executable<B: Backend>(
    program: &Program,
    keeps_layouts: bool,
    backend: &mut B,
) -> Result<Vec<u8>, Unbuilt> {
    link(compile(program, keeps_layouts, backend)?)
}

/// Adds the runtime to the program's own code.
fn link(code: Object) -> Result<Vec<u8>, Unbuilt> {
    let copy = define_code(Symbol::Runtime(Runtime::Copy), x64_backend::copy_routine());
    let fill = define_code(Symbol::Runtime(Runtime::Fill), x64_backend::fill_routine());
    let compare = define_code(
        Symbol::Runtime(Runtime::Compare),
        x64_backend::compare_routine(),
    );
    let remainder = define_code(
        Symbol::Runtime(Runtime::Remainder),
        x64_backend::remainder_routine(),
    );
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
        Object::new(vec![copy, fill, compare, remainder], Vec::new()),
        code,
    ];
    match link::link(&objects, &Pool::new(1)) {
        Ok(file) => Ok(file.to_vec()),
        Err(error) => Err(Unbuilt::Link(error)),
    }
}

fn compile<B: Backend>(
    program: &Program,
    keeps_layouts: bool,
    backend: &mut B,
) -> Result<Object, Unbuilt> {
    let (items, mut definitions) = (Declared::new(program, keeps_layouts)?, Vec::new());
    for (id, declaration) in &program.declarations {
        add_declaration(&mut definitions, *id, declaration.get(), &items)?;
    }
    add_functions(&mut definitions, program, &items, backend)?;
    Ok(Object::new(definitions, Vec::new()))
}

fn add_declaration(
    definitions: &mut Vec<Definition>,
    id: ItemId,
    declaration: mir::Declaration<'_>,
    items: &Declared,
) -> Result<(), Unbuilt> {
    let own = [Term::Named(id, List::empty())];
    let layouts = layouts(&laid_out_terms(&declaration, &own), items)?;
    let declared = declare(Symbol::Recipe(id));
    define_declaration(
        &declared,
        id,
        &declaration,
        &layouts,
        &mut Scratch::new(),
        definitions,
    )?;
    Ok(())
}

fn add_functions<B: Backend>(
    definitions: &mut Vec<Definition>,
    program: &Program,
    items: &Declared,
    backend: &mut B,
) -> Result<(), Unbuilt> {
    let mut scratch = x64_backend::Scratch::new();
    let mut owned = Vec::new();
    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, items)?;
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
        let layouts = layouts(&function.generics, items)?;

        let compiled = backend.compile(id, &function, &layouts, &signatures);
        let compiled = match compiled {
            Some(compiled) => compiled,
            None =>
                x64_backend::compile(id, &function, &layouts, &signatures, false, &mut scratch)?,
        };

        let declared = declare(Symbol::Function(id));
        let mut rest = Scratch::new();
        define_compiled(
            &declared,
            id,
            &function,
            &layouts,
            compiled,
            &mut rest,
            definitions,
        )?;
    }
    Ok(())
}

fn layouts<'a>(generics: &Generics<'_>, mut items: &'a Declared) -> Result<Layouts<'a>, Missing> {
    Layouts::new(generics, &mut items)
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
