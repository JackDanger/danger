// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out some MIR item by item, citing no name that a crate defines.

ghost { from Rattle.antt.specs.Project use definitions_of };
ghost { from Rattle.prover.specs.Code use Quotes, definition_of };
ghost {
  from Rattle.prover.specs.Internal.Listing use AreListsOf, Keeps, ListsDeclarations, ListsFunctions
};

use antt::{Fields, Module, Term};
use base::ItemPath;
use codegen::{Named, Unit};
use mir::{Declaration, PackedDeclaration, PackedFunction};
use quote::{cite, cons, constructor, nil, quote_id};

#[derive(Drop)]
pub struct Lists {
    types: Term,
    impls: Term,
    statics: Term,
    thread_locals: Term,
}

#[never_panics]
pub fn function_label(index: usize) -> String {
    format!("function-{index}")
}

#[never_panics]
pub fn declaration_label(index: usize) -> String {
    format!("declaration-{index}")
}

/// For the library at `path`.
#[never_panics]
pub fn write_code<level l>(path: &ItemPath, mir: &Unit) -> Module
    logic l
    ensures { (Quotes {l}) path.now ((definitions_of {l}) result) mir.now }
{
    let mut written = Module::new();
    let functions = write_functions(&mut written, path, mir.functions());
    let Lists {
        types,
        impls,
        statics,
        thread_locals,
    } = write_declarations(&mut written, path, mir.declarations());

    let fields = Fields::cons("thread_locals", thread_locals, Fields::Empty);
    let fields = Fields::cons("statics", statics, fields);
    let fields = Fields::cons("functions", functions, fields);
    let fields = Fields::cons("impls", impls, fields);
    let fields = Fields::cons("types", types, fields);
    let ty = cite("RattleGuarantees", "Crates", "CrateCode");
    written.define("code", ty, Term::record_value(fields), None);
    written
}

#[never_panics]
fn write_functions<level l>(
    written: &mut Module,
    path: &ItemPath,
    mut functions: &[Named<PackedFunction>],
) -> Term
    logic l
    ensures { (ListsFunctions {l}) path.now ((definitions_of {l}) written.new) result functions.now }
{
    let mut list = nil();
    while let Some((last, earlier)) = functions.split_last() {
        let label = function_label(earlier.len());
        let name = label.as_str();
        let body = quote::quote_function(last.item());
        written.define(name, constructor("Function"), body, None);
        let entry = Term::pair(quote_id(last.id()), Term::global(path, name));
        list = cons(entry, list);
        functions = earlier;
    }
    list
}

#[never_panics]
fn write_declarations<level l>(
    written: &mut Module,
    path: &ItemPath,
    mut declarations: &[Named<PackedDeclaration>],
) -> Lists
    logic l
    ensures lists { (ListsDeclarations {l}) path.now ((definitions_of {l}) written.new) result declarations.now }
    ensures keeps { (Keeps {l}) ((definitions_of {l}) written.old) ((definitions_of {l}) written.new) }
{
    let mut lists = Lists {
        types: nil(),
        impls: nil(),
        statics: nil(),
        thread_locals: nil(),
    };
    while let Some((last, earlier)) = declarations.split_last() {
        let label = declaration_label(earlier.len());
        let name = label.as_str();
        write_declaration(written, name, last.item());
        lists = with_first(path, name, last, lists);
        declarations = earlier;
    }
    lists
}

#[never_panics]
fn write_declaration<level l>(written: &mut Module, name: &str, declaration: &PackedDeclaration)
    logic l
    ensures {
        (definitions_of {l}) written.new
        ≡ (definitions_of {l}) written.old ++ definition_of name.now declaration.now ∷ []
    }
{
    let (ty, body) = match declaration.get() {
        Declaration::Type(it) => (
            constructor("TypeDefinition"),
            quote::quote_type_definition(it),
        ),
        Declaration::Impl(it) => (constructor("Impl"), quote::quote_impl(it)),
        Declaration::Static(it) => (constructor("Static"), quote::quote_static(it)),
        Declaration::ThreadLocal(it) => (constructor("ThreadLocal"), quote::quote_thread_local(it)),
    };
    written.define(name, ty, body, None);
}

#[never_panics]
fn with_first<level l>(
    path: &ItemPath,
    name: &str,
    declaration: &Named<PackedDeclaration>,
    lists: Lists,
) -> Lists
    logic l
    ensures {
        (later : _)
        → (AreListsOf {l}) path.now lists later
        → (AreListsOf {l}) path.now result ((name.now, declaration.now) ∷ later)
    }
{
    let (id, cited) = (quote_id(declaration.id()), Term::global(path, name));
    match declaration.item().get() {
        Declaration::Type(_) => Lists {
            types: cons(Term::pair(id, cited), lists.types),
            ..lists
        },
        Declaration::Impl(_) => Lists {
            impls: cons(Term::pair(id, cited), lists.impls),
            ..lists
        },
        Declaration::Static(_) => Lists {
            statics: cons(cited, lists.statics),
            ..lists
        },
        Declaration::ThreadLocal(_) => Lists {
            thread_locals: cons(Term::pair(id, cited), lists.thread_locals),
            ..lists
        },
    }
}
