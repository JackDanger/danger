// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts a stub in the place of each `asm fn`'s reference.
//!
//! The stub calls the machine code, which has an id of its own and no MIR. The author's proof about that
//! code shows that the stub meets the function's contract. The reference is proved too, and is linked only
//! if the build's processor lacks what the function names.

use crate::code::antt_name;
use crate::layouts::typing::{Defined, define_plain_header};
use crate::select::{Provable, Selected};
use antt::{Module, Term};
use base::checked::to_u32;
use base::{ItemId, Name};
use codegen::{Named, Unit};
use goals::{Group, Groups, Library, Offer, Plan, Planned, linking};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, List, Operand, PackedFunction, Rvalue,
    Statement, Ty,
};
use quote::quote_index;
use types::ItemKind;

#[total]
pub fn code_id(function: ItemId) -> ItemId {
    function.child(body::ASM_CODE)
}

#[never_panics]
pub fn code_name(function: &Name) -> Name {
    Name::from_string(format!("{}::{}", function.as_str(), body::ASM_CODE))
}

/// Whether `mir` has a stub in this function's place.
#[never_panics]
pub fn has_stub(items: &types::Items, mir: &Unit, id: ItemId) -> bool {
    is_asm(items, id)
        && mir
            .functions()
            .iter()
            .any(|it| it.id() == id && is_stub(it))
}

#[never_panics]
fn is_stub(function: &Named<PackedFunction>) -> bool {
    function.item().is_same(stub_of(function).item())
}

#[never_panics]
fn is_asm(items: &types::Items, id: ItemId) -> bool {
    matches!(items.find(id), Some(item) if matches!(item.kind(), ItemKind::Function(it) if it.is_asm()))
}

/// It passes a slice as its address and its length. No other parameter's type is a term.
#[never_panics]
pub fn stub_of(function: &Named<PackedFunction>) -> Named<PackedFunction> {
    let header = function.item().get();
    let returned = to_u32(header.parameters.len());
    let (mut variables, mut arguments) = (vec![header.result], Vec::new());
    let (mut body, mut term_count) = (BodyBuf::new(), 0usize);

    'parameters: for (index, ty) in header.parameters.clone().enumerate() {
        let parameter = Operand::Copy(to_u32(index));
        let Ty::Term(term) = ty else {
            arguments.push(parameter);
            continue;
        };

        term_count = term_count.max((term as usize).saturating_add(1));
        'fields: for &(field, ty) in &[(0u32, Ty::NonNull), (1u32, Ty::Usize)] {
            let variable = returned.saturating_add(to_u32(variables.len()));
            body.push(&Statement::Assign(variable, Rvalue::Extract(parameter, 0, field)));
            variables.push(ty);
            arguments.push(Operand::Copy(variable));
        }
    }

    call_code(&mut body, function.id(), returned, &arguments);
    let stub = with_body(function.item(), term_count, &variables, &body);
    Named::new(function.id(), function.name().clone(), stub)
}

#[never_panics]
fn call_code(body: &mut BodyBuf, function: ItemId, returned: u32, arguments: &[Operand]) {
    let code = FunctionRef::Function(code_id(function), List::empty());
    body.push(&Statement::Call(returned, code, List::new(arguments)));
    body.push(&Statement::Return(Operand::Copy(returned)));
}

#[never_panics]
fn with_body<'a>(
    reference: &'a PackedFunction,
    term_count: usize,
    variables: &'a [Ty],
    body: &'a BodyBuf,
) -> PackedFunction {
    let terms: Vec<mir::Term<'a>> = reference.get().generics.terms.take(term_count).collect();
    with_terms(reference, &terms, variables, body)
}

#[never_panics]
fn with_terms<'a>(
    reference: &'a PackedFunction,
    terms: &'a [mir::Term<'a>],
    variables: &'a [Ty],
    body: &'a BodyBuf,
) -> PackedFunction {
    let header = reference.get();
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::new(terms),
        },
        parameters: header.parameters,
        result: header.result,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// A function with the machine code's id and signature. Only the type check sees it.
#[never_panics]
pub fn stand_in(function: ItemId, header: &PackedFunction, name: Name) -> Named<PackedFunction> {
    let (header, mut parameters) = (header.get(), Vec::new());
    for ty in header.parameters.clone() {
        match ty {
            Ty::Term(_) => parameters.extend_from_slice(&[Ty::NonNull, Ty::Usize]),
            _ => parameters.push(ty),
        }
    }

    let mut body = BodyBuf::new();
    body.push(&Statement::Unreachable);
    let mir = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&parameters),
        result: header.result,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(code_id(function), name, mir)
}

#[never_panics]
pub fn define_code_headers(
    items: &types::Items,
    mir: &Unit,
    headers: &mut Module,
    defined: &mut Vec<Defined>,
) {
    for it in mir.functions() {
        if is_asm(items, it.id()) && is_stub(it) {
            let code = stand_in(it.id(), it.item(), code_name(it.name()));
            defined.push(define_plain_header(headers, &code));
        }
    }
}

#[never_panics]
fn with_stubs(replaced: &[ItemId], mir: &Unit) -> Unit {
    let mut functions = Vec::new();
    for it in mir.functions() {
        functions.push(if replaced.contains(&it.id()) {
            stub_of(it)
        } else {
            it.clone()
        });
    }
    Unit::new(functions, mir.declarations().to_vec())
}

/// The machine code is left out, so a verdict has to supply it.
#[never_panics]
pub fn replace_references(replaced: &[ItemId], selected: &mut Selected<'_, '_>) {
    for it in selected.mir.functions() {
        if replaced.contains(&it.id()) {
            let code = Named::new(code_id(it.id()), code_name(it.name()), true);
            selected.left_out.push(code);
        }
    }
    selected.mir = with_stubs(replaced, &selected.mir);
}

/// Where antt has this MIR.
#[never_panics]
pub fn cite_mir(krate: &str, function: &Named<PackedFunction>) -> Term {
    let name = antt_name(function.name());
    if is_stub(function) {
        Library::Stubs.cite(krate, &format!("{name}-mir"))
    } else {
        Library::Src.cite(krate, &name)
    }
}

/// What the crate imports for a function's stub, if it has one. This leaves out the stub's types, which may
/// be the crate's own, since the reference's uses have them.
#[never_panics]
pub fn imports(plan: &Plan<'_>, mir: &Unit, function: &Planned) -> Groups {
    if !has_stub(plan.items(), mir, function.id()) {
        return Vec::new();
    }
    vec![(
        Group::Stub(function.id()),
        function.cite(Library::Stubs, "imports")
    )]
}

/// A `RankedFunction` that still takes its proof.
#[never_panics]
pub fn ranked(provable: &Provable<'_, '_>) -> Term {
    let function = provable.function;
    linking("ranked")
        .apply(quote_index(function.rank()))
        .apply(function.cite(Library::Stubs, "uses"))
        .apply(function.cite(Library::Stubs, "mir"))
        .apply(
            provable
                .callee
                .claim(Offer::Plain, function.size(Offer::Plain)),
        )
}
