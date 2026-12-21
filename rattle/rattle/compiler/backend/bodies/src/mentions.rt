// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that an item leads to.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of };
ghost { from Rattle.mir.specs.Parts use parts_of };
ghost {
  from Rattle.mir_library.specs.Mentions use
    Adds, in_callee, in_declaration, in_function, in_header, in_methods, in_parts, in_reference,
    in_references, in_rvalue, in_source, in_terms, is_visible, visible_source
};
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::bodies::{Declared, Defined, Source, Visible};
use base::ItemId;
use mir::{
    Body, Constant, Declaration, FunctionRef, List, Method, PackedFunction, Rvalue, Statement, Term,
};

impl Defined {
    pub(crate) fn visible_source(&self, visible: Visible) -> Option<&Source>
        ensures { option_copied result ≡ visible_source visible self.now }
    {
        let source = self.source.as_ref()?;
        if is_visible(source, visible) | self.header.is_none() {
            Some(source)
        } else {
            None
        }
    }

    pub fn add_mentioned(&self, visible: Visible, out: &mut Vec<ItemId>)
        ensures { Adds out.old (in_function visible self.now) out.new }
    {
        add_header(&self.header, out);
        add_source(self.visible_source(visible), out);
    }
}

impl Declared {
    pub fn add_mentioned(&self, out: &mut Vec<ItemId>)
        ensures { Adds out.old (in_declaration self.now.declaration) out.new }
    {
        match self.declaration.get() {
            Declaration::Type(it) => add_terms(it.generics.terms.clone(), out),
            Declaration::Static(it) => {
                add_terms(it.terms.clone(), out);
                add_pointees(&it.initial, out);
            }
            Declaration::ThreadLocal(it) => add_terms(it.terms.clone(), out),
            Declaration::Impl(it) => {
                add_terms(it.generics.terms.clone(), out);
                add_methods(it.methods.clone(), out);
            }
        }
    }
}

fn is_visible(source: &Source, visible: Visible) -> bool
    ensures { result ≡ is_visible visible source.now }
{
    let is_inline = source.summary.hint.is_inline;
    match visible {
        Visible::Generic => is_inline || source.function.get().generics.parameter_count > 0,
        Visible::All => true,
    }
}

pub(crate) fn add_header(header: &Option<PackedFunction>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_header header.now) out.new }
{
    if let Some(header) = header {
        add_terms(header.get().generics.terms.clone(), out);
    }
}

fn add_source(source: Option<&Source>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_source (option_copied source)) out.new }
{
    if let Some(source) = source {
        let references = source.summary.references.get();
        add_terms(references.generics.terms.clone(), out);
        add_references(references.body.clone(), out);
    }
}

fn add_references(mut references: Body<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_references (body_of references)) out.new }
{
    while let Some(reference) = references.next() {
        add_reference(&reference, out);
    }
}

/// The items that one of a summary's references names.
pub(crate) fn add_reference(reference: &Statement<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_reference (statement_of reference.now)) out.new }
{
    match reference {
        Statement::Call(_, callee, _) => add_callee(callee, out),
        Statement::Assign(_, rvalue) => add_rvalue(rvalue, out),
        Statement::WithWitness(_, _, terms, _, _) => add_terms(terms.clone(), out),
        _ => {}
    }
}

fn add_rvalue(rvalue: &Rvalue<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_rvalue (rvalue_of rvalue.now)) out.new }
{
    match rvalue {
        Rvalue::FunctionPointer(callee) => add_callee(callee, out),
        Rvalue::CFunctionPointer(id) => out.push(*id),
        Rvalue::StaticPointer(id) => out.push(*id),
        Rvalue::ThreadLocalPointer(id) => out.push(*id),
        _ => {}
    }
}

fn add_callee(callee: &FunctionRef<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_callee (function_ref_of callee.now)) out.new }
{
    if let FunctionRef::Function(id, _) = callee {
        out.push(*id);
    }
}

fn add_methods<'b>(mut methods: List<'b, Method<'b>>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_methods methods) out.new }
{
    while let Some(method) = methods.next() {
        out.push(method.function);
    }
}

fn add_pointees(constant: &Constant<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_parts (parts_of (constant_of constant.now))) out.new }
{
    if is_text(constant) {
        return;
    }
    for part in constant.parts() {
        match part {
            Constant::Static(id, _) => out.push(id),
            Constant::Function(id, _) => out.push(id),
            _ => {}
        }
    }
}

/// A string's bytes need no walk.
fn is_text(constant: &Constant<'_>) -> bool
    ensures { IsTrue result → in_parts (parts_of (constant_of constant.now)) ≡ [] }
{
    let Constant::Aggregate(_, _, fields) = constant else {
        return false;
    };
    let Some(_text) = fields.as_bytes() else {
        return false;
    };
    true
}

pub(crate) fn add_terms<'b>(mut terms: List<'b, Term<'b>>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_terms terms) out.new }
{
    while let Some(term) = terms.next() {
        match term {
            Term::Named(id, _) => out.push(id),
            Term::Impl(id, _) => out.push(id),
            _ => {}
        }
    }
}
