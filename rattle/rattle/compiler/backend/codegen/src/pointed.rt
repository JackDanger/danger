// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that an item's code or tables lead to, other than by a direct call.

ghost { from Rattle.codegen.specs.Closed use statement_names };
ghost { from Rattle.codegen.specs.Internal.Fills use holds_table, table_marks };
ghost {
  from Rattle.codegen.specs.Internal.Pointed use
    Appends, functions_in, head_of, id_in, ids_of, pointed_by, pointed_in, static_heads
};
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Items use method_of, static_of };
ghost { from Rattle.mir.specs.Left use tagged_left };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, term_of };
ghost { from Rattle.mir.specs.Parts use without_fields };
ghost { from RattleLanguage.Syntax use call };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use gather };
ghost { from std.List use map };

use base::ItemId;
use mir::{Body, Constant, FunctionRef, List, Method, Preorder, Rvalue, Statement, Static, Term};

/// The functions that it points to, and the generic ones that it calls.
#[never_panics]
pub fn add_body(body: Body<'_>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (pointed_in (body_of body)) out.new }
{
    let mut walk = Preorder::new(body, ());
    while let Some((statement, ())) = walk.next() {
        add_statement(statement, &mut walk, out);
    }
}

/// Leaves the statements inside it to the walk.
#[never_panics]
fn add_statement<'a>(statement: Statement<'a>, walk: &mut Preorder<'a, ()>, out: &mut Vec<ItemId>)
    ensures {
        out.new ++ pointed_by (tagged_left walk.new)
        ≡ out.old ++ pointed_by ((statement_of statement, tt) ∷ tagged_left walk.old)
    }
{
    match statement {
        Statement::Assign(_, Rvalue::FunctionPointer(name)) => add_name(name, out),
        Statement::Call(_, name, _) => add_callee(name, out),
        // `scopes.rt` has what is inside a `WithWitness`.
        Statement::WithStorage(..)
        | Statement::Cond(..)
        | Statement::Switch(..)
        | Statement::Block(_)
        | Statement::Loop(_) => walk.enter(&statement, ()),
        _ => {}
    }
}

#[never_panics]
fn add_name(name: FunctionRef<'_>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (id_in (function_ref_of name)) out.new }
{
    if let FunctionRef::Function(id, _) = name {
        out.push(id);
    }
}

#[never_panics]
fn add_callee(name: FunctionRef<'_>, out: &mut Vec<ItemId>)
    ensures {
        Appends out.old
          (gather id_in (statement_names (call 0 (function_ref_of name) [])))
          out.new
    }
{
    if let FunctionRef::Function(id, arguments) = name {
        if arguments.len() > 0 {
            out.push(id);
        }
    }
}

/// The types and impls whose recipes a recipe with these terms lists.
#[never_panics]
pub fn add_heads<'a>(mut terms: List<'a, Term<'a>>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (gather head_of (map term_of terms)) out.new }
{
    while let Some(term) = terms.next() {
        add_head(term, out);
    }
}

#[never_panics]
fn add_head(term: Term<'_>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (head_of (term_of term)) out.new }
{
    match term {
        Term::Named(id, _) => out.push(id),
        Term::Impl(id, _) => out.push(id),
        _ => {}
    }
}

#[never_panics]
pub(crate) fn add_methods<'a>(mut methods: List<'a, Method<'a>>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (ids_of (map method_of methods)) out.new }
{
    while let Some(method) = methods.next() {
        out.push(method.function);
    }
}

#[never_panics]
pub(crate) fn add_constant(constant: &Constant<'_>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (functions_in (constant_of constant.now)) out.new }
{
    let mut parts = constant.parts();
    while let Some(part) = parts.next() {
        add_part(part, out);
    }
}

#[never_panics]
fn add_part(part: Constant<'_>, out: &mut Vec<ItemId>)
    ensures {
        Appends out.old (functions_in (without_fields (constant_of part))) out.new
    }
{
    if let Constant::Function(id, _) = part {
        out.push(id);
    }
}

/// Whether it has a `dyn` or a generic function, whose table is made before `main`.
#[never_panics]
pub fn holds_table(constant: &Constant<'_>) -> bool
    ensures { result ≡ holds_table (constant_of constant.now) }
{
    if is_text(constant) {
        return false;
    }
    let mut marks = Vec::new();
    mark_tables(constant, &mut marks);
    marks.len() != 0
}

/// A string's bytes need no walk.
#[never_panics]
fn is_text(constant: &Constant<'_>) -> bool
    ensures { IsTrue result → table_marks (constant_of constant.now) ≡ [] }
{
    let Constant::Aggregate(_, _, fields) = constant else {
        return false;
    };
    let Some(_text) = fields.as_bytes() else {
        return false;
    };
    true
}

#[never_panics]
fn mark_tables(constant: &Constant<'_>, out: &mut Vec<u8>)
    ensures { Appends out.old (table_marks (constant_of constant.now)) out.new }
{
    let mut parts = constant.parts();
    while let Some(part) = parts.next() {
        mark_part(part, out);
    }
}

#[never_panics]
fn mark_part(part: Constant<'_>, out: &mut Vec<u8>)
    ensures {
        Appends out.old (table_marks (without_fields (constant_of part))) out.new
    }
{
    match part {
        Constant::Table(_) => out.push(0),
        Constant::Function(_, terms) => {
            if terms.len() != 0 {
                out.push(0);
            }
        }
        _ => {}
    }
}

/// The types and impls that a static's recipe may list.
#[never_panics]
pub fn add_static_heads(item: &Static<'_>, out: &mut Vec<ItemId>)
    ensures { Appends out.old (static_heads (static_of item.now)) out.new }
{
    if holds_table(&item.initial) {
        add_heads(item.terms.clone(), out);
    }
}
