// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a function's MIR, once however many instances it has.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of, generics_of, written_function_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost {
  from Rattle.specializer.specs.Internal.Beginning use
    AddsList, AreWritten, Begun, CanBegin, CanKeep, HasBegun, HasEnded, HasOwn, PassesArguments,
    PushesParameters, ReadsFunction
};
ghost {
  from Rattle.specializer.specs.Internal.Decoding use
    CanExtend, Declares, Extended, HasMarks, KeepsSites, ListsTypes, NamesOwn, NotesType, OnlyMarks
};
ghost { from Rattle.specializer.specs.Internal.Terms.Meaning use Reads };
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, Steps };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsInside, graph_of };
ghost { from Rattle.specializer.specs.Internal.Walking use Decodes, IsSetToDecode };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

mod actions;
mod assigned;
mod leaves;
mod statements;
mod values;

use crate::builder::Builder;
use crate::code::{CONSTANT, Code, Op, instruction, marker};
use crate::mapping::Mentions;
use crate::sweep;
use crate::sweep::Marks;
use crate::table::{Span, Table};
use crate::terms::{NOTHING, TermId, Terms, fields, own};
use assigned::Watch;
use mir::{Body, Entry, Function, List, Ty};
use statements::read_body;
pub(crate) use values::reached;

const MAX_ROWS: u32 = CONSTANT;

const MAX_CONSTANTS: u32 = CONSTANT - 2;

#[derive(Drop)]
pub struct Decoder {
    /// A callee's position among its caller's terms, and how many loops are around the call.
    pub sites: Table<(u32, u32)>,
    is_closed: bool,
    is_supported: bool,
    sleeps: bool,
    asks: bool,
    loops: u32,
    targets: Table<u32>,
    mentioned: Table<TermId>,
    /// For each of the function's terms, whether it is used as a type.
    is_type: Table<bool>,
    /// For each local, whether a statement may abort before it reads it.
    is_read_late: Table<bool>,
    watch: Watch,
    mentions: Mentions,
}

impl Decoder {
    #[never_panics]
    pub fn new() -> Self {
        Decoder {
            sites: Table::new(),
            is_closed: true,
            is_supported: true,
            sleeps: false,
            asks: false,
            loops: 0,
            targets: Table::new(),
            mentioned: Table::new(),
            is_type: Table::new(),
            is_read_late: Table::new(),
            watch: Watch::new(),
            mentions: Mentions {
                operands: Table::new(),
                types: Table::new(),
            },
        }
    }
}

/// Its terms have been read. `None` for a function that is left as it is.
#[never_panics]
pub(crate) fn decode<'a, level l>(
    b: &mut Builder<'a>,
    d: &mut Decoder,
    marks: &mut Marks,
    function: &Function<'a>,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires { IsSetToDecode b.old (function_of function.now) }
    ensures decodes {
        Decodes b.old b.new d.old.sites d.new.sites (function_of function.now) result
    }
    ensures sites { KeepsSites b.old (function_of function.now).generics d.old d.new }
    ensures stored { IfSome result λ code. IsInside code.instructions b.new.store.instructions }
{
    d.is_closed = function.generics.parameter_count == 0;
    if !close_terms(&mut b.terms, function) {
        return None;
    }
    let parameter_count = read_function(b, d, function);
    let returned = type_term(&b.terms, d, function.result);
    if !can_keep(b, d, parameter_count, &function.body) {
        return None;
    }

    let mut code = sweep::keep(b, marks, parameter_count, returned);
    code.terms = list_terms(&mut b.store.lists, &d.mentioned);
    code.types = list_types(b, d)?;
    code.sleeps = d.sleeps;
    code.asks = d.asks;
    Some(code)
}

#[never_panics]
fn close_terms<'a>(terms: &mut Terms<'a>, function: &Function<'a>) -> bool
    requires { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IsTrue result
          → Reads declarations
              (graph_of terms.old)
              (generics_of function.now.generics)
              terms.old.own
          → HasOwn declarations terms.new (generics_of function.now.generics)
    }
    ensures starts { IsTrue result → function_of function.now ≡ written_function_of function.now }
{
    matches!(&function.entry, Entry::Start)
        && (function.generics.parameter_count != 0 || own::close_own(terms))
}

#[never_panics]
fn read_function<'a, level l>(b: &mut Builder<'a>, d: &mut Decoder, function: &Function<'a>) -> u32
where
    l >= 1,
    logic l
    requires { CanBegin b.old }
    ensures reads { ReadsFunction b.old b.new d.old d.new function.now result }
    ensures whole { HasEnded b.new result }
{
    let parameter_count = begin(b, d, function);
    pass_arguments(b, parameter_count);
    read_body(b, d, function.body.clone());
    if b.is_reachable {
        b.stop(marker(Op::Unreachable, 0));
    }
    parameter_count
}

#[never_panics]
fn can_keep(b: &Builder<'_>, d: &mut Decoder, parameter_count: u32, body: &Body<'_>) -> bool
    ensures same { d.new ≡ record d.old { watch = d.new.watch } }
    ensures can { IsTrue result → CanKeep b.now d.old parameter_count (body_of body.now) }
    ensures short { length b.now.store.lists < 2 ^ 32 }
{
    let _fits = b.store.lists.len();
    d.is_supported
        && !(d.sleeps && d.asks)
        && b.out.len() <= MAX_ROWS
        && b.store.constants.len() < MAX_CONSTANTS
        && assigned::are_read_safely(&mut d.watch, &d.is_read_late, parameter_count, body)
}

/// Declares the locals and writes the parameters, whose number it gives.
#[never_panics]
fn begin(b: &mut Builder<'_>, d: &mut Decoder, function: &Function<'_>) -> u32
    requires { CanBegin b.old }
    ensures whole { HasBegun b.new result }
    ensures begun { Begun b.old b.new d.old d.new function.now result }
    ensures few { result ≤ length b.new.variables }
    ensures marks { HasMarks b.new d.new }
{
    d.targets.truncate(0);
    d.mentioned.truncate(0);
    if !d.is_closed {
        mention_own(&b.terms, &mut d.mentioned);
    }
    d.is_supported = true;
    d.sleeps = false;
    d.asks = false;

    b.start();
    d.is_type.fill(own::own_count(&b.terms), false);
    declare(b, d, function.parameters.clone());
    let parameter_count = b.variables.len();
    declare(b, d, function.variables.clone());
    d.is_read_late.fill(b.variables.len(), false);
    push_parameters(b, parameter_count);
    parameter_count
}

#[never_panics]
fn mention_own(terms: &Terms<'_>, mentioned: &mut Table<TermId>)
    ensures { mentioned.new ≡ mentioned.old ++ terms.now.own }
{
    for index in 0..own::own_count(terms) {
        mentioned.push(own::own_term(terms, index));
    }
}

#[never_panics]
fn push_parameters<level l>(b: &mut Builder<'_>, count: u32)
where
    l >= 1,
    logic l
    requires { (count ≤ length b.old.variables) × CanExtend b.old }
    ensures pushes { PushesParameters b.old b.new count }
    ensures whole { Extended [] b.old b.new [] }
{
    for index in 0..count {
        let ty = b.variables.item(index).ty;
        b.out.push(instruction(Op::Parameter, ty, index, 0, 0));
    }
}

#[never_panics]
fn pass_arguments<level l>(b: &mut Builder<'_>, count: u32)
where
    l >= 1,
    logic l
    requires { (count ≤ length b.old.variables) × CanExtend b.old × AreWritten b.old count }
    ensures whole { Extended [] b.old b.new [] }
    ensures step { PassesArguments b.old b.new count count }
    ensures count { length b.new.variables ≡ length b.old.variables }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    for index in 0..count {
        b.set(index, index);
    }
}

#[never_panics]
fn list_terms(lists: &mut Table<u32>, mentioned: &Table<TermId>) -> Span
    ensures { AddsList lists.old lists.new mentioned.now result }
{
    let start = lists.len();
    for term in mentioned.as_slice() {
        lists.push(*term);
    }
    lists.since(start)
}

/// Leaves out the terms that are types at any arguments.
#[never_panics]
fn list_types(b: &mut Builder<'_>, d: &Decoder) -> Option<Span>
    requires { length b.old.terms.own ≤ length d.now.is_type }
    ensures lists { ListsTypes b.old b.new d.now result }
{
    let start = b.store.lists.len();
    for index in 0..own::own_count(&b.terms) {
        if d.is_type.item(index) && !fields::is_type(&b.terms, own::own_term(&b.terms, index)) {
            if d.is_closed {
                return None;
            }
            b.store.lists.push(index);
        }
    }
    Some(b.store.lists.since(start))
}

#[inline]
#[never_panics]
fn named_term(terms: &Terms<'_>, d: &mut Decoder, ty: Ty) -> TermId
    ensures same { d.new ≡ record d.old { is_supported = d.new.is_supported } }
    ensures own { NamesOwn terms.now.own d.old d.new ty result }
    ensures is_term { result < length terms.now.nodes }
{
    let term = own::own_type(terms, ty);
    d.is_supported &= term != NOTHING;
    term
}

/// For a term that is used as a type.
#[inline]
#[never_panics]
fn type_term(terms: &Terms<'_>, d: &mut Decoder, ty: Ty) -> TermId
    ensures notes { NotesType d.old d.new (ty_of ty) }
    ensures same { OnlyMarks d.old d.new }
    ensures own { NamesOwn terms.now.own d.old d.new ty result }
    ensures is_term { result < length terms.now.nodes }
{
    if let Ty::Term(index) = ty {
        if index < d.is_type.len() {
            d.is_type.put(index, true);
        } else {
            d.is_supported = false;
        }
    }
    named_term(terms, d, ty)
}

#[never_panics]
fn add_site(d: &mut Decoder, callee: TermId)
    ensures {
        d.new ≡ record d.old {
          mentioned = d.old.mentioned ++ [ callee ];
          sites = d.old.sites ++ [ (length d.old.mentioned, d.old.loops) ];
        }
    }
{
    let position = d.mentioned.push(callee);
    d.sites.push((position, d.loops));
}

#[never_panics]
fn declare(b: &mut Builder<'_>, d: &mut Decoder, mut tys: List<'_, Ty>)
    ensures { Declares b.old b.new d.old d.new tys }
{
    while let Some(ty) = tys.next() {
        let ty = type_term(&b.terms, d, ty);
        b.variable(ty);
    }
}
