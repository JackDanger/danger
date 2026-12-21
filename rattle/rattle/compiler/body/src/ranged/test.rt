// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that a function's handles are its own.

ghost { from Rattle.body.specs.Internal.Readers use HasName, HasNames };
ghost {
  from Rattle.body.specs.Ranges use
    AwaitIn, CalleeIn, EntryIn, HasArguments, HasCallee, HasFrame, HasKeys, HasPlace, HasType,
    HasVariable, IsInRange, IsInside, NoteIn, OperandIn, RvalueIn, SlotIn, StatementIn, StepIn,
    places_of, points_of, variables_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::function::Node;
use crate::handle::Extent;
use crate::place::Entry;
use crate::{
    Arguments, Arm, Await, Callee, CalleeId, Coroutine, Declaration, Function, Note, Operand,
    Place, Rvalue, Site, Statement, Step, Variable,
};
use types::Ty;

pub fn is_in_range(function: &Function) -> bool
    ensures { IsTrue result ↔ IsInRange function.now }
{
    let tables = function.tables();
    has_counts(function)
        & has_type(function, function.result())
        & nodes_are_in(function, &tables.nodes)
        & has_declared_types(function, &tables.declarations)
        & entries_are_in(function, &tables.places.entries)
        & has_places(function, &tables.places.roots)
        & operands_are_in(function, &tables.operands)
        & has_variables(function, &tables.variables)
        & has_types(function, &tables.types)
        & callees_are_in(function, &tables.callees)
        & has_places(function, &tables.flagged)
        & has_places(function, &tables.must_move)
        & are_keyed(function, &tables.arms)
}

pub fn has_names(function: &Function) -> bool
    ensures { IsTrue result ↔ HasNames function.now }
{
    let tables = function.tables();
    are_named(function, &tables.sites) && are_declared_by_name(function, &tables.declarations)
}

pub fn has_frame(coroutine: &Coroutine) -> bool
    ensures { IsTrue result ↔ HasFrame coroutine.now }
{
    let function = coroutine.function();
    has_type(function, coroutine.frame())
        && has_type(function, coroutine.poll())
        && slots_are_in(function, coroutine.shared())
}

fn has_counts(function: &Function) -> bool
    ensures points {
        let points = points_of function.now in
        IsTrue result
        → (0 < points)
          × (points ≤ 4294967295)
          × (function.now.body.field-0.end ≤ points)
          × (length function.now.tables.sites ≡ points)
    }
    ensures variables {
        let variables = variables_of function.now in
        IsTrue result
        → (variables ≤ 4294967295)
          × (function.now.parameter_count ≤ variables)
          × (length function.now.tables.places.roots ≡ variables)
    }
    ensures places { IsTrue result → places_of function.now ≤ 4294967295 }
    ensures passes { IsInRange function.now → IsTrue result }
{
    let tables = function.tables();
    let (points, variables) = (tables.nodes.len(), tables.declarations.len());
    (points > 0)
        & (points <= u32::MAX as usize)
        & (function.body().0.end as usize <= points)
        & (tables.sites.len() == points)
        & (variables <= u32::MAX as usize)
        & (function.parameter_count() as usize <= variables)
        & (tables.places.roots.len() == variables)
        & (tables.places.entries.len() <= u32::MAX as usize)
}

fn nodes_are_in(function: &Function, all: &[Node]) -> bool
    ensures { IsTrue result ↔ All (λ node. StatementIn function.now node.statement) all.now }
{
    for it in all {
        if !statement_is_in(function, &it.statement) {
            return false;
        }
    }
    true
}

fn has_declared_types(function: &Function, all: &[Declaration]) -> bool
    ensures { IsTrue result ↔ All (λ its. HasType function.now its.ty) all.now }
{
    for it in all {
        if !has_type(function, it.ty) {
            return false;
        }
    }
    true
}

fn entries_are_in(function: &Function, all: &[Entry]) -> bool
    ensures { IsTrue result ↔ All (EntryIn function.now) all.now }
{
    for it in all {
        if !entry_is_in(function, it) {
            return false;
        }
    }
    true
}

fn has_places(function: &Function, all: &[Place]) -> bool
    ensures { IsTrue result ↔ All (HasPlace function.now) all.now }
{
    for it in all {
        if !has_place(function, *it) {
            return false;
        }
    }
    true
}

fn operands_are_in(function: &Function, all: &[Operand]) -> bool
    ensures { IsTrue result ↔ All (OperandIn function.now) all.now }
{
    for it in all {
        if !operand_is_in(function, *it) {
            return false;
        }
    }
    true
}

fn has_variables(function: &Function, all: &[Variable]) -> bool
    ensures { IsTrue result ↔ All (HasVariable function.now) all.now }
{
    for it in all {
        if !has_variable(function, *it) {
            return false;
        }
    }
    true
}

fn has_types(function: &Function, all: &[Ty]) -> bool
    ensures { IsTrue result ↔ All (HasType function.now) all.now }
{
    for it in all {
        if !has_type(function, *it) {
            return false;
        }
    }
    true
}

fn callees_are_in(function: &Function, all: &[Callee]) -> bool
    ensures { IsTrue result ↔ All (CalleeIn function.now) all.now }
{
    for it in all {
        if !callee_is_in(function, *it) {
            return false;
        }
    }
    true
}

fn are_keyed(function: &Function, all: &[Arm]) -> bool
    ensures { IsTrue result ↔ All (HasKeys function.now) all.now }
{
    for it in all {
        if !has_keys(function, *it) {
            return false;
        }
    }
    true
}

fn are_named(function: &Function, all: &[Site]) -> bool
    ensures { IsTrue result ↔ All (HasName function.now) all.now }
{
    for it in all {
        if !has_name(function, *it) {
            return false;
        }
    }
    true
}

fn are_declared_by_name(function: &Function, all: &[Declaration]) -> bool
    ensures { IsTrue result ↔ All (λ its. HasName function.now its.site) all.now }
{
    for it in all {
        if !has_name(function, it.site) {
            return false;
        }
    }
    true
}

fn slots_are_in(function: &Function, all: &[(Ty, Vec<Variable>)]) -> bool
    ensures { IsTrue result ↔ All (λ slot. SlotIn function.now slot.0 slot.1) all.now }
{
    for it in all {
        if !(has_type(function, it.0) && has_variables(function, &it.1)) {
            return false;
        }
    }
    true
}

#[inline]
fn has_keys(function: &Function, arm: Arm) -> bool
    ensures { IsTrue result ↔ HasKeys function.now arm }
{
    is_inside(&function.tables().keys, arm.keys)
}

#[inline]
fn has_name(function: &Function, site: Site) -> bool
    ensures { IsTrue result ↔ HasName function.now site }
{
    let names = function.tables().names.as_str();
    site.name.start <= site.name.end
        && names.is_char_boundary(site.name.start as usize)
        && names.is_char_boundary(site.name.end as usize)
}

#[inline]
fn has_variable(function: &Function, variable: Variable) -> bool
    ensures { IsTrue result ↔ HasVariable function.now variable }
{
    (variable.0 as usize) < function.tables().declarations.len()
}

#[inline]
fn has_place(function: &Function, place: Place) -> bool
    ensures { IsTrue result ↔ HasPlace function.now place }
{
    (place.0 as usize) < function.tables().places.entries.len()
}

#[inline]
fn has_any_place(function: &Function, place: Option<Place>) -> bool
    ensures { IsTrue result ↔ IfSome place (HasPlace function.now) }
{
    match place {
        Some(it) => has_place(function, it),
        None => true,
    }
}

#[inline]
fn has_type(function: &Function, ty: Ty) -> bool
    ensures { IsTrue result ↔ HasType function.now ty }
{
    function.table().has(ty)
}

#[inline]
fn has_callee(function: &Function, callee: CalleeId) -> bool
    ensures { IsTrue result ↔ HasCallee function.now callee }
{
    (callee.0 as usize) < function.tables().callees.len()
}

#[inline]
fn is_inside<T>(table: &[T], extent: Extent) -> bool
    ensures { IsTrue result ↔ IsInside table.now extent }
{
    (extent.start <= extent.end) & (extent.end as usize <= table.len())
}

#[inline(always)]
fn has_arguments(function: &Function, arguments: Arguments) -> bool
    ensures { IsTrue result ↔ HasArguments function.now arguments }
{
    is_inside(&function.tables().lifetimes, arguments.lifetimes)
        & is_inside(&function.tables().types, arguments.terms)
}

#[inline]
fn operand_is_in(function: &Function, operand: Operand) -> bool
    ensures { IsTrue result ↔ OperandIn function.now operand }
{
    match operand {
        Operand::Copy(variable) | Operand::Move(variable) => has_variable(function, variable),
        Operand::Constant(ty, _) => has_type(function, ty),
    }
}

#[inline(always)]
fn callee_is_in(function: &Function, callee: Callee) -> bool
    ensures { IsTrue result ↔ CalleeIn function.now callee }
{
    match callee {
        Callee::Function(_, arguments) | Callee::DynMethod { arguments, .. } => {
            has_arguments(function, arguments)
        }
        Callee::Method {
            witness,
            arguments,
            ..
        } => has_type(function, witness) & has_arguments(function, arguments),
        Callee::Indirect(pointer) => has_variable(function, pointer),
    }
}

#[inline(always)]
fn rvalue_is_in(function: &Function, value: Rvalue) -> bool
    ensures { IsTrue result ↔ RvalueIn function.now value }
{
    match value {
        Rvalue::Operand(a) | Rvalue::Unary(_, a) | Rvalue::Cast(a) => operand_is_in(function, a),
        Rvalue::Read(place)
        | Rvalue::Take(place)
        | Rvalue::Borrow(_, place)
        | Rvalue::Address(place)
        | Rvalue::VariantOf(place)
        | Rvalue::Reborrow(place) => has_place(function, place),
        Rvalue::ConstValue(ty) => has_type(function, ty),
        Rvalue::Binary(_, a, b) => operand_is_in(function, a) & operand_is_in(function, b),
        Rvalue::Construct(_, fields) => is_inside(&function.tables().operands, fields.0),
        Rvalue::Repeat(a, ty) | Rvalue::ToSlice(a, ty) => {
            operand_is_in(function, a) & has_type(function, ty)
        }
        Rvalue::ToTable(ty, markers) => {
            has_type(function, ty) & is_inside(&function.tables().types, markers.0)
        }
        Rvalue::ToPointer(callee) => has_callee(function, callee),
        Rvalue::BorrowStatic(_) | Rvalue::ThreadLocal(_) | Rvalue::WideConstant(_) => true,
    }
}

#[inline(always)]
fn note_is_in(function: &Function, note: Note) -> bool
    ensures { IsTrue result ↔ NoteIn function.now note }
{
    match note {
        Note::Mention(place) => has_place(function, place),
        Note::Ascribe(place, _, ty) | Note::Requires(place, ty) => {
            has_place(function, place) & has_type(function, ty)
        }
        Note::Ends(variable) | Note::Find(variable) => has_variable(function, variable),
        Note::Freeze(variable, place) | Note::Reserve(variable, place) => {
            has_variable(function, variable) & has_place(function, place)
        }
        Note::Prove(_) => true,
    }
}

fn await_is_in(function: &Function, it: Await) -> bool
    ensures { IsTrue result ↔ AwaitIn function.now it }
{
    has_variable(function, it.destination)
        & has_variable(function, it.future)
        & has_variable(function, it.polled)
        & has_type(function, it.witness)
        & is_inside(&function.tables().variables, it.kept.0)
}

#[inline(always)]
fn statement_is_in(function: &Function, statement: &Statement) -> bool
    ensures { IsTrue result ↔ StatementIn function.now statement.now }
{
    let tables = function.tables();
    match *statement {
        Statement::Assign(variable, value) => {
            has_variable(function, variable) & rvalue_is_in(function, value)
        }
        Statement::Call(variable, callee, operands) => {
            has_variable(function, variable)
                & has_callee(function, callee)
                & is_inside(&tables.operands, operands.0)
        }
        Statement::Write(place, value) => {
            has_place(function, place) & operand_is_in(function, value)
        }
        Statement::Unpack(place, _) => has_place(function, place),
        Statement::Replace(place, value, witness) => {
            has_place(function, place)
                & operand_is_in(function, value)
                & has_type(function, witness)
        }
        Statement::Drop(place, witness) => has_place(function, place) & has_type(function, witness),
        Statement::Scope(variables, _) => is_inside(&tables.variables, variables.0),
        Statement::Branch(condition, _, _) => operand_is_in(function, condition),
        Statement::Switch(place, arms, _) => {
            has_place(function, place) & is_inside(&tables.arms, arms.0)
        }
        Statement::Return(value) => operand_is_in(function, value),
        Statement::Await(it, _) => await_is_in(function, it),
        Statement::Note(note) => note_is_in(function, note),
        _ => true,
    }
}

#[inline(always)]
fn entry_is_in(function: &Function, entry: &Entry) -> bool
    ensures { IsTrue result ↔ EntryIn function.now entry.now }
{
    has_variable(function, entry.root)
        & has_type(function, entry.ty)
        & from_is_in(function, entry.from)
        & has_any_place(function, entry.last_child)
        & has_any_place(function, entry.earlier_sibling)
        & match entry.flag {
            Some(flag) => (flag as usize) < function.tables().flagged.len(),
            None => true,
        }
}

#[inline(always)]
fn from_is_in(function: &Function, from: Option<(Place, Step)>) -> bool
    ensures {
        IsTrue result ↔ IfSome from λ it. HasPlace function.now it.0 × StepIn function.now it.1
    }
{
    match from {
        Some((parent, Step::Element(index))) => {
            has_place(function, parent) & has_variable(function, index)
        }
        Some((parent, _)) => has_place(function, parent),
        None => true,
    }
}
