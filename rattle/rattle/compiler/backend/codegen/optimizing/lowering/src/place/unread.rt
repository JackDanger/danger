// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the locals that only point to storage, and that no statement names.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost {
  from Rattle.mir.specs.Meaning use
    function_ref_of, generic_arg_of, operand_of, place_of, rvalue_of, ty_of
};
ghost {
  from Rattle.o3_tracking.specs.Admitting use
    argument_is_closed, is_closed, name_is_closed, place_is_closed, rvalue_is_closed
};
ghost {
  from Rattle.to_mid.specs.Internal.Control.Hiding use
    AreAnswered, AreHideable, Marks, MarksKnown, MarksNamed, body_heads, entry_heads,
    function_heads, marked, own_head, reads_closed
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    greatest, named_by, named_by_argument, named_by_callee, named_by_leaf, named_by_place,
    named_by_rvalue, named_by_step
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use step_is_closed };
ghost { from RattleLanguage.Options use all };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use crate::function::{inputs, names};
use crate::place::storage::can_hide;
use layout::Layouts;
use mir::{
    Body, Entry, Function, FunctionRef, GenericArg, List, Local, Operand, Place, Preorder,
    Projection, Rvalue, Statement, Ty,
};

/// An answer for each of this many locals.
pub(crate) fn find(function: &Function<'_>, layouts: &Layouts<'_>, count: usize) -> Vec<bool>
    ensures count { length result ≡ count }
    ensures hides {
        AreHideable layouts.now result
          (function_heads function.now.entry (body_of function.now.body))
    }
{
    let mut uses = Uses {
        stored: none(count),
        named: none(count),
    };
    let mut shown = none(count);
    in_entry(&mut uses.named, &function.entry);
    in_body(&mut uses, &mut shown, layouts, function.body.clone());
    answers(&uses, &shown)
}

pub(crate) fn none(count: usize) -> Vec<bool>
    ensures { length result ≡ count }
{
    let mut found = Vec::new();
    for _local in 0..count {
        found.push(false);
    }
    found
}

/// The locals that point to some storage, and those that some statement names.
#[derive(Drop)]
struct Uses {
    stored: Vec<bool>,
    named: Vec<bool>,

    ghost paired: { length stored ≡ length named },
}

fn answers(uses: &Uses, shown: &[bool]) -> Vec<bool>
    requires { length uses.now.named ≡ length shown.now }
    ensures count { length result ≡ length shown.now }
    ensures shown { AreAnswered shown.now result }
    ensures named { AreAnswered uses.now.named result }
{
    let mut unread = Vec::new();
    for local in 0..shown.len() {
        unread.push(uses.stored[local] & !uses.named[local] & !shown[local]);
    }
    unread
}

/// The pass declines an entry or a statement that names a local which the function lacks.
fn in_entry(named: &mut Vec<bool>, entry: &Entry<'_>)
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        (layouts shown : _)
        → Marks layouts
            (entry_heads entry.now)
            (marked named.old shown)
            (marked named.new shown)
    }
{
    let Entry::Resume(tag, local, _) = entry else {
        return;
    };
    if names::named_by_place(tag).max(names::named_by_local(*local)) <= named.len() as u64 {
        place(named, tag);
        name(named, *local);
    }
}

fn in_body(uses: &mut Uses, shown: &mut Vec<bool>, layouts: &Layouts<'_>, body: Body<'_>)
    requires { length uses.old.named ≡ length shown.old }
    ensures count { length uses.new.named ≡ length uses.old.named }
    ensures marks {
        Marks layouts.now
          (body_heads (body_of body))
          (marked uses.old.named shown.old)
          (marked uses.new.named shown.new)
    }
{
    let mut walk = Preorder::new(body, ());
    while let Some((statement, ())) = walk.next() {
        in_statement(uses, shown, layouts, &statement);
        // The pass declines a `WithWitness` without reading its body.
        if !matches!(statement, Statement::WithWitness(..)) {
            walk.enter(&statement, ());
        }
    }
}

/// Ignores the statement's bodies.
fn in_statement(
    uses: &mut Uses,
    shown: &mut Vec<bool>,
    layouts: &Layouts<'_>,
    statement: &Statement<'_>,
)
    requires { length uses.old.named ≡ length shown.old }
    ensures count { length uses.new.named ≡ length uses.old.named }
    ensures marks {
        Marks layouts.now
          (own_head (statement_of statement.now))
          (marked uses.old.named shown.old)
          (marked uses.new.named shown.new)
    }
{
    name_if_known(&mut uses.named, statement);
    if let Statement::WithStorage(pointer, ty, _) = statement {
        storage(uses, shown, layouts, *pointer, *ty);
    }
}

fn storage(uses: &mut Uses, shown: &mut Vec<bool>, layouts: &Layouts<'_>, pointer: Local, ty: Ty)
    requires { length uses.old.named ≡ length shown.old }
    ensures count { length uses.new.named ≡ length uses.old.named }
    ensures marks {
        Marks layouts.now
          [ Mir.with_storage pointer (ty_of ty) Mir.skip ]
          (marked uses.old.named shown.old)
          (marked uses.new.named shown.new)
    }
{
    if pointer as usize >= shown.len() {
        return;
    }
    if can_hide(layouts, ty) {
        uses.stored[pointer as usize] = true;
    } else {
        shown[pointer as usize] = true;
    }
}

fn name_if_known(named: &mut Vec<bool>, statement: &Statement<'_>)
    ensures count { length named.new ≡ length named.old }
    ensures marks { MarksKnown named.old named.new (statement_of statement.now) }
{
    if names::named_by_leaf(statement) <= named.len() as u64 {
        name_in(named, statement);
    }
}

/// The pass declines the statements that are left out.
pub(super) fn name_in(named: &mut Vec<bool>, statement: &Statement<'_>)
    requires { named_by_leaf statement.now ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new
          λ it. reads_closed it (statement_of statement.now)
    }
{
    match statement {
        Statement::Assign(local, value) => {
            name(named, *local);
            rvalue(named, value);
        }
        Statement::Store(at, value) => {
            place(named, at);
            operand(named, *value);
        }
        Statement::Vector(local, op) => {
            let (first, second, third) = inputs::of_vector(*local, op);
            name(named, *local);
            operand(named, first);
            operand(named, second);
            operand(named, third);
        }
        Statement::Bulk(local, _, sources) => {
            name(named, *local);
            operands(named, sources.clone());
        }
        Statement::Call(local, function, sources) => {
            name(named, *local);
            callee(named, function);
            operands(named, sources.clone());
        }
        Statement::Cond(value, ..) | Statement::Switch(value, ..) | Statement::Return(value) => {
            operand(named, *value)
        }
        _ => {}
    }
}

pub(super) fn name(named: &mut Vec<bool>, local: Local)
    requires { suc local ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks { MarksNamed named.old named.new λ it. is_closed it (Mir.copy local) }
{
    named[local as usize] = true;
}

pub(super) fn operand(named: &mut Vec<bool>, operand: Operand)
    requires { named_by operand ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new λ it. is_closed it (operand_of operand)
    }
{
    if let Operand::Copy(local) = operand {
        name(named, local);
    }
}

fn operands(named: &mut Vec<bool>, mut operands: List<'_, Operand>)
    requires { greatest named_by operands ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new
          λ it. all (is_closed it) (map operand_of operands)
    }
{
    while let Some(each) = operands.next() {
        operand(named, each);
    }
}

fn place(named: &mut Vec<bool>, place: &Place<'_>)
    requires { named_by_place place.now ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new λ it. place_is_closed it (place_of place.now)
    }
{
    operand(named, place.pointer);
    steps(named, place.projections.clone());
}

pub(super) fn steps(named: &mut Vec<bool>, mut steps: List<'_, Projection>)
    requires { greatest named_by_step steps ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new λ it. all (step_is_closed it) steps
    }
{
    while let Some(step) = steps.next() {
        if let Projection::Element(count) | Projection::Further(count) = step {
            operand(named, count);
        }
    }
}

fn argument(named: &mut Vec<bool>, argument: GenericArg)
    requires { named_by_argument argument ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new
          λ it. argument_is_closed it (generic_arg_of argument)
    }
{
    if let GenericArg::FromTable(pointer) | GenericArg::TablePart(pointer, _) = argument {
        operand(named, pointer);
    }
}

fn arguments(named: &mut Vec<bool>, mut arguments: List<'_, GenericArg>)
    requires { greatest named_by_argument arguments ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new
          λ it. all (argument_is_closed it) (map generic_arg_of arguments)
    }
{
    while let Some(each) = arguments.next() {
        argument(named, each);
    }
}

fn callee(named: &mut Vec<bool>, function: &FunctionRef<'_>)
    requires { named_by_callee function.now ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new
          λ it. name_is_closed it (function_ref_of function.now)
    }
{
    match function {
        FunctionRef::Function(_, given) => arguments(named, given.clone()),
        FunctionRef::Method(witness, _, _, given) => {
            argument(named, *witness);
            arguments(named, given.clone());
        }
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => {
            operand(named, *pointer)
        }
    }
}

fn rvalue(named: &mut Vec<bool>, rvalue: &Rvalue<'_>)
    requires { named_by_rvalue rvalue.now ≤ length named.old }
    ensures count { length named.new ≡ length named.old }
    ensures marks {
        MarksNamed named.old named.new λ it. rvalue_is_closed it (rvalue_of rvalue.now)
    }
{
    match rvalue {
        Rvalue::Operand(source)
        | Rvalue::Unary(_, _, source)
        | Rvalue::Cast(_, _, source)
        | Rvalue::TruncatingCast(_, _, source)
        | Rvalue::SaturatingCast(_, _, source)
        | Rvalue::BitCast(_, _, source)
        | Rvalue::RoundingCast(_, _, _, source)
        | Rvalue::ChooseBits(_, source)
        | Rvalue::Extract(source, _, _)
        | Rvalue::VariantOf(source) => operand(named, *source),
        Rvalue::Binary(_, _, left, right) => {
            operand(named, *left);
            operand(named, *right);
        }
        Rvalue::MulAdd(_, _, first, second, third) => {
            operand(named, *first);
            operand(named, *second);
            operand(named, *third);
        }
        Rvalue::Construct(_, _, sources) | Rvalue::Intrinsic(_, sources) => {
            operands(named, sources.clone())
        }
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => place(named, at),
        Rvalue::SizeFrom(given) | Rvalue::AlignFrom(given) => argument(named, *given),
        Rvalue::IsSame(left, right) => {
            argument(named, *left);
            argument(named, *right);
        }
        Rvalue::FunctionPointer(function) => callee(named, function),
        _ => {}
    }
}
