// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The recipes of functions, of their scopes, and of what runs before `main`.

ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.recipes.specs.Fitting use AreLoose };
ghost {
  from Rattle.recipes.specs.Functions use
    AddsAsks, AddsIfAny, AddsNothing, AddsPlain, AddsRow, AreInPlace, FinishesCode, IsInPlace,
    code_draft, ending_data, first_of as first_of_, key_count, lay_out_data, no_code, wants_offset
};
ghost { from Rattle.recipes.specs.Order use AreAmong, IsOrdered };
ghost {
  from Rattle.recipes.specs.Recipes use
    IsCopyRecipe, IsFunctionRecipe, IsScopeRecipe, IsStartupRecipe
};
ghost { from Rattle.recipes.specs.Slots use required, slot_count };
ghost { from Rattle.recipes.types use data-Datum as Datum };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleTables.Format use plain_kind };

use crate::Error;
use crate::data::{Data, Datum, Operand, Reference};
use crate::form::applied;
use crate::format::{FUNCTION_KIND, PLAIN_KIND, SCOPE_KIND, step};
use crate::frame::Frame;
use crate::graph::{Graph, Operation, Value};
use crate::scope::scope_graph;
use crate::scratch::{Planning, Scratch};
use crate::sections::{END, Sections};
use crate::slots::{Ask, Owner, Slots, Wanted, Wants, known_terms};
use crate::uses::Use;
use crate::writer::{Written, write};
use base::ItemId;
use limits::MAX_TERMS;
use mir::{GenericArg, Generics, List, TermIndex, Ty};

/// A descriptor's code and its slot 0 come first, and no step may write those.
const FIRST_WRITTEN: usize = 2;

const ZERO: Datum = Datum::Number(0);

/// Without `has_thunk`, nothing may make a descriptor for it.
pub fn function_recipe(
    id: ItemId,
    generics: &Generics<'_>,
    slots: &Slots,
    has_thunk: bool,
    uses: &[Use],
    scratch: &mut Scratch,
) -> Result<Written, Error>
    ensures {
        IfOk result (IsFunctionRecipe id (generics_of generics.now) slots.now has_thunk uses.now)
    }
{
    if slots.own.parameter_count > generics.parameter_count {
        return Err(Error::Inconsistent);
    }

    if generics.parameter_count > 0 {
        return generic_recipe(id, generics, slots, has_thunk, uses, scratch);
    }
    if has_thunk && !slots.has_steps() {
        return bare_recipe(id, generics, slots, uses);
    }
    plain_recipe(id, generics, slots, has_thunk, uses, scratch)
}

/// Most functions have only this.
fn bare_recipe(
    id: ItemId,
    generics: &Generics<'_>,
    slots: &Slots,
    uses: &[Use],
) -> Result<Written, Error>
    requires {
        (generics.now.parameter_count ≡ 0)
        × (slots.now.own.parameter_count ≡ 0)
        × (slot_count slots.now ≡ 0)
    }
    ensures { IfOk result (IsFunctionRecipe id (generics_of generics.now) slots.now true uses.now) }
{
    let code = Datum::Distance(Reference::Descriptor(id));
    write(
        &[
            Datum::Number(PLAIN_KIND as u64),
            ZERO,
            Datum::Number(1),
            code,
            ZERO,
        ],
        &[],
        0,
        &mut Frame::new(),
    )
}

fn generic_recipe(
    id: ItemId,
    generics: &Generics<'_>,
    slots: &Slots,
    has_thunk: bool,
    uses: &[Use],
    scratch: &mut Scratch,
) -> Result<Written, Error>
    requires {
        0 < generics.now.parameter_count
        × slots.now.own.parameter_count ≤ generics.now.parameter_count
    }
    ensures {
        IfOk result (IsFunctionRecipe id (generics_of generics.now) slots.now has_thunk uses.now)
    }
{
    let (sections, graph) = (&mut scratch.sections, &mut scratch.graph);
    start_with_code(sections, has_thunk, Reference::Thunk(id));
    graph.start(generics, 0)?;
    add_if_any(sections, graph, &slots.own, &mut scratch.planning)?;
    finish(sections, FUNCTION_KIND, generics.parameter_count)
}

fn plain_recipe(
    id: ItemId,
    generics: &Generics<'_>,
    slots: &Slots,
    has_thunk: bool,
    uses: &[Use],
    scratch: &mut Scratch,
) -> Result<Written, Error>
    requires { (generics.now.parameter_count ≡ 0) × (slots.now.own.parameter_count ≡ 0) }
    ensures {
        IfOk result (IsFunctionRecipe id (generics_of generics.now) slots.now has_thunk uses.now)
    }
{
    let (sections, graph) = (&mut scratch.sections, &mut scratch.graph);
    start_with_code(sections, has_thunk, Reference::Descriptor(id));
    add_plain(
        sections,
        graph,
        generics,
        &slots.own,
        uses,
        &mut scratch.planning,
    )?;
    finish(sections, PLAIN_KIND, 0)
}

/// For a static that holds tables.
pub fn startup_recipe(generics: &Generics<'_>, slots: &Slots) -> Result<Written, Error>
    ensures { IfOk result (IsStartupRecipe (generics_of generics.now) slots.now) }
{
    if generics.parameter_count > 0 || slots.own.parameter_count > 0 {
        return Err(Error::TermOutOfScope);
    }
    let Scratch {
        mut graph,
        mut sections,
        mut planning,
    } = Scratch::new();
    start_without_code(&mut sections);
    add_plain(
        &mut sections,
        &mut graph,
        generics,
        &slots.own,
        &[],
        &mut planning,
    )?;
    finish(&mut sections, PLAIN_KIND, 0)
}

/// For the scope with this position among a function's.
pub fn scope_recipe(generics: &Generics<'_>, slots: &Slots, index: usize) -> Result<Written, Error>
    requires { index < length slots.now.scopes }
    ensures { IfOk result (IsScopeRecipe (generics_of generics.now) slots.now index) }
{
    let wants = slots.scope(index);
    let mut graph = scope_graph(generics, slots, wants)?;

    let Scratch {
        mut sections,
        mut planning,
        ..
    } = Scratch::new();
    start_without_code(&mut sections);
    add_if_any(&mut sections, &mut graph, wants, &mut planning)?;
    finish(
        &mut sections,
        SCOPE_KIND,
        key_length(wants.within, generics.parameter_count),
    )
}

/// A scope's key has its witness and, unless that is a plain function's, the enclosing table.
fn key_length(within: Owner, parameter_count: u32) -> u32
    ensures { result ≡ key_count within parameter_count }
{
    match within {
        Owner::Function => { if parameter_count == 0 { 1 } else { 2 } }
        Owner::Scope(_) => 2,
    }
}

/// It makes a callee's descriptor, with the code of `copy`.
pub fn copy_recipe(
    generics: &Generics<'_>,
    callee: ItemId,
    arguments: List<'_, GenericArg>,
    copy: ItemId,
) -> Result<Written, Error>
    ensures { IfOk result (IsCopyRecipe (generics_of generics.now) callee arguments copy) }
{
    if generics.parameter_count > 0 {
        return Err(Error::TermOutOfScope);
    }

    let terms = known_terms(arguments)?;
    let Scratch {
        mut graph,
        mut sections,
        mut planning,
    } = Scratch::new();
    graph.start(generics, 0)?;
    let operation = Operation::WithCode(callee, copy);
    graph.add_answer(applied(operation, Ty::Unit, List::new(terms.as_slice())))?;

    start_without_code(&mut sections);
    add_row(&mut sections, &graph, &[], &[], &mut planning)?;
    finish(&mut sections, PLAIN_KIND, 0)
}

fn start_with_code(sections: &mut Sections, has_code: bool, code: Reference)
    ensures { sections.new ≡ code_draft (cond has_code [ Datum.Distance code ] no_code) }
{
    if has_code {
        start_with(sections, &[Datum::Distance(code)])
    } else {
        start_without_code(sections)
    }
}

fn start_without_code(sections: &mut Sections)
    ensures { sections.new ≡ code_draft no_code }
{
    start_with(sections, &[ZERO, ZERO, ZERO, ZERO])
}

fn start_with(sections: &mut Sections, code: &[Datum])
    requires { AreLoose code.now }
    ensures { sections.new ≡ code_draft code.now }
{
    sections.start(1);
    sections.push_head(code);
}

fn finish(sections: &mut Sections, kind: u16, argument_count: u32) -> Result<Written, Error>
    ensures { IfOk result (FinishesCode kind argument_count sections.old) }
{
    let words = words_below(kind, sections.word_count());
    sections.finish(&[
        Datum::Number(kind as u64),
        Datum::Number(argument_count as u64),
        Datum::Number(words),
    ])
}

/// A plain function's slots aren't in a descriptor.
fn words_below(kind: u16, word_count: usize) -> u64
    ensures { result ≡ cond (eqb kind plain_kind) 1 word_count }
{
    if kind == PLAIN_KIND {
        1
    } else {
        word_count as u64
    }
}

fn add_if_any(
    sections: &mut Sections,
    graph: &mut Graph,
    wants: &Wants,
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.old }
    ensures { OnOk result (AddsIfAny graph.old wants.now sections.old sections.new) }
{
    if !wants.has_steps() {
        return add_nothing(sections, graph.risky());
    }

    add_asks(graph, wants.asks.as_slice(), &[])?;
    let required = wants.required.as_slice();
    add_row(sections, graph, required, graph.risky(), planning)
}

/// The compiler has already worked out a plain function's terms.
fn add_plain(
    sections: &mut Sections,
    graph: &mut Graph,
    generics: &Generics<'_>,
    wants: &Wants,
    uses: &[Use],
    planning: &mut Planning,
) -> Result<(), Error>
    ensures { OnOk result (AddsPlain uses.now generics.now wants.now sections.old sections.new) }
{
    if !wants.has_steps() {
        return add_nothing(sections, &[]);
    }

    graph.start(generics, 0)?;
    add_asks(graph, wants.asks.as_slice(), uses)?;
    add_row(sections, graph, wants.required.as_slice(), &[], planning)
}

fn add_nothing(sections: &mut Sections, checked: &[Value]) -> Result<(), Error>
    ensures { OnOk result (AddsNothing checked.now sections.old sections.new) }
{
    if checked.len() > 0 {
        return Err(Error::Inconsistent);
    }
    sections.push_head(&[ZERO]);
    Ok(())
}

fn add_asks(graph: &mut Graph, asks: &[Ask], uses: &[Use]) -> Result<(), Error>
    ensures { OnOk result (AddsAsks uses.now graph.old asks.now graph.new) }
{
    if asks.len() > 0 && may_be_zero(asks[0].wanted) {
        return Err(Error::Inconsistent);
    }
    graph.add_asks(asks, uses)
}

fn may_be_zero(wanted: Wanted) -> bool
    ensures { result ≡ wants_offset wanted }
{
    match wanted {
        Wanted::Offset(_) => true,
        _ => false,
    }
}

/// The steps fill the slots, lay out `required`, and abort if one of `checked` has no value.
fn add_row(
    sections: &mut Sections,
    graph: &Graph,
    required: &[TermIndex],
    checked: &[Value],
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.now × AreAmong (length graph.now.nodes) checked.now }
    ensures { OnOk result (AddsRow graph.now required.now checked.now sections.old sections.new) }
{
    let Planning {
        plan,
        work,
        values: types,
        roots,
        slots,
        operands,
        data: ending,
    } = planning;
    let answers = graph.answers();
    graph.terms(List::new(required), types)?;
    join(roots, answers, types.as_slice(), checked);
    let kept = after_first(answers);
    plan.make(graph.nodes(), roots.as_slice(), kept, FIRST_WRITTEN, work)?;

    plan.operands(work.cells(), answers, slots);
    plan.operands(work.cells(), checked, operands);
    plan.operands(work.cells(), types.as_slice(), operands);
    check_slots(slots.as_slice(), plan.limit())?;

    end_row(ending, operands.as_slice(), first_slot(slots.as_slice()))?;
    let place = sections.add_plan(plan, ending.as_slice());
    sections.push_head(&[Datum::Position(place)]);
    Ok(())
}

fn join(all: &mut Vec<Value>, first: &[Value], second: &[Value], third: &[Value])
    ensures { all.new ≡ first.now ++ second.now ++ third.now }
{
    all.clear();
    all.extend_from_slice(first);
    all.extend_from_slice(second);
    all.extend_from_slice(third);
}

fn after_first(values: &[Value]) -> &[Value]
    ensures { result.now ≡ drop 1 values.now }
{
    if values.len() > 0 {
        &values[1..]
    } else {
        values
    }
}

fn check_slots(slots: &[Operand], limit: usize) -> Result<(), Error>
    ensures fit { OnOk result (length slots.now < limit) }
    ensures in_place { OnOk result (AreInPlace slots.now (length slots.now)) }
{
    if slots.len() >= limit {
        return Err(Error::Inconsistent);
    }

    for item in 0..slots.len() {
        check_slot(slots[item], item)?;
    }
    Ok(())
}

fn check_slot(operand: Operand, index: usize) -> Result<(), Error>
    ensures { OnOk result (IsInPlace index operand) }
{
    if index == 0 {
        return Ok(());
    }

    let Operand::Slot(word) = operand else {
        return Err(Error::Inconsistent);
    };
    if word == 0 || word - 1 != index {
        return Err(Error::Inconsistent);
    }
    Ok(())
}

/// With nothing to hold, slot 0 gets a scalar's table, as that isn't zero.
fn first_slot(slots: &[Operand]) -> Operand
    ensures { result ≡ first_of_ slots.now }
{
    if slots.len() > 0 {
        slots[0]
    } else {
        Operand::Scalar(0)
    }
}

fn end_row(out: &mut Data, types: &[Operand], first: Operand) -> Result<(), Error>
    ensures { OnOk result (out.new ≡ ending_data types.now first) }
{
    lay_out(out, types)?;
    out.push_two(END, Datum::Operand(first));
    Ok(())
}

fn lay_out(out: &mut Data, types: &[Operand]) -> Result<(), Error>
    ensures { OnOk result (out.new ≡ lay_out_data types.now) }
{
    if types.len() > MAX_TERMS as usize {
        return Err(Error::TooLarge);
    }

    out.clear();
    if types.len() == 0 {
        return Ok(());
    }

    let first = step::LAY_OUT as u64 + 16 * types.len() as u64;
    out.push_all(&[Datum::Number(first), ZERO, ZERO, ZERO]);
    out.push_operands(types);
    Ok(())
}
