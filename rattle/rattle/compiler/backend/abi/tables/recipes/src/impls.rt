// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's recipe.

ghost { from Rattle.recipes.specs.Drafts use with_head };
ghost {
  from Rattle.recipes.specs.Items use
    AddsConstant, AddsMethod, AddsPart, EndsMethod, IsInScope, argument_data, constant_data
};
ghost { from Rattle.recipes.specs.Loops use Repeats };
ghost { from Rattle.recipes.specs.Order use IsOrdered };
ghost { from Rattle.recipes.specs.Recipes use IsRecipeOfImpl };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::Error;
use crate::data::{Data, Datum, Operand, Reference};
use crate::format::{CONST_PARAMETER, FORWARDED, IMPL_KIND, IN_STATIC};
use crate::graph::{Graph, Operation};
use crate::scratch::{Planning, Scratch};
use crate::sections::{END, Sections, plan_one};
use crate::writer::Written;
use base::ItemId;
use mir::{Impl, ImplConstant, List, Method, TermIndex, Ty};

pub fn impl_recipe(item: &Impl<'_>, scratch: &mut Scratch) -> Result<Written, Error>
    ensures { IfOk result (IsRecipeOfImpl item.now) }
{
    let Scratch {
        graph,
        sections,
        planning,
    } = scratch;
    graph.start(&item.generics, 0)?;
    let (parts, methods, constants) = (item.parts.len(), item.methods.len(), item.constants.len());

    sections.start(parts);
    add_parts(sections, graph, item.parts.clone(), planning)?;
    add_methods(sections, graph, item.methods.clone(), planning)?;
    add_constants(
        sections,
        item.generics.parameter_count,
        item.constants.clone(),
    )?;

    let word_count = sections.word_count();
    sections.finish(&[
        Datum::Number(IMPL_KIND as u64),
        Datum::Number(item.generics.parameter_count as u64),
        Datum::Number(word_count as u64),
        Datum::Number(parts as u64),
        Datum::Number(methods as u64),
        Datum::Number(constants as u64),
    ])
}

fn add_parts(
    sections: &mut Sections,
    graph: &Graph,
    items: List<'_, TermIndex>,
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.now }
    ensures { OnOk result (Repeats (AddsPart graph.now) sections.old items sections.new) }
{
    for item in items {
        add_part(sections, graph, item, planning)?;
    }
    Ok(())
}

fn add_part(
    sections: &mut Sections,
    graph: &Graph,
    term: TermIndex,
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.now }
    ensures { OnOk result (AddsPart graph.now sections.old term sections.new) }
{
    let (plan, first) = (&mut planning.plan, sections.word_count());
    let operand = plan_one(graph, Ty::Term(term), first, plan, &mut planning.work)?;
    let place = sections.add_plan(plan, &[END, Datum::Operand(operand)]);
    sections.push_head(&[Datum::Position(place)]);
    Ok(())
}

fn add_methods(
    sections: &mut Sections,
    graph: &Graph,
    items: List<'_, Method<'_>>,
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.now }
    ensures { OnOk result (Repeats (AddsMethod graph.now) sections.old items sections.new) }
{
    for item in items {
        add_method(sections, graph, &item, planning)?;
    }
    Ok(())
}

fn add_method(
    sections: &mut Sections,
    graph: &Graph,
    method: &Method<'_>,
    planning: &mut Planning,
) -> Result<(), Error>
    requires { IsOrdered graph.now }
    ensures { OnOk result (AddsMethod graph.now sections.old method.now sections.new) }
{
    let Planning {
        plan,
        work,
        values,
        operands,
        data: ending,
        ..
    } = planning;
    graph.terms(method.arguments.clone(), values)?;
    let first = sections.word_count();
    plan.make(graph.nodes(), values.as_slice(), &[], first, work)?;
    plan.operands(work.cells(), values.as_slice(), operands);

    end_method(ending, method.function, operands.as_slice())?;
    let place = sections.add_plan(plan, ending.as_slice());
    sections.push_head(&[Datum::Position(place)]);
    Ok(())
}

fn end_method(out: &mut Data, function: ItemId, arguments: &[Operand]) -> Result<(), Error>
    ensures { OnOk result (EndsMethod function arguments.now out.new) }
{
    let (operation, unused) = (Operation::Function(function), Operand::Scalar(0));
    out.clear();
    out.push(END);
    out.push_step(operation, Datum::Number(0), unused, arguments, &[])
}

fn add_constants(
    sections: &mut Sections,
    count: u32,
    items: List<'_, ImplConstant>,
) -> Result<(), Error>
    ensures { OnOk result (Repeats (AddsConstant count) sections.old items sections.new) }
{
    for item in items {
        add_constant(sections, count, item)?;
    }
    Ok(())
}

/// The impl has `count` parameters.
fn add_constant(sections: &mut Sections, count: u32, constant: ImplConstant) -> Result<(), Error>
    ensures { OnOk result (AddsConstant count sections.old constant sections.new) }
{
    if !is_in_scope(constant, count) {
        return Err(Error::TermOutOfScope);
    }
    push_constant(sections, constant);
    Ok(())
}

fn is_in_scope(constant: ImplConstant, count: u32) -> bool
    ensures { result ≡ true → IsInScope count constant }
{
    match constant {
        ImplConstant::InStatic(_) => true,
        ImplConstant::Forwarded(parameter, _, _) => parameter < count,
        ImplConstant::ConstParameter(parameter) => parameter < count,
    }
}

fn push_constant(sections: &mut Sections, constant: ImplConstant)
    ensures { sections.new ≡ with_head sections.old (constant_data constant) }
{
    match constant {
        ImplConstant::InStatic(id) => sections.push_head(&[
            Datum::Number(IN_STATIC as u64),
            Datum::Distance(Reference::Static(id)),
        ]),
        ImplConstant::Forwarded(parameter, _, index) => {
            add_from_argument(sections, FORWARDED, parameter, index)
        }
        ImplConstant::ConstParameter(parameter) => {
            add_from_argument(sections, CONST_PARAMETER, parameter, 0)
        }
    }
}

fn add_from_argument(sections: &mut Sections, form: u16, parameter: u32, index: u32)
    ensures { sections.new ≡ with_head sections.old (argument_data form parameter index) }
{
    sections.push_head(&[
        Datum::Number(form as u64),
        Datum::Number(parameter as u64),
        Datum::Number(index as u64),
        Datum::Number(0),
        Datum::Number(0),
    ]);
}
