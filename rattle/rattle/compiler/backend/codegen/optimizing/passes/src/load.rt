// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a lowered function into the passes' tables.

ghost { from Rattle.mid.specs.Graph use graph as mid };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.o3_graph.specs.Meaning use func_of };
ghost { from Rattle.o3_passes.specs.Internal use FitsTables, HasRows };
ghost { from RattleLemmas.Tests use IsTrue };

use ids::{ATS, Atomic, FNS, MAX_WORDS, Run, Signature, Signatures};
use mid::{BLOCKS, Func, INSTS, LISTS, REGS};
use o3_graph::{Callee, Graph, Target};
use refusal::{Outcome, Refusal};

/// Returns whether the function fits, and is well formed.
pub fn load(graph: &Graph, function: &mut Func, signatures: &mut Signatures) -> bool
    ensures { IsTrue result → Sized function.new × (mid function.new ≡ mid (func_of graph.now)) }
{
    hooks::lowered(graph);
    if !fits(graph) {
        return false;
    }

    load_signatures(graph, signatures);
    load_function(graph, function);
    mid_func::shape::fits(function)
}

/// Why `load` refused the function.
pub fn refusal(graph: &Graph) -> Outcome {
    let why = if fits(graph) && !has_long_signature(graph) {
        Refusal::Internal
    } else {
        Refusal::TooLarge
    };
    Outcome::Refused { why, detail: 0 }
}

fn has_long_signature(graph: &Graph) -> bool {
    let mut longest = graph.parameters.len;
    for callee in &graph.callees {
        longest = longest.max(callee.parameters.len).max(callee.results.len);
    }
    longest as usize > MAX_WORDS
}

fn fits(graph: &Graph) -> bool
    ensures { IsTrue result → FitsTables graph.now }
{
    let longest_list = graph
        .operands
        .len()
        .max(graph.results.len())
        .max(graph.cases.len());

    (graph.blocks.len() <= BLOCKS)
        & (graph.instructions.len() <= INSTS)
        & (longest_list <= LISTS)
        & (graph.classes.len() <= REGS)
        & (graph.callees.len() <= FNS)
        & (graph.locations.len() <= ATS)
}

fn load_function(graph: &Graph, function: &mut Func)
    requires { FitsTables graph.now }
    ensures { HasRows graph.now function.new }
{
    function.nblocks = copy(&mut function.blocks, &graph.blocks);
    function.ninsts = copy(&mut function.insts, &graph.instructions);
    function.noperands = copy(&mut function.operands, &graph.operands);
    function.nresults = copy(&mut function.results, &graph.results);
    function.ncases = copy(&mut function.cases, &graph.cases);
    function.nregs = copy(&mut function.classes, &graph.classes);
    function.params = graph.parameters;
    function.area = graph.area;
    function.full = false;
}

pub(crate) fn copy<Row: Copy>(table: &mut [Row], from: &[Row]) -> usize
    requires { length from.now ≤ length table.old }
    ensures { (result ≡ length from.now) × (take result table.new ≡ from.now) }
{
    table[..from.len()].copy_from_slice(from);
    from.len()
}

fn load_signatures(graph: &Graph, signatures: &mut Signatures)
    requires { FitsTables graph.now }
{
    signatures.nats = copy(&mut signatures.ats, &graph.locations);
    for index in 0..graph.callees.len() {
        signatures.of[index] = signature_of(&graph.callees[index]);
        signatures.leaves[index] = graph.callees[index].leaves;
    }
}

fn signature_of(callee: &Callee) -> Signature {
    Signature {
        params: parameters_of(callee),
        results: callee.results,
        in_line: is_in_line(callee.target),
        step: step_of(callee.target),
    }
}

/// An atomic load takes its address where its result goes, so that it needs no other register.
fn parameters_of(callee: &Callee) -> Run {
    match callee.target {
        Target::Atomic(Atomic::Load | Atomic::LoadAt { .. }) => callee.results,
        _ => callee.parameters,
    }
}

fn is_in_line(target: Target) -> bool {
    !matches!(
        target,
        Target::Symbol(_) | Target::Descriptor | Target::Code
    )
}

fn step_of(target: Target) -> Atomic {
    match target {
        Target::Atomic(step) => step,
        _ => Atomic::None,
    }
}
