// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of callees.

ghost {
  from Rattle.to_mid.specs.Internal.Calls use
    HasFirstRow, HasRow, HasRowAs, IsNumbered, IsNumberedAs, IsRunOf, IsWrittenAs
};
ghost { from Rattle.to_mid.specs.Internal.Calls.Usable use CanGive, CanSend, unusable };
ghost { from Rattle.to_mid.specs.Internal.Code use Nothing, Writes };
ghost { from Rattle.to_mid.specs.Internal.Existing use Calls, Grows, IsSound };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::builder::Builder;
use crate::call::convention::result_locations;
use base::ItemId;
use ids::{At, FnId, MAX_WORDS, Run};
use o3_graph::{Callee, Graph, Target, between, small};
use object::Symbol;
use x64_backend::Passing;

fn symbol_key(target: &Target) -> Option<u128> {
    match target {
        Target::Symbol(symbol) => Some(symbol.key()),
        _ => None,
    }
}

fn list_locations(table: &mut Vec<At>, locations: &[At]) -> Run
    ensures rows { table.new ≡ table.old ++ locations.now }
    ensures run { (result.first ≡ length table.old) × (result.len ≡ length locations.now) }
{
    let first = table.len();
    table.extend_from_slice(locations);
    between(first, table.len())
}

fn is_same_location(first: At, second: At) -> bool
    ensures { IsTrue result → first ≡ second }
{
    match (first, second) {
        (At::Gpr { n }, At::Gpr { n: other }) | (At::Xmm { n }, At::Xmm { n: other }) => n == other,
        (At::Stack { nth }, At::Stack { nth: other }) => nth == other,
        _ => false,
    }
}

fn is_run_of(table: &[At], run: Run, locations: &[At]) -> bool
    requires { run.first + run.len ≤ length table.now }
    ensures { IsTrue result → IsRunOf table.now run locations.now }
{
    let first = run.first as usize;
    if run.len as usize != locations.len() {
        return false;
    }

    let mut index = 0;
    while index < locations.len() {
        if !is_same_location(table[first + index], locations[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn is_same_symbol(first: Target, second: Target) -> bool
    ensures { IsTrue result → first ≡ second }
{
    match (first, second) {
        (Target::Symbol(own), Target::Symbol(other)) => own == other,
        _ => false,
    }
}

fn row(graph: &Graph, id: u32) -> Callee
    requires { id < length graph.now.callees }
    ensures { slice_get graph.now.callees id ≡ Some result }
{
    graph.callees[id as usize]
}

fn is_written(
    graph: &Graph,
    id: u32,
    target: Target,
    parameters: &[At],
    results: &[At],
    leaves: bool,
) -> bool
    requires { unusable graph.now.locations graph.now.callees ≡ 0 }
    ensures { IsTrue result → IsWrittenAs leaves graph.now id target parameters.now results.now }
{
    if id as usize >= graph.callees.len() {
        return false;
    }

    let row = row(graph, id);
    if row.leaves != leaves {
        return false;
    }
    let has_target = is_same_symbol(row.target, target);
    let has_parameters = is_run_of(&graph.locations, row.parameters, parameters);
    let has_results = is_run_of(&graph.locations, row.results, results);
    has_target & has_parameters & has_results
}

/// Calls of one symbol share a number, so that the optimizer sees recursion and common tails.
/// One whose words travel elsewhere gets a number of its own.
pub(crate) fn callee(out: &mut Builder, target: Target, parameters: &[At], results: &[At]) -> FnId
    requires places { CanSend parameters.now × CanGive results.now }
    requires sound { IsSound out.old }
    ensures writes { Writes out.old out.new (HasRow result target parameters.now results.now) }
    ensures number {
        IsNumbered out.old.graph out.new.graph result.id target parameters.now results.now
    }
    ensures exists { Calls out.old out.new }
{
    callee_as(out, target, parameters, results, false)
}

/// The calls that leave the area to the callee have a number apart from the others'.
pub(crate) fn callee_as(
    out: &mut Builder,
    target: Target,
    parameters: &[At],
    results: &[At],
    leaves: bool,
) -> FnId
    requires places { CanSend parameters.now × CanGive results.now }
    requires sound { IsSound out.old }
    ensures writes {
        Writes out.old out.new (HasRowAs leaves result target parameters.now results.now)
    }
    ensures number {
        IsNumberedAs leaves out.old.graph out.new.graph result.id target parameters.now results.now
    }
    ensures exists { Calls out.old out.new }
{
    let id = small(out.graph.callees.len());
    let known = remember(out, target, id, leaves);
    if is_written(&out.graph, known, target, parameters, results, leaves) {
        return FnId { id: known };
    }
    add_callee(out, target, parameters, results, leaves);
    FnId { id }
}

/// Whether this is the function that is being lowered.
pub(crate) fn is_first(out: &Builder, target: Target) -> bool {
    match symbol_key(&target) {
        Some(key) => matches!(out.callees.get(&key), Some(&0)),
        None => false,
    }
}

/// The function itself is callee 0.
pub(crate) fn add_first_callee(out: &mut Builder, id: ItemId, parameters: &[At], passing: Passing)
    requires { (out.old.graph.callees ≡ []) × CanSend parameters.now × IsSound out.old }
    ensures value { Writes out.old out.new (HasFirstRow id parameters.now passing) }
    ensures exists { Calls out.old out.new }
{
    callee(
        out,
        Target::Symbol(Symbol::Function(id)),
        parameters,
        &result_locations(passing),
    );
}

/// Gives a symbol's number, which is this one if it had none.
fn remember(out: &mut Builder, target: Target, id: u32, leaves: bool) -> u32
    ensures value { out.new ≡ record out.old { callees = out.new.callees } }
    ensures exists { Grows out.old out.new }
{
    if let Some(plain) = symbol_key(&target) {
        let key = if leaves { !plain } else { plain };
        if let Some(&known) = out.callees.get(&key) {
            return known;
        }
        out.callees.insert(key, id);
    }
    id
}

fn add_callee(out: &mut Builder, target: Target, parameters: &[At], results: &[At], leaves: bool)
    requires { CanSend parameters.now × CanGive results.now }
    ensures writes { Writes out.old out.new Nothing }
    ensures row {
        IsWrittenAs leaves out.new.graph
          (length out.old.graph.callees)
          target parameters.now results.now
    }
    ensures count { length out.new.graph.callees ≡ length out.old.graph.callees + 1 }
    ensures exists { Calls out.old out.new }
{
    let callee = Callee {
        target,
        parameters: list_locations(&mut out.graph.locations, parameters),
        results: list_locations(&mut out.graph.locations, results),
        leaves,
    };
    out.graph.callees.push(callee);
}

pub(crate) fn has_long_row(graph: &Graph) -> bool {
    if graph.parameters.len as usize > MAX_WORDS {
        return true;
    }
    for &callee in &graph.callees {
        if callee.parameters.len as usize > MAX_WORDS {
            return true;
        }
    }
    false
}
