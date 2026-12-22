// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the passes were told the truth about each call.

ghost { from Rattle.abi_theory.specs.Signed use places_at, places_by, where_of };
ghost { from Rattle.ids.specs.Rows use rows as rows_of };
ghost { from Rattle.ids.specs.TheConstants use FNS };
ghost { from Rattle.ids.types use At as Location };
ghost { from Rattle.o3_emission.specs.Rewritten use Receives, where_of as where_of_place };
ghost {
  from Rattle.o3_emit.specs.Internal use
    AreSeen, CallsMatch, HasOwnRow, HasPlaces, HasRows, IsInside, IsKnown, IsMatched, IsNamed,
    IsRow, IsSameStep, LinesMatch, is_gpr, signature_at
};
ghost { from Rattle.o3_graph.specs.Meaning use action_of, callee_in, names_of, place_of };
ghost { from Rattle.o3_interface.specs.Names use gives_up, is_jump };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_x64_low.specs.Low use graph as low };
ghost { from Rattle.x64_layout_theory.specs.Laid use Each };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::first;
use ids::{At, Atomic, FNS, FnId, Run, Signature, Signatures};
use o3_graph::{Callee, Graph, Target};
use object::Symbol;
use wide_x64_low::{Func, Inst};
use x64_asm::Item;

/// The row that says where the function's own words travel.
const OWN: FnId = FnId { id: 0 };

const SCRATCH: u8 = 0;

const STACK_POINTER: u8 = 4;

pub fn row(graph: &Graph, id: FnId) -> Option<&Callee>
    ensures { IsRow graph.now id.id (option_copied result) }
{
    graph.callees.get(id.id as usize)
}

fn signature(signatures: &Signatures, id: FnId) -> Signature
    requires { id.id < FNS }
    ensures value { result ≡ signature_at signatures.now id.id }
    ensures places {
        record (places_at signatures.now id.id) { leaves = false } ≡ places_by signatures.now result
    }
{
    signatures.of[id.id as usize]
}

fn is_inside(run: Run, table: &[At]) -> bool
    ensures { IsTrue result → IsInside run table.now }
{
    run.first as usize + run.len as usize <= table.len()
}

fn rows(table: &[At], run: Run) -> &[At]
    requires { IsInside run table.now }
    ensures { result.now ≡ rows_of table.now run }
{
    let start = run.first as usize;
    &table[start..start + run.len as usize]
}

/// The callee's row, if both tables have the callee and its places.
fn listed<'a>(graph: &'a Graph, signatures: &Signatures, id: FnId) -> Option<&'a Callee>
    ensures { IfSome result λ it. HasRows graph.now signatures.now id.id it.now }
{
    if id.id as usize >= FNS {
        return None;
    }
    let callee = row(graph, id)?;
    let signature = signature(signatures, id);

    let is_listed = is_inside(callee.parameters, &graph.locations)
        && is_inside(callee.results, &graph.locations)
        && is_inside(signature.params, &signatures.ats)
        && is_inside(signature.results, &signatures.ats);
    if is_listed { Some(callee) } else { None }
}

fn is_register(location: At, number: u8) -> bool
    ensures { result ≡ is_gpr number location }
{
    match location {
        At::Gpr { n } => n == number,
        At::Xmm { .. } | At::Stack { .. } => false,
    }
}

fn has_register(locations: &[At], number: u8) -> bool
    ensures { IsFalse result → Each (λ it. is_gpr number it ≡ false) locations.now }
{
    for &location in locations {
        if is_register(location, number) {
            return true;
        }
    }
    false
}

fn is_same(first: At, second: At) -> bool
    ensures { IsTrue result → where_of second ≡ where_of_place (place_of first) }
{
    match (first, second) {
        (At::Gpr { n }, At::Gpr { n: other }) => n == other && n < 16,
        (At::Xmm { n }, At::Xmm { n: other }) => n == other && n < 8,
        (At::Stack { nth }, At::Stack { nth: other }) => nth == other,
        _ => false,
    }
}

fn are_seen(real: &[At], seen: &[At]) -> bool
    ensures { IsTrue result → AreSeen real.now seen.now }
{
    if real.len() != seen.len() {
        return false;
    }
    for index in 0..real.len() {
        if !is_same(real[index], seen[index]) {
            return false;
        }
    }
    true
}

fn has_places(graph: &Graph, signatures: &Signatures, id: FnId, callee: &Callee) -> bool
    requires { HasRows graph.now signatures.now id.id callee.now }
    ensures { IsTrue result → HasPlaces graph.now signatures.now id.id callee.now }
{
    let signature = signature(signatures, id);
    let parameters = rows(&graph.locations, callee.parameters);
    let seen_parameters = rows(&signatures.ats, signature.params);
    let results = rows(&graph.locations, callee.results);
    let seen_results = rows(&signatures.ats, signature.results);

    are_seen(parameters, seen_parameters) && are_seen(results, seen_results)
}

fn are_registers(graph: &Graph, run: Run, numbers: &[u8]) -> bool
    requires { IsInside run graph.now.locations }
    ensures { IsTrue result → rows_of graph.now.locations run ≡ map Location.Gpr numbers.now }
{
    let locations = rows(&graph.locations, run);
    if locations.len() != numbers.len() {
        return false;
    }
    for index in 0..numbers.len() {
        if !is_register(locations[index], numbers[index]) {
            return false;
        }
    }
    true
}

fn is_same_step(step: Atomic, other: Atomic) -> bool
    ensures { IsTrue result → IsSameStep step other }
{
    match (step, other) {
        (Atomic::Load, Atomic::Load) => true,
        (Atomic::LoadAt { w }, Atomic::LoadAt { w: other })
        | (Atomic::AddAt { w }, Atomic::AddAt { w: other })
        | (Atomic::SwapAt { w }, Atomic::SwapAt { w: other })
        | (Atomic::CompareSwapAt { w }, Atomic::CompareSwapAt { w: other }) => {
            support::word::bytes(w) == support::word::bytes(other)
        }
        _ => false,
    }
}

fn matches(graph: &Graph, signatures: &Signatures, id: FnId) -> bool
    ensures { IsTrue result → IsMatched graph.now signatures.now id.id }
{
    let Some(callee) = listed(graph, signatures, id) else {
        return false;
    };
    let step = signature(signatures, id).step;
    if let Target::Atomic(own) = callee.target {
        return is_same_step(own, step);
    }
    if !has_places(graph, signatures, id, callee) {
        return false;
    }

    let is_plain = matches!(step, Atomic::None);
    match callee.target {
        Target::Symbol(_) | Target::Descriptor | Target::Code => is_plain,
        Target::Atomic(_) => false,
        Target::ReleaseStore(_) => {
            is_plain
                && are_registers(graph, callee.parameters, &[7, 6])
                && are_registers(graph, callee.results, &[])
        }
        Target::ThreadOffset => is_plain && are_registers(graph, callee.results, &[0]),
        Target::Opaque | Target::Pause => is_plain && are_registers(graph, callee.results, &[]),
    }
}

fn leaves_the_function(target: Target) -> bool
    ensures { result ≡ is_jump (action_of target) }
{
    matches!(
        target,
        Target::Symbol(_) | Target::Descriptor | Target::Code
    )
}

fn gives_up(callee: &Callee) -> bool
    ensures { (graph : _) → result ≡ gives_up (callee_in graph (some callee.now)) }
{
    callee.leaves && matches!(callee.target, Target::Symbol(Symbol::Function(_)))
}

/// Whether the passes were told that the call gives up the area.
fn leaves(signatures: &Signatures, id: FnId) -> bool
    requires { id.id < FNS }
    ensures { result ≡ (places_at signatures.now id.id).leaves }
{
    signatures.leaves[id.id as usize]
}

/// Whether the passes also knew which registers the call keeps.
fn is_known(graph: &Graph, signatures: &Signatures, id: FnId) -> bool
    ensures { IsTrue result → IsKnown graph.now signatures.now id.id }
{
    let Some(callee) = listed(graph, signatures, id) else {
        return false;
    };
    signature(signatures, id).in_line != leaves_the_function(callee.target)
        && (gives_up(callee) || !leaves(signatures, id))
        && matches(graph, signatures, id)
}

fn lines_match(graph: &Graph, signatures: &Signatures, lines: &[Inst]) -> bool
    ensures { IsTrue result → LinesMatch graph.now signatures.now lines.now }
{
    for line in lines {
        if let Inst::Call { callee } = line {
            if !is_known(graph, signatures, *callee) {
                return false;
            }
        }
    }
    true
}

pub fn calls_match(graph: &Graph, signatures: &Signatures, function: &Func) -> bool
    requires { Sized function.now }
    ensures { IsTrue result → CallsMatch graph.now signatures.now (low function.now) }
{
    let table: &[Inst] = &function.insts;
    for block in first(&function.blocks, function.nblocks) {
        let start = block.insts.first as usize;
        let Some(lines) = table.get(start..start + block.insts.len as usize) else {
            return false;
        };
        if !lines_match(graph, signatures, lines) {
            return false;
        }
    }
    true
}

fn is_named(graph: &Graph, item: &Item) -> bool
    ensures { IsTrue result → IsNamed graph.now item.now }
{
    match item {
        Item::Address { at, .. } => *at as usize <= graph.symbols.len(),
        _ => true,
    }
}

/// Whether the table has each symbol that layout's items name.
pub fn are_named(graph: &Graph, items: &[Item]) -> bool
    ensures { IsTrue result → Each (IsNamed graph.now) items.now }
{
    for item in items {
        if !is_named(graph, item) {
            return false;
        }
    }
    true
}

pub fn receives(graph: &Graph, signatures: &Signatures, id: FnId) -> bool
    ensures has_row { IsTrue result → HasOwnRow graph.now }
    ensures receives {
        IsTrue result → Receives (names_of graph.now) (places_at signatures.now id.id)
    }
{
    if id.id != OWN.id {
        return false;
    }
    let Some(own) = listed(graph, signatures, id) else {
        return false;
    };
    let parameters = rows(&graph.locations, own.parameters);

    if !has_places(graph, signatures, id, own) || has_register(parameters, STACK_POINTER) {
        return false;
    }
    !has_register(parameters, SCRATCH)
}
