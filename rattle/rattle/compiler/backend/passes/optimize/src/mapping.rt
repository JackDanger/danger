// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a leaf, with its operands, locals, types and terms replaced.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost {
  from Rattle.mir.specs.Meaning use
    function_ref_of, generic_arg_of, intrinsic_of, operand_of, place_of, project, rvalue_of, ty_of
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    ArgumentIn, CalleeIn, Given, HasArity, IntrinsicIn, OperandIn, PlaceIn, Reading, Retypes,
    RvalueIn, StatementIn, StaysTyped, StepIn, StillReads, TypeIn, Typing, reads_none, untyped
};
ghost { from Rattle.mir_optimizer.specs.Promote.Reading use step_operands, tables_in };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    Bounded, CalleeNames, IsAllowed, IsSteady, NamesOnly, PlaceNames, RvalueNames, Scoping,
    StaysScoped, allowed, below, unscoped
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit, ExitsAs };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Known, no_terms };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Walking use
    IsLeaf, Maps, MapsLeaf, Shows, Wrote, no_worlds
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost {
  from RattleMirOptimizer.Matching use
    Pairs, SameArgument, SameCallee, SameIntrinsic, SamePlace, SameRvalue
};
ghost { from RattleMirOptimizer.Promote.Reads use table_operands };
ghost { from std.List use List as Items, map as each };

mod vectors;

use crate::writer::Writer;
use mir::{
    FunctionRef, GenericArg, Intrinsic, List, Local, Operand, Place, Projection, Rvalue, Statement,
    TermIndex, Ty,
};
use vectors::map_vector;

pub trait Mapping {
    ghost maps: { Maps Self } = {
        record { worlds = no_worlds Self; matching = λ w. absurd w; Locals = λ w. absurd w }
    };

    ghost table: { Self → Known } = { λ _. no_terms };

    ghost scoping: { Scoping Self } = { unscoped Self };

    ghost reading: { Reading Self } = { reads_none Self };

    ghost typing: { Typing Self } = { untyped Self };

    fn operand(&mut self, operand: Operand) -> Operand
        requires sound { scoping.IsSound self.old }
        requires names { IsAllowed (allowed scoping self.old) (operand_of operand) }
        requires typed { Given reading self.old λ count. OperandIn count (operand_of operand) }
        ensures learns {
            Shows maps.worlds self.old self.new
              λ w. (maps.matching w).Operands (operand_of operand) (operand_of result)
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room {
            Bounded scoping self.old self.new λ count. IsAllowed (below count) (operand_of result)
        }
        ensures reads { StillReads reading self.old self.new }
        ensures typed {
            Retypes typing self.old self.new
              λ from to. OperandIn from (operand_of operand) → OperandIn to (operand_of result)
        };

    /// A local that is assigned.
    fn local(&mut self, local: Local) -> Local
        requires sound { scoping.IsSound self.old }
        requires names { allowed scoping self.old local }
        ensures learns { Shows maps.worlds self.old self.new λ w. maps.Locals w local result }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new λ count. result < count }
        ensures reads { StillReads reading self.old self.new }
        ensures typed { Retypes typing self.old self.new λ _ _. ⊤ };

    fn ty(&mut self, ty: Ty) -> Ty
        requires sound { scoping.IsSound self.old }
        requires typed { Given reading self.old λ count. TypeIn count (ty_of ty) }
        ensures learns {
            Shows maps.worlds self.old self.new
              λ w. (maps.matching w).Types (ty_of ty) (ty_of result)
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new λ _. ⊤ }
        ensures reads { StillReads reading self.old self.new }
        ensures typed {
            Retypes typing self.old self.new
              λ from to. TypeIn from (ty_of ty) → TypeIn to (ty_of result)
        };

    fn term(&mut self, index: TermIndex) -> TermIndex
        requires sound { scoping.IsSound self.old }
        requires typed { Given reading self.old λ count. index < count }
        ensures learns {
            Shows maps.worlds self.old self.new λ w. (maps.matching w).Terms index result
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new λ _. ⊤ }
        ensures reads { StillReads reading self.old self.new }
        ensures typed { Retypes typing self.old self.new λ from to. index < from → result < to };

    /// Sees each place, before it is mapped.
    fn notice(&mut self, _place: &Place<'_>)
        requires sound { scoping.IsSound self.old }
        requires typed { Given reading self.old λ count. PlaceIn count (place_of _place.now) }
        ensures learns { Shows maps.worlds self.old self.new λ _. ⊤ }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new λ _. ⊤ }
        ensures reads { StillReads reading self.old self.new }
        ensures typed { Retypes typing self.old self.new λ _ _. ⊤ }
    {}
}

pub fn map_leaf<M: Mapping>(leaf: Statement<'_>, map: &mut M, out: &mut Writer)
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf) }
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { NamesOnly (allowed M-Mapping.scoping map.old) (statement_of leaf) }
    requires typed { Given M-Mapping.reading map.old λ count. StatementIn count (statement_of leaf) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          Wrote out.old out.new
            (MapsLeaf (M-Mapping.maps.matching w) (M-Mapping.maps.Locals w) (statement_of leaf))
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room { Bounded M-Mapping.scoping map.old map.new (StaysScoped out.old out.new) }
    ensures tame { ExitsAs out.old out.new (statement_of leaf) }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new
          λ from to. StatementIn from (statement_of leaf) → StaysTyped out.old out.new to
    }
{
    match leaf {
        Statement::Assign(target, rvalue) => {
            let target = map.local(target);
            map_rvalue(target, rvalue, map, out);
        }
        Statement::Store(place, value) => {
            let place = map_place(place, map, &mut out.projections);
            out.body.push(&Statement::Store(place, map.operand(value)));
        }
        Statement::Bulk(target, op, operands) => {
            let operands = map_operands(operands, map, &mut out.operands);
            out.body
                .push(&Statement::Bulk(map.local(target), op, operands));
        }
        Statement::Vector(target, operation) => {
            let operation = map_vector(operation, map, &mut out.operands);
            out.body
                .push(&Statement::Vector(map.local(target), operation));
        }
        Statement::Call(target, callee, operands) => {
            map_call(map.local(target), callee, operands, map, out)
        }
        Statement::Return(value) => out.push(&Statement::Return(map.operand(value))),
        Statement::Exit(levels) => out.push(&Statement::Exit(levels)),
        Statement::Abort(kind) => out.push(&Statement::Abort(kind)),
        Statement::Unreachable => out.push(&Statement::Unreachable),
        Statement::Label(_) => {}
        _ => unreachable!(),
    }
}

/// Calls the mapped callee, and assigns its result to `target`.
pub fn map_call<M: Mapping>(
    target: Local,
    callee: FunctionRef<'_>,
    operands: List<'_, Operand>,
    map: &mut M,
    out: &mut Writer,
)
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names {
        CalleeNames (allowed M-Mapping.scoping map.old) (function_ref_of callee)
        × All (IsAllowed (allowed M-Mapping.scoping map.old)) (each operand_of operands)
    }
    requires typed {
        Given M-Mapping.reading map.old λ count.
          CalleeIn count (function_ref_of callee) × All (OperandIn count) (each operand_of operands)
    }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          (name : Syntax.FunctionRef) × (mapped : Items Syntax.Operand) × Writes out.old out.new
            (Syntax.call target name mapped ⨾ skip)
          × SameCallee (M-Mapping.maps.matching w) (function_ref_of callee) name
          × Pairs (M-Mapping.maps.matching w).Operands (each operand_of operands) mapped
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. target < count → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          CalleeIn from (function_ref_of callee)
            × All (OperandIn from) (each operand_of operands)
          → StaysTyped out.old out.new to
    }
{
    let name = map_callee(callee, map, &mut out.arguments);
    let mapped = map_operands(operands, map, &mut out.operands);
    out.body.push(&Statement::Call(target, name, mapped));
}

/// Assigns the mapped rvalue to `target`.
pub fn map_rvalue<M: Mapping>(target: Local, rvalue: Rvalue<'_>, map: &mut M, out: &mut Writer)
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { RvalueNames (allowed M-Mapping.scoping map.old) (rvalue_of rvalue) }
    requires typed { Given M-Mapping.reading map.old λ count. RvalueIn count (rvalue_of rvalue) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          (mapped : Syntax.Rvalue) × Writes out.old out.new (Syntax.assign target mapped ⨾ skip)
          × SameRvalue (M-Mapping.maps.matching w) (rvalue_of rvalue) mapped
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. target < count → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new
          λ from to. RvalueIn from (rvalue_of rvalue) → StaysTyped out.old out.new to
    }
{
    match rvalue {
        Rvalue::Operand(a) => out.assign(target, Rvalue::Operand(map.operand(a))),
        Rvalue::Unary(op, ty, a) => {
            out.assign(target, Rvalue::Unary(op, map.ty(ty), map.operand(a)))
        }
        Rvalue::Binary(op, ty, a, b) => out.assign(
            target,
            Rvalue::Binary(op, map.ty(ty), map.operand(a), map.operand(b)),
        ),
        Rvalue::MulAdd(mode, ty, a, b, c) => out.assign(
            target,
            Rvalue::MulAdd(
                mode,
                map.ty(ty),
                map.operand(a),
                map.operand(b),
                map.operand(c),
            ),
        ),
        Rvalue::Cast(from, to, a) => out.assign(
            target,
            Rvalue::Cast(map.ty(from), map.ty(to), map.operand(a)),
        ),
        Rvalue::TruncatingCast(from, to, a) => out.assign(
            target,
            Rvalue::TruncatingCast(map.ty(from), map.ty(to), map.operand(a)),
        ),
        Rvalue::SaturatingCast(from, to, a) => out.assign(
            target,
            Rvalue::SaturatingCast(map.ty(from), map.ty(to), map.operand(a)),
        ),
        Rvalue::BitCast(from, to, a) => out.assign(
            target,
            Rvalue::BitCast(map.ty(from), map.ty(to), map.operand(a)),
        ),
        Rvalue::RoundingCast(mode, from, to, a) => out.assign(
            target,
            Rvalue::RoundingCast(mode, map.ty(from), map.ty(to), map.operand(a)),
        ),
        Rvalue::ChooseBits(format, a) => {
            out.assign(target, Rvalue::ChooseBits(format, map.operand(a)))
        }
        Rvalue::Extract(a, variant, index) => {
            out.assign(target, Rvalue::Extract(map.operand(a), variant, index))
        }
        Rvalue::VariantOf(a) => out.assign(target, Rvalue::VariantOf(map.operand(a))),
        Rvalue::SizeOf(ty) => out.assign(target, Rvalue::SizeOf(map.ty(ty))),
        Rvalue::AlignOf(ty) => out.assign(target, Rvalue::AlignOf(map.ty(ty))),
        Rvalue::SizeFrom(first) => out.assign(target, Rvalue::SizeFrom(map_argument(first, map))),
        Rvalue::AlignFrom(first) => out.assign(target, Rvalue::AlignFrom(map_argument(first, map))),
        Rvalue::IsSame(first, second) => out.assign(
            target,
            Rvalue::IsSame(map_argument(first, map), map_argument(second, map)),
        ),
        Rvalue::ConstValue(term) => out.assign(target, Rvalue::ConstValue(map.term(term))),
        Rvalue::TablePointer(term) => out.assign(target, Rvalue::TablePointer(map.term(term))),
        Rvalue::CFunctionPointer(id) => out.assign(target, Rvalue::CFunctionPointer(id)),
        Rvalue::StaticPointer(id) => out.assign(target, Rvalue::StaticPointer(id)),
        Rvalue::ThreadLocalPointer(id) => out.assign(target, Rvalue::ThreadLocalPointer(id)),
        Rvalue::Construct(ty, variant, fields) => {
            let (ty, fields) = (map.ty(ty), map_operands(fields, map, &mut out.operands));
            out.body.push(&Statement::Assign(target, Rvalue::Construct(ty, variant, fields)));
        }
        Rvalue::Load(place) => {
            let place = map_place(place, map, &mut out.projections);
            out.body
                .push(&Statement::Assign(target, Rvalue::Load(place)));
        }
        Rvalue::AddressOf(place) => {
            let place = map_place(place, map, &mut out.projections);
            out.body
                .push(&Statement::Assign(target, Rvalue::AddressOf(place)));
        }
        Rvalue::VariantAt(place) => {
            let place = map_place(place, map, &mut out.projections);
            out.body
                .push(&Statement::Assign(target, Rvalue::VariantAt(place)));
        }
        Rvalue::FunctionPointer(callee) => {
            let callee = map_callee(callee, map, &mut out.arguments);
            out.body.push(&Statement::Assign(target, Rvalue::FunctionPointer(callee)));
        }
        Rvalue::Intrinsic(intrinsic, operands) => {
            let intrinsic = map_intrinsic(intrinsic, map);
            let operands = map_operands(operands, map, &mut out.operands);
            out.body.push(&Statement::Assign(target, Rvalue::Intrinsic(intrinsic, operands)));
        }
    }
}

pub fn map_operands<'b, M: Mapping>(
    mut operands: List<'_, Operand>,
    map: &mut M,
    buffer: &'b mut Vec<Operand>,
) -> List<'b, Operand>
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { All (IsAllowed (allowed M-Mapping.scoping map.old)) (each operand_of operands) }
    requires typed {
        Given M-Mapping.reading map.old λ count. All (OperandIn count) (each operand_of operands)
    }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          Pairs
            (M-Mapping.maps.matching w).Operands
            (each operand_of operands)
            (each operand_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (each operand_of result)
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          All (OperandIn from) (each operand_of operands)
          → All (OperandIn to) (each operand_of result)
    }
    ensures count { length result ≡ length operands }
{
    buffer.clear();
    while let Some(operand) = operands.next() {
        buffer.push(map.operand(operand));
    }
    List::new(buffer.as_slice())
}

pub fn map_projection<M: Mapping>(projection: Projection, map: &mut M) -> Projection
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { All (IsAllowed (allowed M-Mapping.scoping map.old)) (step_operands projection) }
    requires typed { Given M-Mapping.reading map.old λ count. StepIn count projection }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w. (p q : Syntax.Place)
          → SamePlace (M-Mapping.maps.matching w) p q
          → SamePlace (M-Mapping.maps.matching w) (project p [ projection ]) (project q [ result ])
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (step_operands result)
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to. StepIn from projection → StepIn to result
    }
{
    match projection {
        Projection::Element(index) => Projection::Element(map.operand(index)),
        Projection::Further(count) => Projection::Further(map.operand(count)),
        other => other,
    }
}

fn map_place<'b, M: Mapping>(
    place: Place<'_>,
    map: &mut M,
    buffer: &'b mut Vec<Projection>,
) -> Place<'b>
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { PlaceNames (allowed M-Mapping.scoping map.old) (place_of place) }
    requires typed { Given M-Mapping.reading map.old λ count. PlaceIn count (place_of place) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new
          λ w. SamePlace (M-Mapping.maps.matching w) (place_of place) (place_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new λ count. PlaceNames (below count) (place_of result)
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new
          λ from to. PlaceIn from (place_of place) → PlaceIn to (place_of result)
    }
{
    map.notice(&place);
    buffer.clear();
    let mut projections = place.projections.clone();
    while let Some(projection) = projections.next() {
        buffer.push(map_projection(projection, map));
    }
    Place {
        pointer: map.operand(place.pointer),
        ty: map.ty(place.ty),
        projections: List::new(buffer.as_slice()),
    }
}

fn map_callee<'b, M: Mapping>(
    callee: FunctionRef<'_>,
    map: &mut M,
    buffer: &'b mut Vec<GenericArg>,
) -> FunctionRef<'b>
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { CalleeNames (allowed M-Mapping.scoping map.old) (function_ref_of callee) }
    requires typed { Given M-Mapping.reading map.old λ count. CalleeIn count (function_ref_of callee) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          SameCallee (M-Mapping.maps.matching w) (function_ref_of callee) (function_ref_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. CalleeNames (below count) (function_ref_of result)
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          CalleeIn from (function_ref_of callee) → CalleeIn to (function_ref_of result)
    }
{
    match callee {
        FunctionRef::Function(id, arguments) => {
            FunctionRef::Function(id, map_arguments(arguments, map, buffer))
        }
        FunctionRef::Method(witness, trait_id, index, arguments) => {
            let witness = map_argument(witness, map);
            FunctionRef::Method(
                witness,
                trait_id,
                index,
                map_arguments(arguments, map, buffer),
            )
        }
        FunctionRef::Indirect(pointer) => FunctionRef::Indirect(map.operand(pointer)),
        FunctionRef::IndirectC(pointer) => FunctionRef::IndirectC(map.operand(pointer)),
    }
}

fn map_arguments<'b, M: Mapping>(
    mut arguments: List<'_, GenericArg>,
    map: &mut M,
    buffer: &'b mut Vec<GenericArg>,
) -> List<'b, GenericArg>
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names {
        All (IsAllowed (allowed M-Mapping.scoping map.old)) (tables_in (each generic_arg_of arguments))
    }
    requires typed {
        Given M-Mapping.reading map.old λ count. All (ArgumentIn count) (each generic_arg_of arguments)
    }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          Pairs
            (SameArgument (M-Mapping.maps.matching w))
            (each generic_arg_of arguments)
            (each generic_arg_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (tables_in (each generic_arg_of result))
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          All (ArgumentIn from) (each generic_arg_of arguments)
          → All (ArgumentIn to) (each generic_arg_of result)
    }
{
    buffer.clear();
    while let Some(argument) = arguments.next() {
        buffer.push(map_argument(argument, map));
    }
    List::new(buffer.as_slice())
}

fn map_argument<M: Mapping>(argument: GenericArg, map: &mut M) -> GenericArg
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names {
        All (IsAllowed (allowed M-Mapping.scoping map.old)) (table_operands (generic_arg_of argument))
    }
    requires typed { Given M-Mapping.reading map.old λ count. ArgumentIn count (generic_arg_of argument) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new
          λ w. SameArgument (M-Mapping.maps.matching w) (generic_arg_of argument) (generic_arg_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (table_operands (generic_arg_of result))
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          ArgumentIn from (generic_arg_of argument) → ArgumentIn to (generic_arg_of result)
    }
{
    match argument {
        GenericArg::Known(index) => GenericArg::Known(map.term(index)),
        GenericArg::FromTable(table) => GenericArg::FromTable(map.operand(table)),
        GenericArg::TablePart(table, index) => GenericArg::TablePart(map.operand(table), index),
    }
}

fn map_intrinsic<'b, M: Mapping>(intrinsic: Intrinsic<'b>, map: &mut M) -> Intrinsic<'b>
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires typed { Given M-Mapping.reading map.old λ count. IntrinsicIn count (intrinsic_of intrinsic) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          SameIntrinsic (M-Mapping.maps.matching w) (intrinsic_of intrinsic) (intrinsic_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room { Bounded M-Mapping.scoping map.old map.new λ _. ⊤ }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          IntrinsicIn from (intrinsic_of intrinsic) → IntrinsicIn to (intrinsic_of result)
    }
    ensures arity {
        (operands : ℕ)
        → HasArity (intrinsic_of intrinsic) operands
        → HasArity (intrinsic_of result) operands
    }
{
    match intrinsic {
        Intrinsic::Wide(op, ty) => Intrinsic::Wide(op, map.ty(ty)),
        Intrinsic::Select(ty) => Intrinsic::Select(map.ty(ty)),
        Intrinsic::Repeat(ty) => Intrinsic::Repeat(map.ty(ty)),
        Intrinsic::BlackBox(ty) => Intrinsic::BlackBox(map.ty(ty)),
        Intrinsic::Transmute(from, to) => Intrinsic::Transmute(map.ty(from), map.ty(to)),
        Intrinsic::AtomicLoad(order, ty) => Intrinsic::AtomicLoad(order, map.ty(ty)),
        Intrinsic::AtomicStore(order, ty) => Intrinsic::AtomicStore(order, map.ty(ty)),
        Intrinsic::Swap(order, ty) => Intrinsic::Swap(order, map.ty(ty)),
        Intrinsic::CompareExchange(order, ty) => Intrinsic::CompareExchange(order, map.ty(ty)),
        Intrinsic::Fetch(op, order, ty) => Intrinsic::Fetch(op, order, map.ty(ty)),
        other => other,
    }
}
