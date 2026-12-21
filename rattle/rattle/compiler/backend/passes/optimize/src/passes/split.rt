// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replaces a local that holds a struct or an enum by one for each field, and one for its variant.
//!
//! That pays if the value is both built and taken apart here. Fields that hold structs wait for the next
//! run, where they get the same test.

mod groups;
mod heat;
mod keeping;
mod part;
mod plan;
mod wholes;

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasTypes, IsTyped, IsTypedDraft, OperandIn, StatementIn, StaysTyped
};
ghost { from Rattle.mir_optimizer.specs.Locals.Keeping use IfItself, OpensOnly, opened_by };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    ByKind, IsAllowed, IsScoped, NamesOnly, StaysScoped, below
};
ghost { from Rattle.mir_optimizer.specs.Propagating.Separating use AddsLocals, IsPrefix };
ghost {
  from Rattle.mir_optimizer.specs.Locals.Splitting use
    AddsTyped, AddsWholes, ArePartsIn, AssignsWhole, CanOpen, CanStore, Defines, Finishes, Fits,
    HoldsTypes, IfPartsIn, IsOld, IsReady, IsShaped, IsSplittable, IsUnsplit, IsWhole, MapsWholes,
    Progress, ReadBelow, ReadsReady, SplitBody, Splits, Tries, part_in, parts_in, splitter_reading,
    splitter_rules, splitter_scope, splitter_typing, splitting_by
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit, ExitsAs, IsTame, StaysTame
};
ghost { from Rattle.mir_optimizer.specs.Terms use AreLaidOut, KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Everywhere, IsLeaf, Wrote };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use text as text_ };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleDenotation.Coroutine use append };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleMirOptimizer.Operands use EachBy };
ghost { use RattleMirOptimizer.Split };
ghost { from std.List use map };
ghost { from std.Option use some };

use super::common::local_of;
use crate::draft::Draft;
use crate::mapping::{map_call, map_leaf, map_rvalue};
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use groups::worth_splitting;
use keeping::keep_whole;
use mir::{Body, IntTy, List, Local, Operand, Rvalue, Statement, Ty};
use part::{Job, Part, copy_each};
use plan::Plan;
use std::marker::Model;
use std::mem::replace;
use wholes::{Wholes, gather_for, whole};

/// Writes nothing and gives `false` if there is nothing to split. Larger values stay whole, and so
/// does each one once there are `most_locals`.
pub fn split(
    body: Body<'_>,
    most_bytes: u64,
    most_locals: u32,
    draft: &mut Draft<'_>,
    out: &mut Writer,
) -> bool
    requires parameters { draft.old.parameter_count ≤ length draft.old.locals }
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures rest {
        draft.new ≡ record draft.old { terms = draft.new.terms; locals = draft.new.locals }
    }
    ensures body {
        Learns draft.old.terms draft.new.terms λ c.
          cond result
            ((AreLaidOut c draft.old.locals → AddsLocals c draft.old.locals draft.new.locals)
              × Wrote out.old out.new (
                  Splits c draft.old.locals draft.new.locals draft.old.parameter_count
                    (body_of body)))
            ((draft.new.locals ≡ draft.old.locals) × (text_ out.new ≡ text_ out.old))
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures scoped { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    let count = draft.locals.len();
    let Some(candidates) = worth_splitting(body.clone(), draft) else {
        return false;
    };
    let (wanted, mut opened) = keep_whole(body.clone(), candidates, &mut draft.terms);
    let plan = Plan::new(
        &wanted,
        most_bytes,
        most_locals,
        &mut opened,
        &mut draft.locals,
        &mut draft.terms,
    );
    if plan.first_temporary == count {
        return false;
    }

    scatter_parameters(&plan, draft.parameter_count, out);
    split_body(body, &plan, &mut draft.locals, &mut draft.terms, out);
    true
}

fn scatter_parameters(plan: &Plan, count: u32, out: &mut Writer)
    requires { count ≤ length plan.now.parts }
    ensures starts {
        Wrote out.old out.new λ new.
          (c : Context) (locals : _) → Split.Starts (splitting_by c plan.now locals) count new
    }
    ensures scoped { (room : ℕ) → Fits room plan.now → StaysScoped out.old out.new room }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    for parameter in 0..count {
        scatter_parameter(plan, parameter, out);
    }
}

fn scatter_parameter(plan: &Plan, parameter: Local, out: &mut Writer)
    requires { parameter < length plan.now.parts }
    ensures starts {
        Wrote out.old out.new λ new. (c : Context) (locals : _) (earlier : Syntax.Body)
          → Split.Starts (splitting_by c plan.now locals) parameter earlier
          → Split.Starts (splitting_by c plan.now locals) (suc parameter) (append earlier new)
    }
    ensures scoped { (count : ℕ) → Fits count plan.now → StaysScoped out.old out.new count }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    let Some(part) = plan.part(parameter) else {
        return;
    };
    part.scatter(Operand::Copy(parameter), out);
}

fn split_body(
    body: Body<'_>,
    plan: &Plan,
    locals: &mut Table<Ty>,
    terms: &mut Terms<'_>,
    out: &mut Writer,
)
    requires locals { plan.now.first_temporary ≤ length locals.old }
    requires shaped { IsShaped plan.now }
    requires fits { Fits plan.now.first_temporary plan.now }
    requires names {
        Everywhere (ByKind (IsUnsplit plan.now) (IsSplittable plan.now)) (body_of body)
    }
    requires tame { IsTame 0 (body_of body) }
    requires types {
        ArePartsIn (count_of terms.old) plan.now.parts
        × AreTyped (count_of terms.old) locals.old
    }
    requires typed { IsTyped (count_of terms.old) (body_of body) }
    ensures grows { length locals.old ≤ length locals.new }
    ensures scoped { StaysScoped out.old out.new (length locals.new) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures learns {
        Learns terms.old terms.new λ c.
          Everywhere (CanStore c (parts_in plan.now.parts)) (body_of body)
          → IsPrefix locals.old locals.new
            × AddsWholes plan.now locals.old locals.new
            × Wrote out.old out.new
                (Split.Split (splitting_by c plan.now locals.new) (body_of body))
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures types { AreTyped (count_of terms.new) locals.new }
    ensures typed { (count : ℕ) → count_of terms.old ≤ count → StaysTyped out.old out.new count }
{
    let mut splitter = Splitter::new(plan, terms, replace(locals, Table::new()));
    rewrite(body, TOP, &mut splitter, out);
    splitter.finish(locals, terms);
}

#[derive(Drop)]
pub struct Splitter<'p> {
    plan: &'p Plan,
    term_count: u32,
    locals: Table<Ty>,
    has_refused: bool,
    ghost invariant: {
        (plan.now.first_temporary ≤ length locals)
          × HoldsTypes term_count plan.now locals
    },
}

impl<'p> Model for Splitter<'p> {
    ghost Value = { Progress };

    ghost Splitter = {
        λ plan term_count locals has_refused. record {
          plan = plan.now;
          locals = locals;
          has_refused = has_refused;
          term_count = term_count;
        }
    };
}

impl<'p> Splitter<'p> {
    fn new(plan: &'p Plan, terms: &Terms<'_>, locals: Table<Ty>) -> Self
        requires count { plan.now.first_temporary ≤ length locals }
        requires typed {
            ArePartsIn (count_of terms.now) plan.now.parts
            × AreTyped (count_of terms.now) locals
        }
        ensures given { (result.plan ≡ plan.now) × (result.locals ≡ locals) }
        ensures terms { result.term_count ≡ count_of terms.now }
    {
        Splitter {
            plan,
            term_count: terms.count(),
            locals,
            has_refused: false,
        }
    }

    fn finish(self, locals: &mut Table<Ty>, terms: &mut Terms<'_>)
        ensures locals { locals.new ≡ self.locals }
        ensures count { self.plan.first_temporary ≤ length self.locals }
        ensures accepts { Learns terms.old terms.new λ _. self.has_refused ≡ false }
        ensures items { KeepsItems terms.old terms.new }
        ensures typed { HoldsTypes self.term_count self.plan self.locals }
    {
        let Splitter {
            locals: all,
            has_refused,
            ..
        } = self;
        terms.require(!has_refused);
        *locals = all;
    }
}

impl<'p> Rewriter for Splitter<'p> {
    ghost rewriting = { splitter_rules };

    ghost scoping = { splitter_scope };

    ghost reading = { splitter_reading };

    ghost typing = { splitter_typing };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        split_leaf(leaf, self.plan, &mut self.locals, out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        test
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.has_refused = true;
    }
}

fn split_leaf(leaf: Statement<'_>, plan: &Plan, locals: &mut Table<Ty>, out: &mut Writer)
    requires shaped { IsShaped plan.now }
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf) }
    requires names { IsSplittable plan.now (statement_of leaf) }
    requires locals { plan.now.first_temporary ≤ length locals.old }
    ensures locals { IsPrefix locals.old locals.new }
    ensures laid { AddsWholes plan.now locals.old locals.new }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count
    }
    ensures tame { ExitsAs out.old out.new (statement_of leaf) }
    ensures body {
        Wrote out.old out.new λ new. (c : Context)
          → CanStore c (parts_in plan.now.parts) (statement_of leaf)
          → SplitBody c plan.now locals.new (statement_of leaf) new
    }
    ensures typed {
        IfPartsIn plan.now λ count.
          StatementIn count (statement_of leaf)
          → AddsTyped out.old out.new locals.old locals.new count
    }
{
    if let Some(()) = by_fields(&leaf, plan, out) {
        return;
    }
    let reads = gather_for(&leaf, plan, locals, out);
    if let Some(()) = construct(&leaf, plan, &reads, out) {
        return;
    }
    on_wholes(leaf, plan, reads, locals, out);
}

/// Handles the assignments that never need a whole value.
fn by_fields(leaf: &Statement<'_>, plan: &Plan, out: &mut Writer) -> Option<()>
    requires shaped { IsShaped plan.now }
    requires names { IsSplittable plan.now (statement_of leaf.now) }
    ensures tries { Tries plan.now [] out.old out.new (statement_of leaf.now) result }
    ensures closed {
        result ≡ None → All (IsAllowed (IsUnsplit plan.now)) (opened_by (statement_of leaf.now))
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → NamesOnly (below count) (statement_of leaf.now)
        → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    let Statement::Assign(target, rvalue) = leaf else {
        return None;
    };
    match rvalue {
        Rvalue::Operand(source) => copy(*target, *source, plan, out),
        Rvalue::VariantOf(source) => read_variant(*target, *source, plan, out),
        Rvalue::Extract(source, variant, index) => read_field(
            *target,
            *source,
            (*variant, *index),
            plan,
            out,
        ),
        _ => None,
    }
}

fn copy(target: Local, source: Operand, plan: &Plan, out: &mut Writer) -> Option<()>
    requires shaped { IsShaped plan.now }
    requires target { IsOld plan.now target }
    requires source { IsAllowed (IsOld plan.now) (operand_of source) }
    ensures tries {
        Tries plan.now [] out.old out.new
          (Syntax.assign target (Syntax.operand (operand_of source)))
          result
    }
    ensures scoped { (count : ℕ) → Fits count plan.now → StaysScoped out.old out.new count }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    let local = other_local(source, target)?;
    let from = plan.part(local)?;
    let to = plan.part(target)?;
    if to.shape != from.shape {
        return None;
    }
    to.set_tag(Rvalue::Operand(from.variant()), out);
    from.by_variant(Job::CopyOut, to, out);
    Some(())
}

fn read_variant(target: Local, source: Operand, plan: &Plan, out: &mut Writer) -> Option<()>
    requires target { IsOld plan.now target }
    requires source { IsAllowed (IsOld plan.now) (operand_of source) }
    requires apart { IfItself (IsUnsplit plan.now) target (operand_of source) }
    ensures closed { result ≡ None → IsAllowed (IsUnsplit plan.now) (operand_of source) }
    ensures tries {
        Tries plan.now [] out.old out.new
          (Syntax.assign target (Syntax.variant_of (operand_of source)))
          result
    }
    ensures scoped {
        (count : ℕ) → Fits count plan.now → target < count → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    let Operand::Copy(local) = source else {
        return None;
    };
    let from = plan.part(local)?;
    set(target, from.variant(), plan, out);
    Some(())
}

fn read_field(
    target: Local,
    source: Operand,
    field: (u32, u32),
    plan: &Plan,
    out: &mut Writer,
) -> Option<()>
    requires field {
        OpensOnly
          (CanOpen plan.now.parts)
          (Syntax.assign target (Syntax.extract (operand_of source) field.0 field.1))
    }
    requires target { IsOld plan.now target }
    requires source { IsAllowed (IsOld plan.now) (operand_of source) }
    requires apart { IfItself (IsUnsplit plan.now) target (operand_of source) }
    ensures closed { result ≡ None → IsAllowed (IsUnsplit plan.now) (operand_of source) }
    ensures tries {
        Tries plan.now [] out.old out.new
          (Syntax.assign target (Syntax.extract (operand_of source) field.0 field.1))
          result
    }
    ensures scoped {
        (count : ℕ) → Fits count plan.now → target < count → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → StaysTyped out.old out.new count }
{
    let Operand::Copy(local) = source else {
        return None;
    };
    let from = plan.part(local)?;
    let own = from.field(field.0, field.1).unwrap();
    set(target, Operand::Copy(own), plan, out);
    Some(())
}

fn set(target: Local, value: Operand, plan: &Plan, out: &mut Writer)
    requires { IsOld plan.now target }
    ensures sets {
        Wrote out.old out.new λ new. (c : Context) (locals : _)
          → Split.Sets (splitting_by c plan.now locals) target (operand_of value) new
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → target < count
        → IsAllowed (below count) (operand_of value)
        → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed {
        (count : ℕ) → OperandIn count (operand_of value) → StaysTyped out.old out.new count
    }
{
    let Some(part) = plan.part(target) else {
        out.copy(target, value);
        return;
    };
    part.scatter(value, out);
}

fn construct(
    leaf: &Statement<'_>,
    plan: &Plan,
    reads: &Table<(Local, Local)>,
    out: &mut Writer,
) -> Option<()>
    requires names { NamesOnly (IsOld plan.now) (statement_of leaf.now) }
    requires ready { ReadsReady plan.now reads.now (statement_of leaf.now) }
    ensures tries { Tries plan.now reads.now out.old out.new (statement_of leaf.now) result }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → ReadBelow count reads.now
        → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed {
        (count : ℕ) → StatementIn count (statement_of leaf.now) → StaysTyped out.old out.new count
    }
{
    let Statement::Assign(target, rvalue) = leaf else {
        return None;
    };
    let Rvalue::Construct(_, variant, operands) = rvalue else {
        return None;
    };
    let part = plan.part(*target)?;
    let fields = part.fields(*variant)?;
    let values = wholes_of(operands.clone(), plan, reads);
    if values.len() < fields.len() {
        return None;
    }
    copy_each(fields, values, out);
    part.set_tag(
        Rvalue::Operand(Operand::Constant(Ty::Int(IntTy::U32), *variant as u64)),
        out,
    );
    Some(())
}

fn wholes_of(
    mut operands: List<'_, Operand>,
    plan: &Plan,
    reads: &Table<(Local, Local)>,
) -> Table<Operand>
    requires { All (IsAllowed (IsReady plan.now reads.now)) (map operand_of operands) }
    ensures values {
        EachBy (IsWhole plan.now reads.now) (map operand_of operands) (map operand_of result)
    }
    ensures scoped {
        (count : ℕ)
        → length plan.now.types ≤ count
        → ReadBelow count reads.now
        → All (IsAllowed (below count)) (map operand_of result)
    }
    ensures typed {
        (count : ℕ)
        → All (OperandIn count) (map operand_of operands)
        → All (OperandIn count) (map operand_of result)
    }
{
    let mut values = Table::new();
    'operands: while let Some(operand) = operands.next() {
        let value = whole(plan, reads, operand);
        values.push(value);
    }
    values
}

/// Runs a leaf on whole values, in locals of its own so that they aren't split again.
fn on_wholes(
    leaf: Statement<'_>,
    plan: &Plan,
    reads: Table<(Local, Local)>,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf) }
    requires names { IsSplittable plan.now (statement_of leaf) }
    requires ready { ReadsReady plan.now reads (statement_of leaf) }
    requires locals { plan.now.first_temporary ≤ length locals.old }
    ensures locals { IsPrefix locals.old locals.new }
    ensures laid { AddsWholes plan.now locals.old locals.new }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → ReadBelow count reads
        → StaysScoped out.old out.new count
    }
    ensures tame { ExitsAs out.old out.new (statement_of leaf) }
    ensures body {
        Wrote out.old out.new (Finishes plan.now reads locals.new (statement_of leaf))
    }
    ensures typed {
        IfPartsIn plan.now λ count.
          StatementIn count (statement_of leaf)
          → AddsTyped out.old out.new locals.old locals.new count
    }
{
    let Some(part) = split_target(&leaf, plan) else {
        return map_leaf(leaf, &mut Wholes { plan, reads }, out);
    };

    let temporary = locals.push(part.ty);
    define(temporary, leaf, plan, reads, out);
    part.scatter(Operand::Copy(temporary), out);
}

/// Gives the value that the leaf defines to `target`.
fn define(
    target: Local,
    leaf: Statement<'_>,
    plan: &Plan,
    reads: Table<(Local, Local)>,
    out: &mut Writer,
)
    requires leaf { (x : ℕ) × Defines x (statement_of leaf) }
    requires ready { ReadsReady plan.now reads (statement_of leaf) }
    ensures scoped {
        (count : ℕ)
        → length plan.now.types ≤ count
        → ReadBelow count reads
        → target < count
        → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures body {
        Wrote out.old out.new
          (MapsWholes plan.now reads (λ _ y. target ≡ y) (statement_of leaf))
    }
    ensures typed {
        (count : ℕ) → StatementIn count (statement_of leaf) → StaysTyped out.old out.new count
    }
{
    let mut wholes = Wholes { plan, reads };
    match leaf {
        Statement::Assign(_, rvalue) => map_rvalue(target, rvalue, &mut wholes, out),
        Statement::Call(_, callee, arguments) => {
            map_call(target, callee, arguments, &mut wholes, out)
        }
        _ => unreachable!(),
    }
}

fn split_target<'p>(leaf: &Statement<'_>, plan: &'p Plan) -> Option<&'p Part>
    requires { NamesOnly (IsOld plan.now) (statement_of leaf.now) }
    ensures {
        MatchOption result (AssignsWhole plan.now (statement_of leaf.now)) λ it.
          (x : ℕ) × Defines x (statement_of leaf.now)
          × (parts_in plan.now.parts x ≡ some (part_in it.now))
    }
{
    match leaf {
        Statement::Assign(target, _) => plan.part(*target),
        Statement::Call(target, _, _) => plan.part(*target),
        _ => None,
    }
}

fn other_local(operand: Operand, target: Local) -> Option<Local>
    ensures { IfSome result λ local. (operand_of operand ≡ Syntax.copy local) × (target ≢ local) }
{
    let local = local_of(operand)?;
    if local == target { None } else { Some(local) }
}
