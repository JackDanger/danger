// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that stand for one split local, and the code that fills or gathers them.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of, option_of, rvalue_of, ty_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use OperandIn, StaysTyped };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, StaysScoped, below };
ghost {
  from Rattle.mir_optimizer.specs.Locals.Splitting use
    HasValues, IsBelow, JobIn, JobNames, Suits, added_by, code_for, numbered, part_from, part_in,
    value_from
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { from RattleLanguage.Options use only_if as only_if_ };
ghost { from RattleLanguage.Syntax use assign, construct, copy, skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use MatchOption };
ghost { use RattleMirOptimizer.Split };
ghost { from native.List use get_elem? as get_elem__, get_or };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::passes::common::since;
use crate::table::{Table, at};
use crate::writer::Writer;
use base::checked;
use mir::{IntTy, List, Local, Operand, Rvalue, Statement, Ty};
use std::marker::Model;

#[derive(Drop)]
pub struct Part {
    pub ty: Ty,
    /// Parts of one type have the same number.
    pub shape: usize,
    /// A struct has none.
    tag: Option<Local>,
    /// Only the fields of the value's own variant have values.
    variants: Variants,
}

/// The locals of each variant's fields.
#[derive(Drop)]
struct Variants {
    rows: Vec<Table<Local>>,
    ghost invariant: {
        0 < length rows
    },
}

impl Model for Variants {
    ghost Value = { List (List ℕ) };

    ghost Variants = {
        λ rows. rows
    };
}

impl Variants {
    fn new(rows: Vec<Table<Local>>) -> Self
        requires { 0 < length rows }
        ensures { result ≡ rows }
    {
        Variants { rows }
    }

    fn len(&self) -> u32
        ensures { (result ≡ length self.now) × (0 < result) }
    {
        checked::to_u32(self.rows.len())
    }

    fn at(&self, variant: u32) -> &Table<Local>
        requires { variant < length self.now }
        ensures found { get_elem__ self.now variant ≡ some result.now }
        ensures row { get_or self.now variant [] ≡ result.now }
    {
        at(self.rows.as_slice(), variant as usize)
    }
}

/// What to do with a variant's fields.
#[derive(Clone, Copy)]
pub enum Job {
    BuildIn(Local),
    ExtractFrom(Operand),
    CopyOut,
}

/// Where the values of some fields come from.
#[derive(Drop)]
pub enum Source {
    /// A value, and its variant.
    FieldsOf(Operand, u32),
    Operands(Table<Operand>),
}

impl Part {
    /// `tys` are those of each variant's fields.
    pub fn new(ty: Ty, shape: usize, tys: &[Table<Ty>], locals: &mut Table<Ty>) -> Self
        requires { 0 < length tys.now }
        ensures locals { locals.new ≡ locals.old ++ added_by tys.now }
        ensures part { part_in result ≡ part_from ty (length locals.old) tys.now }
        ensures shape { (result.ty ≡ ty) × (result.shape ≡ shape) }
    {
        let tag = locals.push(Ty::Int(IntTy::U32));
        let mut variants = Vec::new();
        for variant in 0..tys.len() {
            variants.push(add_fields(since(at(tys, variant), 0), locals));
        }
        Part {
            ty,
            shape,
            tag: if_enum(tys.len(), tag),
            variants: Variants::new(variants),
        }
    }

    pub fn variant(&self) -> Operand
        ensures { operand_of result ≡ Split.variant_in (part_in self.now) }
    {
        match self.tag {
            Some(tag) => Operand::Copy(tag),
            None => Operand::Constant(Ty::Int(IntTy::U32), 0),
        }
    }

    pub fn fields(&self, variant: u32) -> Option<&Table<Local>>
        ensures {
            MatchOption result
              (length self.now.variants ≤ variant)
              λ it. get_elem__ self.now.variants variant ≡ some it.now
        }
    {
        if variant >= self.variants.len() {
            return None;
        }
        Some(self.variants.at(variant))
    }

    pub fn field(&self, variant: u32, index: u32) -> Option<Local>
        ensures {
            Split.local_in (part_in self.now) (Split.field_slot variant index) ≡ option_of result
        }
    {
        self.fields(variant)?.try_get(index)
    }

    pub fn set_tag(&self, variant: Rvalue<'_>, out: &mut Writer)
        ensures code {
            Writes out.old out.new (Split.set_tag (part_in self.now) (rvalue_of variant))
        }
        ensures tame { AddsNoExit out.old out.new }
    {
        let Some(tag) = self.tag else {
            return;
        };
        out.assign(tag, variant);
    }

    /// Takes a value apart, into the locals.
    pub fn scatter(&self, value: Operand, out: &mut Writer)
        ensures code {
            Wrote out.old out.new (Split.Scatters (part_in self.now) (operand_of value))
        }
        ensures scoped {
            (count : ℕ)
            → IsBelow count (part_in self.now)
            → IsAllowed (below count) (operand_of value)
            → StaysScoped out.old out.new count
        }
        ensures tame { AddsNoExit out.old out.new }
        ensures typed {
            (count : ℕ) → OperandIn count (operand_of value) → StaysTyped out.old out.new count
        }
    {
        self.set_tag(Rvalue::VariantOf(value), out);
        self.by_variant(Job::ExtractFrom(value), self, out);
    }

    /// Does a job for the variant that the tag names. `CopyOut` copies to `other`.
    pub fn by_variant(&self, job: Job, other: &Part, out: &mut Writer)
        requires { Suits job self.now.variants other.now.variants }
        ensures code {
            Wrote out.old out.new (
              Split.ByVariant
                (part_in self.now)
                (code_for job (part_in self.now) (part_in other.now)))
        }
        ensures scoped {
            (count : ℕ)
            → IsBelow count (part_in self.now)
            → IsBelow count (part_in other.now)
            → JobNames count job
            → StaysScoped out.old out.new count
        }
        ensures tame { AddsNoExit out.old out.new }
        ensures typed {
            (count : ℕ) → JobIn count job (part_in self.now) → StaysTyped out.old out.new count
        }
    {
        let count = self.variants.len();
        let Some(tag) = self.tag else {
            self.for_variant(0, job, other, out);
            return;
        };

        let mut arms = out.no_arms();
        for variant in 0..count {
            let _end = count;
            let outer = out.open();
            self.for_variant(variant, job, other, out);
            out.close_arm(outer, &mut arms);
        }
        out.write_match(tag, arms, &Statement::Unreachable);
    }

    fn for_variant(&self, variant: u32, job: Job, other: &Part, out: &mut Writer)
        requires variant { variant < length self.now.variants }
        requires job { Suits job self.now.variants other.now.variants }
        ensures {
            (fields : _) × (get_elem__ self.now.variants variant ≡ some fields)
            × Writes out.old out.new
                (code_for job (part_in self.now) (part_in other.now) variant fields)
        }
    {
        let fields = self.variants.at(variant);
        match job {
            Job::BuildIn(target) => build(target, self.ty, variant, fields, out),
            Job::ExtractFrom(value) => assign_each(fields, &Source::FieldsOf(value, variant), out),
            Job::CopyOut => other.copy_in(variant, copies(fields), out),
        }
    }

    fn copy_in(&self, variant: u32, operands: Table<Operand>, out: &mut Writer)
        requires variant { variant < length self.now.variants }
        requires values { length (get_or self.now.variants variant []) ≤ length operands }
        ensures {
            Writes out.old out.new
              (Split.copy_each (get_or self.now.variants variant []) (map operand_of operands))
        }
    {
        copy_each(self.variants.at(variant), operands, out);
    }
}

pub fn copy_each(targets: &Table<Local>, operands: Table<Operand>, out: &mut Writer)
    requires { length targets.now ≤ length operands }
    ensures code { Writes out.old out.new (Split.copy_each targets.now (map operand_of operands)) }
    ensures tame { AddsNoExit out.old out.new }
{
    assign_each(targets, &Source::Operands(operands), out);
}

fn assign_each(targets: &Table<Local>, source: &Source, out: &mut Writer)
    requires { HasValues source.now (length targets.now) }
    ensures { Writes out.old out.new (Split.assign_each targets.now (value_from source.now)) }
{
    for index in 0..targets.len() {
        out.assign(targets.item(index), value_at(source, index));
    }
}

fn value_at(source: &Source, index: u32) -> Rvalue<'static>
    requires { HasValues source.now (suc index) }
    ensures { rvalue_of result ≡ value_from source.now index }
{
    match source {
        Source::FieldsOf(value, variant) => Rvalue::Extract(*value, *variant, index),
        Source::Operands(operands) => Rvalue::Operand(operands.item(index)),
    }
}

fn build(target: Local, ty: Ty, variant: u32, fields: &Table<Local>, out: &mut Writer)
    ensures {
        Writes out.old out.new
          (assign target (construct (ty_of ty) variant (map copy fields.now)) ⨾ skip)
    }
{
    let operands = copies(fields);
    out.assign(target, Rvalue::Construct(ty, variant, since(&operands, 0)));
}

fn copies(locals: &Table<Local>) -> Table<Operand>
    ensures { map operand_of result ≡ map copy locals.now }
{
    let mut operands = Table::new();
    for index in 0..locals.len() {
        operands.push(Operand::Copy(locals.item(index)));
    }
    operands
}

fn add_fields(mut tys: List<'_, Ty>, locals: &mut Table<Ty>) -> Table<Local>
    ensures locals { locals.new ≡ locals.old ++ tys }
    ensures fields { result ≡ numbered (length locals.old) tys }
{
    let mut fields = Table::new();
    'types: while let Some(ty) = tys.next() {
        fields.push(locals.push(ty));
    }
    fields
}

fn if_enum(variant_count: usize, tag: Local) -> Option<Local>
    ensures { option_of result ≡ only_if_ (ltb 1 variant_count) tag }
{
    if variant_count > 1 { Some(tag) } else { None }
}
