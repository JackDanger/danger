// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields of a type whose layout is in a table.

ghost { from Rattle.assembler.specs.Assembler use When };
ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits };
ghost { use Rattle.x64_backend.specs.Places as steps };
ghost { from Rattle.x64_refinement.specs.Internal.Forms use term_form };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use below };
ghost { from Rattle.x64_refinement.specs.Internal.Generic use CheckLayout };
ghost { use Rattle.x64_refinement.specs.Internal.Place as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{at, at_depth};
use crate::generic::SIZE;
use crate::refusal::Refusal;
use crate::scopes::terms::Terms;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Mem, Reg};
use assembler::{Address, AluOp, Register};
use mir::{List, Operand, Projection, TermIndex};
use recipes::format::NO_VARIANT;

/// What a term's own syntax says of its type.
#[derive(Clone, Copy)]
pub enum Form {
    Named,
    /// An array or a vector.
    Elements,
    Const(u64),
    Unknown,
}

/// Fields within fields, each as a variant and a number.
pub type Path = Vec<(u32, u32)>;

/// Leaves a place's address in `base`. In the path that it gives, every element is the first.
pub fn locate(
    pass: &mut Codegen<'_>,
    base: Register,
    pointer: Operand,
    term: TermIndex,
    projections: List<'_, Projection>,
    lays_out: bool,
) -> Result<Path, Refusal>
    ensures emits {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. steps.Locate plan base (operand_of pointer) term projections lays_out))
    }
    ensures path { IfOk result λ it. it ≡ steps.last_path [] projections }
{
    check_if(pass, term, lays_out)?;
    pass.load_scalar(base, pointer)?;

    let mut path = Vec::new();
    let has_field = walk(pass, base, term, &mut path, projections)?;
    add_offset_if(pass, base, term, path.as_slice(), has_field)?;
    Ok(path)
}

fn check_if(pass: &mut Codegen<'_>, term: TermIndex, lays_out: bool) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. When lays_out (CheckLayout plan term)))
    }
{
    if lays_out {
        return Ok(pass.check_layout(term)?);
    }
    Ok(())
}

/// Adds all but the fields' offsets, and gives whether there is a field.
fn walk(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &mut Path,
    projections: List<'_, Projection>,
) -> Result<bool, Refusal>
    ensures emits {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. steps.Walk plan base term path.old projections))
    }
    ensures path { OnOk result (path.new ≡ steps.last_path path.old projections) }
    ensures field { IfOk result λ it. it ≡ steps.any_field false projections }
{
    let mut has_field = false;
    for projection in projections {
        has_field = step(pass, base, term, path, projection, has_field)?;
    }
    Ok(has_field)
}

fn step(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &mut Path,
    projection: Projection,
    has_field: bool,
) -> Result<bool, Refusal>
    ensures emits {
        OnOk result
          (Emits pass.old pass.new (λ plan. steps.Stride plan base term path.new projection))
    }
    ensures path { OnOk result (path.new ≡ steps.next_path path.old projection) }
    ensures field { IfOk result λ it. it ≡ steps.or_field has_field projection }
{
    match projection {
        Projection::Field(variant, index) => {
            path.push((variant, index));
            Ok(true)
        }
        Projection::Element(index) => {
            path.push((0, 0));
            skip(pass, base, term, path, index)?;
            Ok(has_field)
        }
        Projection::Further(count) => {
            skip(pass, base, term, path, count)?;
            Ok(has_field)
        }
        Projection::Unaligned => Ok(has_field),
    }
}

/// Moves `base` past `count` values of the type at the path's end.
fn skip(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &Path,
    count: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. spec.Skip plan base term path.now (operand_of count)))
    }
{
    pass.load_type(R8, term, path.as_slice())?;
    pass.step_by(base, count, Mem(at(R8, SIZE)))?;
    Ok(())
}

fn add_offset_if(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &[(u32, u32)],
    has_field: bool,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan. When has_field (spec.AddOffset plan base term path.now)))
    }
{
    if has_field {
        return Ok(add_offset(pass, base, term, path)?);
    }
    Ok(())
}

fn add_offset(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &[(u32, u32)],
) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.AddOffset plan base term path.now))
    }
{
    match only_field(path) {
        Some((variant, index)) => Ok(add_field(pass, base, term, variant, index as u64)?),
        None => Ok(add_path(pass, base, term, path)?),
    }
}

fn only_field(path: &[(u32, u32)]) -> Option<(u32, u32)>
    ensures one { IfSome result λ it. path.now ≡ [ it ] }
    ensures other { result ≡ None → ¬ (length path.now ≡ 1) }
{
    if path.len() != 1 {
        return None;
    }
    Some(path[0])
}

fn add_path(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    path: &[(u32, u32)],
) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.AddPath plan base term path.now)) }
{
    let offset = pass.table.slots.offset(term, path)?;
    pass.add_slot(base, offset);
    Ok(())
}

/// Adds a field's offset to `base`. A struct's or an array's fields need no slot each.
pub fn add_field(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    variant: u32,
    index: u64,
) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.AddField plan base term variant index))
    }
{
    match form_for(&pass.generics, term, variant) {
        Form::Named => Ok(add_member(pass, base, term, index)?),
        Form::Elements => Ok(add_elements(pass, base, term, index)?),
        Form::Unknown => Ok(add_one(pass, base, term, variant, index)?),
        Form::Const(_) => Err(Refusal::IllTyped),
    }
}

fn add_member(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    index: u64,
) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.AddMember plan base term index)) }
{
    pass.load_layout(R8, term)?;
    pass.emit(Alu(AluOp::Add, base, Mem(offset_word(index)?)));
    Ok(())
}

/// Where the type in `r8` has a field's offset.
fn offset_word(index: u64) -> Result<Address, Refusal>
    ensures { IfOk result λ it. it ≡ below Register.R8 (48 + 8 * index) }
{
    if index >= NO_VARIANT as u64 {
        return Err(Refusal::LargeTable);
    }
    Ok(at(R8, at_depth(48 + 8 * index as u32).offset))
}

fn add_elements(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    count: u64,
) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.AddElements plan base term count))
    }
{
    pass.load_type(R8, term, &[(0, 0)])?;
    pass.load_word(Rcx, count);
    pass.emit(Imul(Rcx, Mem(at(R8, SIZE))));
    pass.emit(Alu(AluOp::Add, base, Reg(Rcx)));
    Ok(())
}

fn add_one(
    pass: &mut Codegen<'_>,
    base: Register,
    term: TermIndex,
    variant: u32,
    index: u64,
) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.AddPath plan base term [ (variant, index) ]))
    }
{
    let number = field_number(index)?;
    Ok(add_path(pass, base, term, &[(variant, number)])?)
}

fn field_number(index: u64) -> Result<u32, Refusal>
    ensures { IfOk result λ it. it ≡ index }
{
    if index > u32::MAX as u64 {
        return Err(Refusal::LargeTable);
    }
    Ok(index as u32)
}

/// Only the first variant's offsets are in a known place.
pub fn form_for(generics: &Terms<'_>, term: TermIndex, variant: u32) -> Form
    ensures { steps.Allows (term_form (generics_of generics.now) term) variant result }
{
    if term < generics.parameter_count() {
        return Form::Unknown;
    }
    in_variant(generics.form(term - generics.parameter_count()), variant)
}

fn in_variant(first: Form, variant: u32) -> Form
    ensures { (actual : _) → steps.Allows actual 0 first → steps.Allows actual variant result }
{
    match first {
        Form::Named if variant != 0 => Form::Unknown,
        _ => first,
    }
}
