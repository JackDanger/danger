// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads and writes the tag that tells which variant an enum has.

ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost { from Rattle.assembler.specs.Machine use bit_count, byte_count };
ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.layout.specs.Internal.Tags use IsNarrow };
ghost { from Rattle.x64_backend.specs.Statements.Cases use HasLandings };
ghost { from Rattle.x64_backend.specs.Frames.Currents use HasFields, IsCurrentKnown };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
ghost { use Rattle.x64_backend.specs.Places as steps };
ghost { from Rattle.x64_backend.specs.Places use known_at, known_from, run_from };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost { use Rattle.x64_refinement.specs.Internal.Place as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::place::run::Run;
use crate::place::{Known, has_fields};
use crate::refusal::Refusal;
use crate::statement::cases::{Case, jump_to_case};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::Imm;
use assembler::{Address, AluOp, Condition, Label, Width};
use layout::{Shape, ShapeId};

/// Up to this many variants are cheap to tell apart by comparing the tag with each one's.
const MOST_COMPARISONS: u32 = 8;

pub fn write_any_tag(
    pass: &mut Codegen<'_>,
    start: Address,
    ty: Known,
    variant: u32,
) -> Result<(), Refusal>
    requires { IsCurrentKnown pass.old.frame.layouts ty }
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.WriteAnyTag plan start (known_from ty) variant))
    }
{
    match ty {
        Known::Shape(shape) if has_fields(pass.layouts(), shape) => {
            write_tag(pass, start, shape, tag_of_variant(pass, shape, variant))
        }
        Known::Term(term) => pass.write_open_tag(term, variant)?,
        Known::Shape(_) | Known::Nothing => return Err(Refusal::IllTyped),
    }
    Ok(())
}

fn write_tag(pass: &mut Codegen<'_>, start: Address, shape: ShapeId, number: Option<u64>)
    requires { HasFields pass.old.frame.layouts shape }
    ensures { Emits pass.old pass.new (λ plan. spec.WriteTag plan start shape (to_maybe number)) }
{
    let Some(number) = number else { return };
    let (offset, size) = tag_bytes(pass, shape);
    if size == 0 {
        return;
    }

    let to = pass.advance(start, offset);
    pass.load_word(Rax, number);
    pass.emit(Store(tag_width(size), to, Rax));
}

/// A tag's offset and size.
fn tag_bytes(pass: &Codegen<'_>, shape: ShapeId) -> (u64, u64)
    requires { HasFields pass.now.frame.layouts shape }
    ensures value {
        (plan : Plan)
        → Agrees plan pass.now
        → (result.0 ≡ (plan.shapes.tag shape).start) × (result.1 ≡ spec.tag_size plan shape)
    }
    ensures narrow { IsNarrow result.1 }
{
    let tag = pass.layouts().known_shape(shape).tag();
    (tag.offset(), tag.size())
}

pub fn variant_count(pass: &Codegen<'_>, shape: ShapeId) -> u32
    requires { HasFields pass.now.frame.layouts shape }
    ensures { (plan : Plan) → Agrees plan pass.now → result ≡ plan.shapes.variant_count shape }
{
    pass.layouts().known_shape(shape).variant_count()
}

pub fn tag_of_variant(pass: &Codegen<'_>, shape: ShapeId, variant: u32) -> Option<u64>
    requires { HasFields pass.now.frame.layouts shape }
    ensures {
        (plan : Plan)
        → Agrees plan pass.now
        → to_maybe result ≡ plan.shapes.tag_of_variant shape variant
    }
{
    pass.layouts().known_shape(shape).tag_of_variant(variant)
}

/// Leaves the variant of the value at an address in `rax`.
pub fn read_variant(
    pass: &mut Codegen<'_>,
    start: Address,
    ty: Known,
    path: &[(u32, u32)],
) -> Result<(), Refusal>
    requires { IsCurrentKnown pass.old.frame.layouts ty }
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.ReadVariant plan start (known_at ty path.now)))
    }
{
    match ty {
        Known::Shape(shape) if has_fields(pass.layouts(), shape) => {
            // The count's type shows that every variant fits the result.
            variant_count(pass, shape);
            read_tag(pass, start, shape);
        }
        Known::Term(term) => pass.read_open_variant(start, term, path)?,
        Known::Shape(_) | Known::Nothing => return Err(Refusal::IllTyped),
    }
    Ok(())
}

/// Whether there are many variants, each with a tag, and the tags don't count up.
pub fn has_gaps(shape: &Shape) -> bool {
    let size = shape.tag().size();
    if shape.variant_count() <= MOST_COMPARISONS || size == 0 || shape.untagged().is_some() {
        return false;
    }
    Run::of(shape, tag_limit(tag_width(size))).is_none()
}

/// The tag's offset and width, if each variant has its own.
fn telling_tag(pass: &Codegen<'_>, shape: ShapeId) -> Option<(u64, Width)>
    requires { HasFields pass.now.frame.layouts shape }
    ensures value {
        IfSome result λ it. (plan : Plan)
          → Agrees plan pass.now
          → spec.HasOnlyTags plan shape
            × (it.0 ≡ (plan.shapes.tag shape).start)
            × (it.1 ≡ spec.tag_width (spec.tag_size plan shape))
            × (byte_count it.1 ≡ spec.tag_size plan shape)
    }
{
    let (offset, size) = tag_bytes(pass, shape);
    if size == 0 || untagged_variant(pass, shape).is_some() {
        return None;
    }
    Some((offset, tag_width(size)))
}

/// Leaves the tag in `rax` and gives its shape, if it tells the variant by itself. Otherwise this
/// leaves the variant.
pub fn read_key(
    pass: &mut Codegen<'_>,
    start: Address,
    ty: Known,
    path: &[(u32, u32)],
) -> Result<Option<ShapeId>, Refusal>
    requires { IsCurrentKnown pass.old.frame.layouts ty }
    ensures emits {
        IfOk result λ tags.
          Emits pass.old pass.new
            (λ plan. spec.ReadKey plan start (known_at ty path.now) (to_maybe tags))
    }
    ensures fields { IfOk result λ tags. IfSome tags (HasFields pass.new.frame.layouts) }
{
    if let Known::Shape(shape) = ty
        && has_fields(pass.layouts(), shape)
        && let Some((offset, width)) = telling_tag(pass, shape)
    {
        let from = pass.advance(start, offset);
        pass.emit(Load(Rax, width, from));
        return Ok(Some(shape));
    }

    read_variant(pass, start, ty, path)?;
    Ok(None)
}

fn read_tag(pass: &mut Codegen<'_>, start: Address, shape: ShapeId)
    requires { HasFields pass.old.frame.layouts shape }
    ensures { Emits pass.old pass.new (λ plan. steps.ReadTag plan start shape) }
{
    let (offset, size) = tag_bytes(pass, shape);
    if size == 0 {
        return pass.load_word(Rax, only_variant(pass, shape));
    }

    let from = pass.advance(start, offset);
    decode_tag(pass, shape, tag_width(size), from);
}

/// The variant of an enum that has no tag.
fn only_variant(pass: &Codegen<'_>, shape: ShapeId) -> u64
    requires { HasFields pass.now.frame.layouts shape }
    ensures {
        (plan : Plan)
        → Agrees plan pass.now
        → result ≡ spec.or_zero (plan.shapes.variant_of_tag shape 0)
    }
{
    or_zero(pass.layouts().known_shape(shape).variant_of_tag(0))
}

fn untagged_variant(pass: &Codegen<'_>, shape: ShapeId) -> Option<u32>
    requires { HasFields pass.now.frame.layouts shape }
    ensures { (plan : Plan) → Agrees plan pass.now → to_maybe result ≡ plan.shapes.untagged shape }
{
    pass.layouts().known_shape(shape).untagged()
}

fn decode_tag(pass: &mut Codegen<'_>, shape: ShapeId, width: Width, from: Address)
    requires { HasFields pass.old.frame.layouts shape }
    ensures { Emits pass.old pass.new (λ plan. spec.DecodeTag plan shape width from) }
{
    if let Some(run) = run_of(pass, shape, width) {
        return count_tags(pass, width, from, run, untagged_variant(pass, shape));
    }

    let count = variant_count(pass, shape);
    if count > MOST_COMPARISONS && telling_tag(pass, shape).is_some() {
        return search_tags(pass, shape, count, width, from);
    }
    compare_tags(pass, shape, count, width, from);
}

fn search_tags(pass: &mut Codegen<'_>, shape: ShapeId, count: u32, width: Width, from: Address)
    requires fields { HasFields pass.old.frame.layouts shape }
    requires count {
        (plan : Plan) → Agrees plan pass.old → count ≡ plan.shapes.variant_count shape
    }
    ensures { Emits pass.old pass.new (λ plan. spec.SearchTags plan shape width from) }
{
    let (search, found) = (pass.fresh_label(), pass.fresh_label());
    pass.emit(Load(Rax, width, from));
    pass.jump_to(search.label());

    let cases = write_landings(pass, shape, count, found.label());
    pass.bind_label(search);
    jump_to_case(pass, cases, false, found.label());
    pass.bind_label(found);
}

/// These come before the search, so that each label is bound as soon as it is made.
fn write_landings(pass: &mut Codegen<'_>, shape: ShapeId, count: u32, found: Label) -> Vec<Case>
    requires fields { HasFields pass.old.frame.layouts shape }
    requires made { IsMade pass.old.asm found }
    ensures { HasLandings pass.old pass.new shape found count result }
{
    let mut cases = Vec::with_capacity(count as usize);
    for variant in 0..count {
        let tag = tag_of_variant(pass, shape, variant);
        let landing = write_landing(pass, variant, found);
        if let Some(tag) = tag {
            cases.push((tag as u128, landing));
        }
    }
    cases
}

fn write_landing(pass: &mut Codegen<'_>, variant: u32, found: Label) -> Label
    requires { IsMade pass.old.asm found }
    ensures adds { Adds pass.old pass.new (spec.Landing found result variant) }
    ensures made { IsMade pass.new.asm result }
{
    let landing = pass.fresh_label();
    let label = landing.label();

    pass.bind_label(landing);
    pass.load_word(Rax, variant as u64);
    pass.jump_to(found);
    label
}

fn run_of(pass: &Codegen<'_>, shape: ShapeId, width: Width) -> Option<Run>
    requires { HasFields pass.now.frame.layouts shape }
    ensures small { IfSome result λ run. run.lowest + run.count < 2 ^ 31 }
    ensures counts {
        IfSome result
          λ run. (plan : Plan) → Agrees plan pass.now → spec.IsRunOf plan shape width (run_from run)
    }
{
    Run::of(pass.layouts().known_shape(shape), tag_limit(width))
}

/// One more than the largest tag of this width.
fn tag_limit(width: Width) -> u128
    ensures value { result ≡ 2 ^ bit_count width }
    ensures fits { result ≤ 2 ^ 64 }
{
    match width {
        Width::Bits8 => 1 << 8,
        Width::Bits16 => 1 << 16,
        Width::Bits32 => 1 << 32,
        Width::Bits64 => 1 << 64,
    }
}

fn count_tags(pass: &mut Codegen<'_>, width: Width, from: Address, run: Run, untagged: Option<u32>)
    requires { run.lowest + run.count < 2 ^ 31 }
    ensures {
        Adds pass.old pass.new (steps.CountTags width from (run_from run) (to_maybe untagged))
    }
{
    pass.emit(Load(Rax, width, from));
    subtract_first(pass, width, run.first);
    pick_counted(pass, run, untagged);
}

fn subtract_first(pass: &mut Codegen<'_>, width: Width, first: u64)
    ensures { Adds pass.old pass.new (spec.SubtractFirst width first) }
{
    if first == 0 {
        return;
    }

    let first = pass.word(first, Rcx);
    pass.emit(Alu(AluOp::Sub, Rax, first));
    pass.zero_extend(width);
}

/// Turns the distance from the first tag, which is in `rax`, into a variant.
fn pick_counted(pass: &mut Codegen<'_>, run: Run, untagged: Option<u32>)
    requires { run.lowest + run.count < 2 ^ 31 }
    ensures { Adds pass.old pass.new (spec.PickCounted (run_from run) (to_maybe untagged)) }
{
    let Some(untagged) = untagged else {
        return add_lowest(pass, run.lowest);
    };

    pass.load_word(Rdx, untagged as u64);
    pass.emit(Alu(AluOp::Cmp, Rax, Imm(run.count as i32)));
    add_lowest(pass, run.lowest);
    pass.emit(Cmov(Condition::AboveOrEqual, Rax, Rdx));
}

/// Leaves the flags alone.
fn add_lowest(pass: &mut Codegen<'_>, lowest: u32)
    requires { lowest < 2 ^ 31 }
    ensures { Adds pass.old pass.new (spec.AddLowest lowest) }
{
    if lowest == 0 {
        return;
    }

    let sum = Address {
        base: Rax,
        offset: lowest as i32,
    };
    pass.emit(Lea(Rax, sum));
}

fn compare_tags(pass: &mut Codegen<'_>, shape: ShapeId, count: u32, width: Width, from: Address)
    requires { HasFields pass.old.frame.layouts shape }
    ensures { Emits pass.old pass.new (λ plan. steps.CompareTags plan shape count width from) }
{
    pass.emit(Load(Rsi, width, from));
    pass.load_word(Rax, or_zero(untagged_variant(pass, shape)));
    test_tags(pass, shape, count);
}

fn test_tags(pass: &mut Codegen<'_>, shape: ShapeId, count: u32)
    requires { HasFields pass.old.frame.layouts shape }
    ensures { Emits pass.old pass.new (λ plan. steps.TestTags plan shape count) }
{
    for variant in 0..count {
        test_tag(pass, variant, tag_of_variant(pass, shape, variant));
    }
}

/// Puts a variant in `rax` if `rsi` is its tag.
fn test_tag(pass: &mut Codegen<'_>, variant: u32, number: Option<u64>)
    ensures { Adds pass.old pass.new (spec.TestTag variant (to_maybe number)) }
{
    let Some(number) = number else { return };

    pass.load_word(Rdx, variant as u64);
    let number = pass.word(number, Rcx);
    pass.emit(Alu(AluOp::Cmp, Rsi, number));
    pass.emit(Cmov(Condition::Equal, Rax, Rdx));
}

fn tag_width(size: u64) -> Width
    requires { IsNarrow size × 0 < size }
    ensures value { result ≡ spec.tag_width size }
    ensures size { byte_count result ≡ size }
{
    match size {
        1 => Width::Bits8,
        2 => Width::Bits16,
        4 => Width::Bits32,
        8 => Width::Bits64,
        _ => unreachable!(),
    }
}

fn or_zero(variant: Option<u32>) -> u64
    ensures { result ≡ spec.or_zero (to_maybe variant) }
{
    match variant {
        Some(variant) => variant as u64,
        None => 0,
    }
}
