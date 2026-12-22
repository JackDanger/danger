// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds an enum's variant from its tag.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, Has, HasAddress, HasRegister, IsSet as IsSet_, Knows, Makes, Stays, largest_value,
    named_by, named_by_place
};
ghost { from Rattle.to_mid.specs.Internal.Operands use HasShape };
ghost { from Rattle.to_mid.specs.Internal.Places use HasFields, is_access_size, size_for };
ghost { from Rattle.to_mid.specs.Internal.Places.Accesses use FindsVariant, ReadsVariant };
ghost {
  from Rattle.to_mid.specs.Internal.Places.Tags use
    Bounds, Decodes, Fits, compared, counted, or_else
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Computes, Gives };
ghost { use Rattle.to_mid.specs.Internal.Words };
ghost { from Rattle.x64_backend.specs.Places use run_from };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::{Builder, Word, number, test, word};
use crate::function::Lowering;
use crate::operator::overflow;
use crate::place::{access, address};
use crate::scalar::Int;
use crate::value::as_size;
use crate::{Declined, value};
use ids::Class;
use layout::{Layouts, Shape, ShapeId};
use machine::{Size, Width};
use mid::{Addr, BinOp, Cond, Inst, Reg};
use mir::{Local, Operand, Place};
use x64_backend::Run;

pub(crate) fn variant_of<level l>(pass: &mut Lowering<'_>, local: Local, source: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by source)
        × IsSized pass.old source
    }
    ensures value {
        LowersStatement pass.old pass.new (Mir.assign local (Mir.variant_of (operand_of source)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let id = pass.shape_of(source);
    let Some(shape) = address::parts_of(pass.layouts, id) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    // No constant has a type with variants.
    let Operand::Copy(_) = source else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    let variant = variant_of_any(pass, source, shape);
    pass.set_word(local, variant);
}

fn variant_of_any(pass: &mut Lowering<'_>, operand: Operand, shape: &Shape) -> Word
    requires exist { IsSet_ pass.old × Knows pass.old (named_by operand) × IsSized pass.old operand }
    requires given { is_access_size shape.now.tag.size ≡ true }
    requires near { shape.now.tag.offset ≤ largest_value }
    ensures value {
        (id : _)
        → HasShape pass.old operand id × HasFields pass.old.layouts.now (Some id) shape.now
        → ReadsVariant pass.old pass.new operand result
    }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let tag = shape.tag();
    let whole = pass.value(operand);
    let bits = value::read(
        &mut pass.out,
        whole.slice(as_size(tag.offset()), tag.size() as u32),
        Class::Int,
    );
    let variant = decode_tag(&mut pass.out, shape, width_of_size(tag.size()), bits);
    bound(&mut pass.out, shape, variant);
    variant
}

pub(crate) fn variant_at<level l>(pass: &mut Lowering<'_>, local: Local, place: Place<'_>)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc local) × Knows pass.old (named_by_place place) }
    ensures value {
        LowersStatement pass.old pass.new (Mir.assign local (Mir.variant_at (place_of place)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    access::pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    let Some(shape) = fields_of(pass.layouts, found.1) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    read_variant(&mut pass.out, Reg { id: local }, shape, found.0);
}

fn fields_of<'a>(layouts: &'a Layouts<'a>, ty: Option<ShapeId>) -> Option<&'a Shape>
    requires { IfSome ty (IsCurrent layouts.now) }
    ensures {
        IfSome result
          λ own. HasFields layouts.now ty own.now × (is_access_size own.now.tag.size ≡ true)
    }
{
    address::parts_of(layouts, ty?)
}

pub fn width_of_size(size: u64) -> Option<Width>
    requires { is_access_size size ≡ true }
    ensures { size_for result ≡ size }
{
    match size {
        0 => None,
        1 => Some(Width::W8),
        2 => Some(Width::W16),
        4 => Some(Width::W32),
        8 => Some(Width::W64),
        _ => unreachable!(),
    }
}

fn read_variant(out: &mut Builder, own: Reg, shape: &Shape, start: Addr)
    requires exist { HasRegister out.old own × HasAddress out.old start }
    requires given { is_access_size shape.now.tag.size ≡ true }
    ensures value { FindsVariant out.old out.new own shape.now start }
    ensures exists { Grows out.old out.new }
{
    let tag = shape.tag();
    let width = width_of_size(tag.size());
    let address = address::advance(out, start, tag.offset());
    access::load_into(out, own, width, address);

    let variant = decode_tag(out, shape, width, word(own));
    bound(out, shape, variant);
    out.set(own, variant);
}

/// With fewer variants a match is a few tests, and with more a table has too many rows.
const MIN_BOUNDED: u32 = 5;

const MAX_BOUNDED: u32 = 128;

/// Says that the number is below the count of variants, so that a switch needs no default.
fn bound(out: &mut Builder, shape: &Shape, variant: Word)
    requires { Has out.old variant }
    ensures value { Bounds out.old out.new shape.now variant }
    ensures exists { Grows out.old out.new }
{
    let count = shape.variant_count();
    if count < MIN_BOUNDED || count > MAX_BOUNDED {
        return;
    }
    if or_first(shape.untagged()) >= count as u64 {
        return;
    }
    out.assume(test(Cond::Ult, Width::W64, variant, number(count as u64)));
}

fn decode_tag(out: &mut Builder, shape: &Shape, width: Option<Width>, bits: Word) -> Word
    requires { Has out.old bits }
    ensures value { Decodes out.old out.new shape.now (256 ^ size_for width) bits result }
    ensures exists { Makes out.old out.new result }
{
    let Some(width) = width else {
        return number(or_first(shape.variant_of_tag(0)));
    };
    let int = Int {
        width,
        signed: false,
    };
    match Run::of(shape, int.all_ones() as u128 + 1) {
        Some(run) if is_worth_counting(shape) => {
            count_tags(out, int, run, shape.untagged(), bits)
        }
        _ => compare_tags(out, shape, width, bits),
    }
}

/// With two variants a comparison is as short, and its outcome is known to be one of the two.
fn is_worth_counting(shape: &Shape) -> bool {
    shape.variant_count() != 2
}

fn count_tags(out: &mut Builder, int: Int, run: Run, untagged: Option<u32>, bits: Word) -> Word
    requires { Has out.old bits }
    ensures value {
        Gives out.old out.new result λ regs. counted (run_from run) untagged int (operand regs bits)
    }
    ensures exists { Makes out.old out.new result }
{
    let steps = overflow::wrapping(out, BinOp::Sub, int, bits, number(run.first));
    let variant = out.binary(BinOp::Add, Size::S64, steps, number(run.lowest as u64));
    let Some(untagged) = untagged else {
        return variant;
    };

    let is_tagged = test(Cond::Ult, Width::W64, steps, number(run.count as u64));
    out.select(Class::Int, is_tagged, variant, number(untagged as u64))
}

fn compare_tags(out: &mut Builder, shape: &Shape, width: Width, bits: Word) -> Word
    requires { Has out.old bits }
    ensures value { Decodes out.old out.new shape.now (256 ^ size_for (Some width)) bits result }
    ensures exists { Makes out.old out.new result }
{
    let (mut variant, missing) = (shape.variant_count(), no_variant(shape));
    let tested = width_to_test(shape, width);
    let mut found = number(or_else(shape.untagged(), missing));
    while variant > 0 {
        variant -= 1;
        found = compare_tag(
            out,
            shape.tag_of_variant(variant),
            variant,
            tested,
            bits,
            found,
        );
    }
    found
}

fn compare_tag(
    out: &mut Builder,
    tag: Option<u64>,
    variant: u32,
    width: Width,
    bits: Word,
    otherwise: Word,
) -> Word
    requires { Has out.old bits × Has out.old otherwise }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            Fits (256 ^ size_for (Some width)) (to_maybe tag)
            → operand regs bits < 256 ^ size_for (Some width)
            → operand regs result
              ≡ compared (to_maybe tag) variant (operand regs bits) (operand regs otherwise)
    }
    ensures exists { Makes out.old out.new result }
{
    let Some(tag) = tag else { return otherwise };
    let is_this = test(Cond::Eq, width, bits, number(tag));
    out.select(Class::Int, is_this, number(variant as u64), otherwise)
}

/// What stands for a tag that no variant has. If that is no variant's number, a switch on the
/// result can go by the tag.
fn no_variant(shape: &Shape) -> u32 {
    let count = shape.variant_count();
    if count > 2 { count } else { 0 }
}

/// A switch can only go by a whole word.
fn width_to_test(shape: &Shape, width: Width) -> Width
    ensures { 256 ^ size_for (Some width) ≤ 256 ^ size_for (Some result) }
{
    if shape.variant_count() > 2 {
        Width::W64
    } else {
        width
    }
}

fn or_else(variant: Option<u32>, default: u32) -> u64
    ensures { result ≡ or_else (to_maybe variant) default }
{
    match variant {
        Some(number) => number as u64,
        None => default as u64,
    }
}

fn or_first(variant: Option<u32>) -> u64
    ensures { result ≡ Words.or_zero (to_maybe variant) }
{
    match variant {
        Some(number) => number as u64,
        None => 0,
    }
}
