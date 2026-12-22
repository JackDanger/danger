// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operands, places and rvalues.

ghost { from Rattle.antt.specs.Term use term_of };
ghost { use Rattle.mir.specs.Meaning };
ghost { from Rattle.quote.specs.Basic use quote_list };
ghost { use Rattle.quote.specs.Rvalues as spec };
ghost { use RattleLanguage.Syntax };
ghost { from std.List use map };

use crate::basic::{
    constructor, quote_bits, quote_each, quote_id, quote_index, quote_indices,
    quote_optional_index, quote_wide,
};
use crate::operators::{quote_binary_op, quote_intrinsic, quote_mode, quote_unary_op};
use crate::types::{quote_format, quote_ty};
use antt::Term;
use mir::{FunctionRef, GenericArg, List, Mask, Operand, Place, Projection, Rvalue, VectorOp};

pub fn quote_operand(operand: Operand) -> Term
    ensures { term_of result ≡ spec.quote_operand (Meaning.operand_of operand) }
{
    match operand {
        Operand::Copy(local) => constructor("copy").apply(quote_index(local)),
        Operand::Constant(ty, bits) => constructor("constant")
            .apply(quote_ty(ty))
            .apply(quote_bits(bits)),
        Operand::WideConstant(ty, bits) => constructor("constant")
            .apply(quote_ty(ty))
            .apply(quote_wide(bits)),
    }
}

pub fn quote_operands(list: List<'_, Operand>) -> Term
    ensures { term_of result ≡ quote_list spec.quote_operand (map Meaning.operand_of list) }
{
    quote_each(list, quote_operand)
}

pub fn quote_place(place: Place<'_>) -> Term
    ensures { term_of result ≡ spec.quote_place (Meaning.place_of place) }
{
    let Place {
        pointer,
        ty,
        projections,
    } = place;
    project(
        constructor("deref")
            .apply(quote_operand(pointer))
            .apply(quote_ty(ty)),
        projections,
    )
}

fn project(mut base: Term, mut projections: List<'_, Projection>) -> Term
    ensures {
        (place : Syntax.Place)
        → term_of base ≡ spec.quote_place place
        → term_of result ≡ spec.quote_place (Meaning.project place projections)
    }
{
    while let Some(projection) = projections.next() {
        base = match projection {
            Projection::Field(variant, index) => constructor("field_of")
                .apply(base)
                .apply(quote_index(variant))
                .apply(quote_index(index)),
            Projection::Element(index) => constructor("element_of")
                .apply(base)
                .apply(quote_operand(index)),
            Projection::Further(count) => constructor("further")
                .apply(base)
                .apply(quote_operand(count)),
            Projection::Unaligned => constructor("unaligned").apply(base),
        };
    }
    base
}

pub fn quote_generic_arg(argument: GenericArg) -> Term
    ensures { term_of result ≡ spec.quote_generic_arg (Meaning.generic_arg_of argument) }
{
    match argument {
        GenericArg::Known(index) => constructor("known").apply(quote_index(index)),
        GenericArg::FromTable(pointer) => constructor("from_table").apply(quote_operand(pointer)),
        GenericArg::TablePart(pointer, index) => constructor("table_part")
            .apply(quote_operand(pointer))
            .apply(quote_index(index)),
    }
}

pub fn quote_generic_args(list: List<'_, GenericArg>) -> Term
    ensures {
        term_of result ≡ quote_list spec.quote_generic_arg (map Meaning.generic_arg_of list)
    }
{
    quote_each(list, quote_generic_arg)
}

pub fn quote_function_ref(callee: FunctionRef<'_>) -> Term
    ensures { term_of result ≡ spec.quote_function_ref (Meaning.function_ref_of callee) }
{
    match callee {
        FunctionRef::Function(id, generics) => constructor("function")
            .apply(quote_id(id))
            .apply(quote_generic_args(generics)),
        FunctionRef::Method(witness, id, index, generics) => constructor("method")
            .apply(quote_generic_arg(witness))
            .apply(quote_id(id))
            .apply(quote_index(index))
            .apply(quote_generic_args(generics)),
        FunctionRef::Indirect(pointer) => constructor("indirect").apply(quote_operand(pointer)),
        FunctionRef::IndirectC(pointer) => constructor("indirect_c").apply(quote_operand(pointer)),
    }
}

pub fn quote_rvalue(rvalue: Rvalue<'_>) -> Term
    ensures { term_of result ≡ spec.quote_rvalue (Meaning.rvalue_of rvalue) }
{
    match rvalue {
        Rvalue::Operand(x) => constructor("operand").apply(quote_operand(x)),
        Rvalue::Unary(op, ty, x) => constructor("unary")
            .apply(quote_unary_op(op))
            .apply(quote_ty(ty))
            .apply(quote_operand(x)),
        Rvalue::Binary(op, ty, left, right) => constructor("binary")
            .apply(quote_binary_op(op))
            .apply(quote_ty(ty))
            .apply(quote_operand(left))
            .apply(quote_operand(right)),
        Rvalue::MulAdd(mode, ty, a, b, c) => constructor("mul_add")
            .apply(quote_mode(mode))
            .apply(quote_ty(ty))
            .apply(quote_operand(a))
            .apply(quote_operand(b))
            .apply(quote_operand(c)),
        Rvalue::Cast(from, to, x) => constructor("cast")
            .apply(quote_ty(from))
            .apply(quote_ty(to))
            .apply(quote_operand(x)),
        Rvalue::TruncatingCast(from, to, x) => constructor("truncating_cast")
            .apply(quote_ty(from))
            .apply(quote_ty(to))
            .apply(quote_operand(x)),
        Rvalue::SaturatingCast(from, to, x) => constructor("saturating_cast")
            .apply(quote_ty(from))
            .apply(quote_ty(to))
            .apply(quote_operand(x)),
        Rvalue::BitCast(from, to, x) => constructor("bit_cast")
            .apply(quote_ty(from))
            .apply(quote_ty(to))
            .apply(quote_operand(x)),
        Rvalue::RoundingCast(mode, from, to, x) => constructor("rounding_cast")
            .apply(quote_mode(mode))
            .apply(quote_ty(from))
            .apply(quote_ty(to))
            .apply(quote_operand(x)),
        Rvalue::ChooseBits(format, x) => constructor("choose_bits")
            .apply(quote_format(format))
            .apply(quote_operand(x)),
        Rvalue::Construct(ty, variant, fields) => constructor("construct")
            .apply(quote_ty(ty))
            .apply(quote_index(variant))
            .apply(quote_operands(fields)),
        Rvalue::Extract(x, variant, index) => constructor("extract")
            .apply(quote_operand(x))
            .apply(quote_index(variant))
            .apply(quote_index(index)),
        Rvalue::VariantOf(x) => constructor("variant_of").apply(quote_operand(x)),
        Rvalue::Load(place) => constructor("load").apply(quote_place(place)),
        Rvalue::AddressOf(place) => constructor("address_of").apply(quote_place(place)),
        Rvalue::VariantAt(place) => constructor("variant_at").apply(quote_place(place)),
        Rvalue::SizeOf(ty) => constructor("size_of").apply(quote_ty(ty)),
        Rvalue::AlignOf(ty) => constructor("align_of").apply(quote_ty(ty)),
        Rvalue::SizeFrom(argument) => constructor("size_from").apply(quote_generic_arg(argument)),
        Rvalue::AlignFrom(argument) => constructor("align_from").apply(quote_generic_arg(argument)),
        Rvalue::ConstValue(index) => constructor("const_value").apply(quote_index(index)),
        Rvalue::IsSame(first, second) => constructor("is_same")
            .apply(quote_generic_arg(first))
            .apply(quote_generic_arg(second)),
        Rvalue::FunctionPointer(callee) => constructor("function_pointer").apply(quote_function_ref(
            callee,
        )),
        Rvalue::CFunctionPointer(id) => constructor("c_function_pointer").apply(quote_id(id)),
        Rvalue::TablePointer(witness) => constructor("table_pointer").apply(quote_index(witness)),
        Rvalue::StaticPointer(id) => constructor("static_pointer").apply(quote_id(id)),
        Rvalue::ThreadLocalPointer(id) => constructor("thread_local_pointer").apply(quote_id(id)),
        Rvalue::Intrinsic(op, operands) => constructor("intrinsic")
            .apply(quote_intrinsic(op))
            .apply(quote_operands(operands)),
    }
}

fn quote_mask(mask: Mask) -> Term
    ensures { term_of result ≡ spec.quote_mask (Meaning.mask_of mask) }
{
    match mask {
        Mask::TrueLanes(x) => constructor("true_lanes").apply(quote_operand(x)),
        Mask::TopBits(x) => constructor("top_bits").apply(quote_operand(x)),
        Mask::SetBits(x) => constructor("set_bits").apply(quote_operand(x)),
        Mask::FirstLanes(count) => constructor("first_lanes").apply(quote_operand(count)),
    }
}

pub fn quote_vector_op(vector: VectorOp<'_>) -> Term
    ensures { term_of result ≡ spec.quote_vector_op (Meaning.vector_op_of vector) }
{
    match vector {
        VectorOp::EachLane(value) => constructor("each_lane").apply(quote_rvalue(value)),
        VectorOp::AllOnesIf(value) => constructor("all_ones_if").apply(quote_rvalue(value)),
        VectorOp::LaneIndices => constructor("lane_indices"),
        VectorOp::Select(mask, on_true, on_false) => constructor("select")
            .apply(quote_mask(mask))
            .apply(quote_operand(on_true))
            .apply(quote_operand(on_false)),
        VectorOp::Fold(op, start, lanes) => constructor("fold")
            .apply(quote_binary_op(op))
            .apply(quote_operand(start))
            .apply(quote_operand(lanes)),
        VectorOp::GetLane(lanes, index) => constructor("get_lane")
            .apply(quote_operand(lanes))
            .apply(quote_operand(index)),
        VectorOp::SetLane(lanes, index, value) => constructor("set_lane")
            .apply(quote_operand(lanes))
            .apply(quote_operand(index))
            .apply(quote_operand(value)),
        VectorOp::Shuffle(first, second, indices) => constructor("shuffle")
            .apply(quote_operand(first))
            .apply(quote_operand(second))
            .apply(quote_indices(indices)),
        VectorOp::ShuffleBy(first, second, indices) => constructor("shuffle_by")
            .apply(quote_operand(first))
            .apply(quote_operand(second))
            .apply(quote_operand(indices)),
        VectorOp::Swizzle(block, table, indices) => constructor("swizzle")
            .apply(quote_optional_index(block))
            .apply(quote_operand(table))
            .apply(quote_operand(indices)),
        VectorOp::ToBools(mask) => constructor("to_bools").apply(quote_mask(mask)),
        VectorOp::ToBitmask(x) => constructor("to_bitmask").apply(quote_operand(x)),
        VectorOp::FromArray(x) => constructor("from_array").apply(quote_operand(x)),
        VectorOp::ToArray(x) => constructor("to_array").apply(quote_operand(x)),
        VectorOp::Reinterpret(x) => constructor("reinterpret").apply(quote_operand(x)),
        VectorOp::MaskedLoad(mask, pointer, fallback) => constructor("masked_load")
            .apply(quote_mask(mask))
            .apply(quote_operand(pointer))
            .apply(quote_operand(fallback)),
        VectorOp::Gather(mask, pointer, fallback) => constructor("gather")
            .apply(quote_mask(mask))
            .apply(quote_operand(pointer))
            .apply(quote_operand(fallback)),
        VectorOp::MaskedStore(mask, pointer, source) => constructor("masked_store")
            .apply(quote_mask(mask))
            .apply(quote_operand(pointer))
            .apply(quote_operand(source)),
        VectorOp::Scatter(mask, pointer, source) => constructor("scatter")
            .apply(quote_mask(mask))
            .apply(quote_operand(pointer))
            .apply(quote_operand(source)),
        VectorOp::Sha256Rounds(state, words) => constructor("sha256_rounds")
            .apply(quote_operand(state))
            .apply(quote_operand(words)),
        VectorOp::Sha256Schedule(words) => constructor("sha256_schedule").apply(quote_operand(
            words,
        )),
    }
}
