// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types and terms.

ghost { from Rattle.antt.specs.Term use term_of };
ghost { use Rattle.mir.specs.Meaning };
ghost { from Rattle.quote.specs.Basic use quote_list };
ghost { use Rattle.quote.specs.Types as spec };
ghost { from std.List use map };

use crate::basic::{
    constructor, ieee, quote_bits, quote_each, quote_id, quote_index, quote_indices,
};
use antt::Term;
use mir::{Format, IntTy, List, Ty};

pub fn quote_int_ty(ty: IntTy) -> Term
    ensures { term_of result ≡ spec.quote_int_ty (Meaning.int_ty_of ty) }
{
    match ty {
        IntTy::U8 => constructor("u8"),
        IntTy::U16 => constructor("u16"),
        IntTy::U32 => constructor("u32"),
        IntTy::U64 => constructor("u64"),
        IntTy::U128 => constructor("u128"),
        IntTy::I8 => constructor("i8"),
        IntTy::I16 => constructor("i16"),
        IntTy::I32 => constructor("i32"),
        IntTy::I64 => constructor("i64"),
        IntTy::I128 => constructor("i128"),
    }
}

pub fn quote_format(format: Format) -> Term
    ensures { term_of result ≡ spec.quote_format (Meaning.format_of format) }
{
    match format {
        Format::Binary32 => ieee("Float", "binary32"),
        Format::Binary64 => ieee("Float", "binary64"),
    }
}

pub fn quote_ty(ty: Ty) -> Term
    ensures { term_of result ≡ spec.quote_ty (Meaning.ty_of ty) }
{
    match ty {
        Ty::Unit => constructor("unit"),
        Ty::Bool => constructor("bool"),
        Ty::Usize => constructor("usize"),
        Ty::Isize => constructor("isize"),
        Ty::RawPointer => constructor("raw_pointer"),
        Ty::NonNull => constructor("non_null"),
        Ty::Int(ty) => constructor("int").apply(quote_int_ty(ty)),
        Ty::Float(format) => constructor("float").apply(quote_format(format)),
        Ty::MaybeNan(format) => constructor("maybe_nan").apply(quote_format(format)),
        Ty::Term(index) => constructor("generic").apply(quote_index(index)),
    }
}

pub fn quote_types(list: List<'_, Ty>) -> Term
    ensures { term_of result ≡ quote_list spec.quote_ty (map Meaning.ty_of list) }
{
    quote_each(list, quote_ty)
}

fn quote_term(term: mir::Term<'_>) -> Term
    ensures { term_of result ≡ spec.quote_term (Meaning.term_of term) }
{
    match term {
        mir::Term::Type(ty) => constructor("type_term").apply(quote_ty(ty)),
        mir::Term::FixedArray(ty, length) => constructor("type_term").apply(
            constructor("array")
                .apply(quote_ty(ty))
                .apply(quote_bits(length)),
        ),
        mir::Term::FixedSimd(lane, count) => constructor("type_term").apply(
            constructor("simd")
                .apply(quote_ty(lane))
                .apply(quote_index(count)),
        ),
        mir::Term::MaybeUninit(ty) => constructor("type_term").apply(constructor(
            "maybe_uninit",
        ).apply(quote_ty(ty))),
        mir::Term::Const(value) => constructor("const_term").apply(quote_bits(value)),
        mir::Term::Named(id, arguments) => constructor("named_term")
            .apply(quote_id(id))
            .apply(quote_indices(arguments)),
        mir::Term::Array(element, length) => constructor("array_term")
            .apply(quote_index(element))
            .apply(quote_index(length)),
        mir::Term::Simd(lane, count) => constructor("simd_term")
            .apply(quote_index(lane))
            .apply(quote_index(count)),
        mir::Term::Impl(id, arguments) => constructor("impl_term")
            .apply(quote_id(id))
            .apply(quote_indices(arguments)),
        mir::Term::Part(witness, index) => constructor("part_term")
            .apply(quote_index(witness))
            .apply(quote_index(index)),
        mir::Term::Apply(witness, arguments) => constructor("apply_term")
            .apply(quote_index(witness))
            .apply(quote_indices(arguments)),
    }
}

pub fn quote_terms<'a>(list: List<'a, mir::Term<'a>>) -> Term
    ensures { term_of result ≡ quote_list spec.quote_term (map Meaning.term_of list) }
{
    quote_each(list, quote_term)
}
