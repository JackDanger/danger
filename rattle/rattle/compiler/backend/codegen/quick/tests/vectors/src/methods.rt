// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The probe as a library has it: small functions, and vectors inside other types.

use crate::harness::{Group, NEVER_INLINED, Subject, helper_id};
use crate::writer::{BYTE, WORD, Writer};
use base::ItemId;
use mir::BinaryOp::{BitAnd, BitXor, Eq};
use mir::Operand::{Constant, Copy};
use mir::{
    Declaration, GenericArg, Generics, IntTy, List, Operand, PackedDeclaration, Repr, Rvalue, Term,
    TermIndex, Ty, TypeDefinition, VectorOp,
};

const VARIANT: Ty = Ty::Int(IntTy::U32);

/// Each has one generic parameter, a type.
const MASK: u64 = 800;

const TAGGED: u64 = 801;

const MAYBE: u64 = 802;

const FROM_ARRAY: u64 = 0;

const SPLAT: u64 = 1;

const EQUAL: u64 = 2;

const BITMASK: u64 = 3;

/// Where a set of the four functions starts.
const FIXED: u64 = 0;

const GENERIC: u64 = 10;

const CALLED: u64 = NEVER_INLINED;

const PASS_TAGGED: u64 = NEVER_INLINED + 10;

const PASS_MAYBE: u64 = NEVER_INLINED + 11;

/// The first two are probes once they are inlined.
pub fn methods() -> Group {
    let mut group = Group::new("methods");
    declare(&mut group, MASK, &[List::new(&[Ty::Term(0)])]);
    declare(&mut group, TAGGED, &[List::new(&[BYTE, Ty::Term(0)])]);
    declare(
        &mut group,
        MAYBE,
        &[List::empty(), List::new(&[Ty::Term(0)])],
    );
    for first in [FIXED, GENERIC, CALLED] {
        define(&mut group, first);
    }
    pass(&mut group, PASS_TAGGED, TAGGED);
    pass(&mut group, PASS_MAYBE, MAYBE);

    probe(&mut group, "inlined", FIXED);
    probe(&mut group, "generic", GENERIC);
    probe(&mut group, "called", CALLED);
    tagged(&mut group);
    maybe(&mut group);
    group
}

fn declare(group: &mut Group, id: u64, variants: &[List<'_, Ty>]) {
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        variants: List::new(variants),
        repr: Repr::default(),
        hides_niche: false,
    }));
    group
        .declarations
        .push((ItemId::from_bits(id), declaration));
}

#[derive(Clone, Copy)]
struct Types {
    array: Ty,
    simd: TermIndex,
    mask: Ty,
}

/// The count is the first generic parameter, if there is one.
fn types(w: &mut Writer, is_generic: bool) -> Types {
    let (array, simd) = if is_generic {
        let lane = w.term(Term::Type(BYTE));
        (w.term(Term::Array(lane, 0)), w.term(Term::Simd(lane, 0)))
    } else {
        (
            w.term(Term::FixedArray(BYTE, 16)),
            w.term(Term::FixedSimd(BYTE, 16)),
        )
    };
    Types {
        array: Ty::Term(array),
        simd,
        mask: w.named(ItemId::from_bits(MASK), &[simd]),
    }
}

fn define(group: &mut Group, first: u64) {
    let is_generic = first == GENERIC;
    for method in [FROM_ARRAY, SPLAT, EQUAL, BITMASK] {
        let mut w = Writer::new(is_generic as u32);
        let own = types(&mut w, is_generic);
        let simd = Ty::Term(own.simd);
        let (ty, value) = if method == FROM_ARRAY {
            let elements = w.parameter(own.array);
            (simd, w.vector(simd, VectorOp::FromArray(elements)))
        } else if method == SPLAT {
            let byte = Rvalue::Operand(w.parameter(BYTE));
            (simd, w.vector(simd, VectorOp::EachLane(byte)))
        } else if method == EQUAL {
            let (a, b) = (w.parameter(simd), w.parameter(simd));
            let test = Rvalue::Binary(Eq, BYTE, a, b);
            let ones = [w.vector(simd, VectorOp::AllOnesIf(test))];
            let mask = Rvalue::Construct(own.mask, 0, List::new(&ones));
            (own.mask, w.compute(own.mask, mask))
        } else {
            let mask = w.parameter(own.mask);
            let ones = w.compute(simd, Rvalue::Extract(mask, 0, 0));
            (WORD, w.bitmask(ones))
        };
        group
            .helpers
            .push((helper_id(first + method), w.finish(ty, value)));
    }
}

fn probe(group: &mut Group, name: &str, first: u64) {
    let mut s = Subject::new();
    let own = types(&mut s.w, false);
    let mut counts = Vec::new();
    if first == GENERIC {
        counts.push(GenericArg::Known(s.w.term(Term::Const(16))));
    }

    let simd = Ty::Term(own.simd);
    let (elements, byte) = (s.w.load(s.data, 5, own.array), s.w.truncated(BYTE, s.word));
    let id = helper_id(first + FROM_ARRAY);
    let bytes = s.w.call_generic(simd, id, &counts, &[elements]);
    let id = helper_id(first + SPLAT);
    let wanted = s.w.call_generic(simd, id, &counts, &[byte]);
    let id = helper_id(first + EQUAL);
    let mask = s.w.call_generic(own.mask, id, &counts, &[bytes, wanted]);
    let id = helper_id(first + BITMASK);
    let bits = s.w.call_generic(WORD, id, &counts, &[mask]);
    group.add(name, s, bits);
}

fn around(w: &mut Writer, id: u64) -> (Ty, Ty) {
    let simd = w.term(Term::FixedSimd(BYTE, 16));
    (Ty::Term(simd), w.named(ItemId::from_bits(id), &[simd]))
}

fn pass(group: &mut Group, helper: u64, id: u64) {
    let mut w = Writer::new(0);
    let (_, outer) = around(&mut w, id);
    let value = w.parameter(outer);
    group
        .helpers
        .push((helper_id(helper), w.finish(outer, value)));
}

fn tagged(group: &mut Group) {
    let mut s = Subject::new();
    let (simd, outer) = around(&mut s.w, TAGGED);
    let fields = [
        s.w.truncated(BYTE, s.word),
        s.w.load_lanes(s.data, 9, BYTE, 16),
    ];
    let made =
        s.w.compute(outer, Rvalue::Construct(outer, 0, List::new(&fields)));
    let back = s.w.call(outer, helper_id(PASS_TAGGED), &[made]);
    let byte = s.w.compute(BYTE, Rvalue::Extract(back, 0, 0));
    let bytes = s.w.compute(simd, Rvalue::Extract(back, 0, 1));
    let changed = s.w.lanes(BitXor, BYTE, 16, bytes, byte);
    s.w.store_lanes(s.data, 96, BYTE, 16, changed);
    let bits = s.w.bitmask(changed);
    group.add("tagged", s, bits);
}

fn maybe(group: &mut Group) {
    let mut s = Subject::new();
    let (simd, outer) = around(&mut s.w, MAYBE);
    let none: [Operand; 0] = [];
    let empty =
        s.w.compute(outer, Rvalue::Construct(outer, 0, List::new(&none)));
    let chosen = s.w.variable(outer, empty);

    let bit = s.w.binary(BitAnd, WORD, s.word, Constant(WORD, 1));
    let is_even = s.w.test(Eq, WORD, bit, Constant(WORD, 0));
    s.w.open();
    let fields = [s.w.load_lanes(s.data, 9, BYTE, 16)];
    let full =
        s.w.compute(outer, Rvalue::Construct(outer, 1, List::new(&fields)));
    s.w.assign(chosen, full);
    s.w.close_if(is_even);

    let back = s.w.call(outer, helper_id(PASS_MAYBE), &[Copy(chosen)]);
    let result = s.w.variable(WORD, Constant(WORD, 1 << 40));
    let variant = s.w.compute(VARIANT, Rvalue::VariantOf(back));
    let is_full = s.w.test(Eq, VARIANT, variant, Constant(VARIANT, 1));
    s.w.open();
    let bytes = s.w.compute(simd, Rvalue::Extract(back, 1, 0));
    let bits = s.w.bitmask(bytes);
    s.w.assign(result, bits);
    s.w.close_if(is_full);
    group.add("maybe", s, Copy(result));
}
