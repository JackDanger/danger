// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators on integers of 128 bits that tell of an overflow.

use crate::harness::{Group, NEVER_INLINED, Subject, helper_id};
use crate::writer::{BYTE, WORD, Writer};
use base::ItemId;
use mir::BinaryOp::Shr;
use mir::Mode::Strict;
use mir::Operand::{Constant, WideConstant};
use mir::WideOp::{OverflowingAdd, OverflowingMul, OverflowingSub};
use mir::{
    Declaration, Generics, IntTy, Intrinsic, List, Operand, PackedDeclaration, PackedFunction,
    Repr, Rvalue, Term, Ty, TypeDefinition, WideOp,
};

const PAIR: u64 = 800;

const FIRST_HELPER: u64 = NEVER_INLINED + 20;

/// Next to the ends of both ranges and of each word.
const EDGES: [u128; 16] = [
    0,
    1,
    2,
    1 << 63,
    (1 << 64) - 1,
    1 << 64,
    (1 << 64) + 1,
    (1 << 65) - 1,
    (1 << 127) - 1,
    1 << 127,
    (1 << 127) + 1,
    u128::MAX << 64,
    u128::MAX << 63,
    u128::MAX / 3,
    u128::MAX - 1,
    u128::MAX,
];

pub fn add_to(group: &mut Group) {
    declare_pair(group);
    let mut next = FIRST_HELPER;
    for ty in [IntTy::U128, IntTy::I128].map(Ty::Int) {
        for op in [OverflowingAdd, OverflowingSub, OverflowingMul] {
            let id = helper_id(next);
            group.helpers.push((id, helper(op, ty)));
            group.wanted.push(id);
            on_edges(group, id, ty);
            on_data(group, op, ty);
            next += 1;
        }
    }
}

fn declare_pair(group: &mut Group) {
    let fields = [List::new(&[Ty::Term(0), Ty::Bool])];
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        variants: List::new(&fields),
        repr: Repr::default(),
        hides_niche: false,
    }));
    group
        .declarations
        .push((ItemId::from_bits(PAIR), declaration));
}

/// Mixes both words into the hash.
fn mix_long(w: &mut Writer, hash: Operand, ty: Ty, value: Operand) -> Operand {
    let low = w.widened(ty, value);
    let moved = w.binary(Shr(Strict), ty, value, Constant(BYTE, 64));
    let high = w.widened(ty, moved);
    let hash = w.mix(hash, low);
    w.mix(hash, high)
}

fn apply(w: &mut Writer, hash: Operand, op: WideOp, ty: Ty, operands: [Operand; 2]) -> Operand {
    let term = w.term(Term::Type(ty));
    let pair = w.named(ItemId::from_bits(PAIR), &[term]);
    let name = Intrinsic::Wide(op, pair);
    let both = w.compute(pair, Rvalue::Intrinsic(name, List::new(&operands)));
    let wrapped = w.compute(ty, Rvalue::Extract(both, 0, 0));
    let flag = w.compute(Ty::Bool, Rvalue::Extract(both, 0, 1));
    let bit = w.compute(WORD, Rvalue::Cast(Ty::Bool, WORD, flag));
    let hash = mix_long(w, hash, ty, wrapped);
    w.mix(hash, bit)
}

fn helper(op: WideOp, ty: Ty) -> PackedFunction {
    let mut w = Writer::new(0);
    let (hash, left, right) = (w.parameter(WORD), w.parameter(ty), w.parameter(ty));
    let hash = apply(&mut w, hash, op, ty, [left, right]);
    w.finish(WORD, hash)
}

/// The operands aren't known where the operator is compiled.
fn on_edges(group: &mut Group, id: ItemId, ty: Ty) {
    let mut s = Subject::new();
    let mut hash = s.word;
    for left in EDGES {
        for right in EDGES {
            let arguments = [hash, WideConstant(ty, left), WideConstant(ty, right)];
            hash = s.w.call(WORD, id, &arguments);
        }
    }
    group.add("edges", s, hash);
}

/// Neither operand is known, or one, or both.
fn on_data(group: &mut Group, op: WideOp, ty: Ty) {
    let mut s = Subject::new();
    let (first, second) = (s.w.load(s.data, 0, ty), s.w.load(s.data, 32, ty));
    let mut hash = apply(&mut s.w, s.word, op, ty, [first, second]);
    hash = apply(&mut s.w, hash, op, ty, [first, first]);
    for (index, &edge) in EDGES.iter().enumerate() {
        let known = WideConstant(ty, edge);
        let other = WideConstant(ty, EDGES[(5 * index + 3) % EDGES.len()]);
        for operands in [[first, known], [known, second], [known, other]] {
            hash = apply(&mut s.w, hash, op, ty, operands);
        }
    }
    group.add("data", s, hash);
}
