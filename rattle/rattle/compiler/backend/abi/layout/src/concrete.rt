// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles for types, const arguments and witnesses.

ghost { from Rattle.layout.specs.Handles use is_scalar };
ghost { from Rattle.layout.specs.Internal.Lookups use scalar_at, scalar_index };
ghost { from Rattle.layout.specs.Internal.Ranges use is_list };
ghost { from Rattle.layout.specs.TheConstants use concrete-FIRST_NODE as FIRST_NODE };
ghost { from RattleLemmas.Tests use IsTrue };

use base::ItemId;
use mir::{Format, IntTy, TermIndex, Ty};

/// A type, a const argument or a witness. Unless it is a scalar, it means something only to the
/// table that made it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Concrete {
    pub(crate) index: u32,
}

const SCALARS: [Ty; 18] = [
    Ty::Unit,
    Ty::Bool,
    Ty::RawPointer,
    Ty::NonNull,
    Ty::Float(Format::Binary32),
    Ty::Float(Format::Binary64),
    Ty::MaybeNan(Format::Binary32),
    Ty::MaybeNan(Format::Binary64),
    Ty::Int(IntTy::U8),
    Ty::Int(IntTy::I8),
    Ty::Int(IntTy::U16),
    Ty::Int(IntTy::I16),
    Ty::Int(IntTy::U32),
    Ty::Int(IntTy::I32),
    Ty::Int(IntTy::U64),
    Ty::Int(IntTy::I64),
    Ty::Int(IntTy::U128),
    Ty::Int(IntTy::I128),
];

/// Lower indices stand for the scalars, and the rest for a table's nodes.
pub(crate) const FIRST_NODE: u32 = 18;

/// A list of generic arguments, as the index of its last node.
pub(crate) type Arguments = u32;

pub(crate) const NO_ARGUMENTS: Arguments = 0;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Node {
    /// Whatever value this parameter or term of the item at hand has.
    Unknown(TermIndex),
    Array(Concrete, u64),
    Simd(Concrete, u64),
    MaybeUninit(Concrete),
    Instance(Arguments, ItemId),
    Const(u64),
    Witness(Arguments, ItemId),
    /// A list with one more argument.
    Argument(Arguments, Concrete),
}

/// How a value is made of handles.
#[derive(Clone, Copy)]
pub enum Former {
    Array(Concrete, u64),
    Simd(Concrete, u64),
    MaybeUninit(Concrete),
    Const(u64),
    /// A struct or an enum, at generic arguments.
    Instance(ItemId),
    /// An impl, likewise.
    Witness(ItemId),
}

impl Concrete {
    /// `usize` is `u64`, and `isize` is `i64`.
    #[inline]
    pub fn scalar(ty: Ty) -> Self
        requires { is_scalar ty ≡ true }
        ensures { result.index ≡ scalar_index ty }
    {
        let index = match ty {
            Ty::Unit => 0,
            Ty::Bool => 1,
            Ty::RawPointer => 2,
            Ty::NonNull => 3,
            Ty::Float(Format::Binary32) => 4,
            Ty::Float(Format::Binary64) => 5,
            Ty::MaybeNan(Format::Binary32) => 6,
            Ty::MaybeNan(Format::Binary64) => 7,
            Ty::Int(IntTy::U8) => 8,
            Ty::Int(IntTy::I8) => 9,
            Ty::Int(IntTy::U16) => 10,
            Ty::Int(IntTy::I16) => 11,
            Ty::Int(IntTy::U32) => 12,
            Ty::Int(IntTy::I32) => 13,
            Ty::Int(IntTy::U64) | Ty::Usize => 14,
            Ty::Int(IntTy::I64) | Ty::Isize => 15,
            Ty::Int(IntTy::U128) => 16,
            Ty::Int(IntTy::I128) => 17,
            Ty::Term(_) => unreachable!(),
        };
        Concrete { index }
    }

    #[inline]
    pub(crate) fn as_scalar(self) -> Option<Ty>
        ensures { result ≡ scalar_at self }
    {
        SCALARS.get(self.index as usize).copied()
    }

    #[inline]
    pub(crate) fn is_scalar(self) -> bool
        ensures { IsTrue result ↔ (self.index < FIRST_NODE) }
    {
        self.index < FIRST_NODE
    }
}

impl Node {
    #[inline]
    pub(crate) fn is_list(&self) -> bool
        ensures { result ≡ is_list self.now }
    {
        match *self {
            Node::Argument(..) => true,
            _ => false,
        }
    }

    #[inline]
    pub(crate) fn hash(&self) -> usize {
        let (small, large) = match *self {
            Node::Unknown(index) => (index, 0),
            Node::Array(inner, count) | Node::Simd(inner, count) => (inner.index, count),
            Node::MaybeUninit(inner) => (inner.index, 0),
            Node::Instance(list, id) | Node::Witness(list, id) => (list, id.to_bits()),
            Node::Const(number) => (0, number),
            Node::Argument(list, last) => (list, last.index as u64),
        };
        const ODD: u64 = 0x9e37_79b9_7f4a_7c15;
        let mixed = (small as u64).wrapping_mul(ODD) ^ large;
        (mixed.wrapping_mul(ODD) >> 32) as usize
    }
}
