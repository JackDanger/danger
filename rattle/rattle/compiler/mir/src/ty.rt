// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types and terms.

use crate::derive::Pack;
use crate::list::{Element, List, copy_elements};
use base::ItemId;

/// An item's generic parameters and terms are numbered from zero, with the parameters first.
pub type TermIndex = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Pack)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl IntTy {
    ghost { from Rattle.mir.specs.Meaning use int_ty_of };
    ghost { from RattleLanguage.Value use is_signed, width };

    /// In bits.
    #[inline]
    pub fn width(self) -> u32
        ensures { result ≡ width (int_ty_of self) }
    {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 => 64,
            IntTy::U128 | IntTy::I128 => 128,
        }
    }

    #[inline]
    pub fn is_signed(self) -> bool
        ensures { result ≡ is_signed (int_ty_of self) }
    {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128
        )
    }
}

/// `f32` or `f64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Pack)]
pub enum Format {
    Binary32,
    Binary64,
}

/// A scalar, or a type that one of the item's terms names. Two terms can name the same type, so
/// `==` compares only how types are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Pack)]
pub enum Ty {
    Unit,
    Bool,
    Usize,
    Isize,
    RawPointer,
    NonNull,
    Int(IntTy),
    Float(Format),
    MaybeNan(Format),
    /// One of the item's generic parameters or terms.
    Term(TermIndex),
}

/// A type, a const argument or a witness, made from earlier ones.
#[derive(Debug, Drop, Pack)]
pub enum Term<'a> {
    Type(Ty),
    /// An array whose length is a number, where `Array`'s is a term.
    FixedArray(Ty, u64),
    FixedSimd(Ty, u32),
    MaybeUninit(Ty),
    Named(ItemId, List<'a, TermIndex>),
    Const(u64),
    /// An element type and a length.
    Array(TermIndex, TermIndex),
    /// A lane type and a number of lanes.
    Simd(TermIndex, TermIndex),
    Impl(ItemId, List<'a, TermIndex>),
    /// A witness's associated type or supertrait, by its index.
    Part(TermIndex, u32),
    /// A witness with more arguments.
    Apply(TermIndex, List<'a, TermIndex>),
}

copy_elements!(Ty);

impl<'a> Element<'a> for Term<'a> {
    fn copy(&self) -> Self {
        match self {
            Term::Type(ty) => Term::Type(*ty),
            Term::FixedArray(element, length) => Term::FixedArray(*element, *length),
            Term::FixedSimd(lane, count) => Term::FixedSimd(*lane, *count),
            Term::MaybeUninit(ty) => Term::MaybeUninit(*ty),
            Term::Named(id, arguments) => Term::Named(*id, arguments.copy()),
            Term::Const(n) => Term::Const(*n),
            Term::Array(element, length) => Term::Array(*element, *length),
            Term::Simd(lane, count) => Term::Simd(*lane, *count),
            Term::Impl(id, arguments) => Term::Impl(*id, arguments.copy()),
            Term::Part(witness, index) => Term::Part(*witness, *index),
            Term::Apply(witness, arguments) => Term::Apply(*witness, arguments.copy()),
        }
    }
}
