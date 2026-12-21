// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that operators work on.

ghost { from Rattle.layout.types use layouts-Kind as Kind };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.to_mid.specs.Internal.Gathering use IsWidest };
ghost { from Rattle.to_mid.specs.Internal.Statements use scalar_of, width_for };
ghost { use Rattle.to_mid.specs.Internal.Words };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Kinds use covers_type, covers_word, is_number_kind
};
ghost { from Rattle.to_mid.specs.Internal.Words.Scalars use float_kind, integer_kind, kind_of };
ghost { from RattleLanguage.Options use is_some };

use ids::Class;
use machine::{Float, Width};
use mir::{Format, IntTy, Ty};
pub use o3_words::{I64, Int, U8, U32, U64, USIZE};

#[derive(Clone, Copy)]
pub enum Scalar {
    Bool,
    Int(Int),
    /// An integer of 128 bits, and whether it is signed.
    Long(bool),
    Float(Float),
}

impl Scalar {
    pub fn of(ty: Ty) -> Option<Scalar>
        ensures word { covers_word (ty_of ty) ≡ true → result ≡ scalar_of (ty_of ty) }
        ensures number { is_some result ≡ is_number_kind (Kind.Scalar ty) }
        ensures kind { result ≡ kind_of ty }
    {
        match ty {
            Ty::Unit | Ty::Term(_) => None,
            Ty::Bool => Some(Scalar::Bool),
            Ty::Usize | Ty::RawPointer | Ty::NonNull => Some(Scalar::Int(USIZE)),
            Ty::Isize => Some(Scalar::Int(Int {
                width: USIZE.width,
                signed: true,
            })),
            Ty::Int(ty) => Some(Scalar::of_integer(ty)),
            Ty::Float(format) | Ty::MaybeNan(format) => Some(Scalar::Float(float_of(format))),
        }
    }

    fn of_integer(ty: IntTy) -> Scalar
        ensures word {
            covers_type (ty_of (Ty.Int ty)) ≡ true → Some result ≡ scalar_of (ty_of (Ty.Int ty))
        }
        ensures kind { result ≡ integer_kind ty }
    {
        let signed = ty.is_signed();
        let width = match ty {
            IntTy::U8 | IntTy::I8 => Width::W8,
            IntTy::U16 | IntTy::I16 => Width::W16,
            IntTy::U32 | IntTy::I32 => Width::W32,
            IntTy::U64 | IntTy::I64 => Width::W64,
            IntTy::U128 | IntTy::I128 => return Scalar::Long(signed),
        };
        Scalar::Int(Int { width, signed })
    }

    pub fn class(self) -> Class {
        match self {
            Scalar::Float(..) => Class::Float,
            Scalar::Bool | Scalar::Int(_) | Scalar::Long(_) => Class::Int,
        }
    }
}

/// The width of a Boolean, a pointer or an integer that fits a word.
pub fn integer_width(ty: Ty) -> Option<Width>
    ensures { covers_word (ty_of ty) ≡ true → result ≡ Some (width_for (scalar_of (ty_of ty))) }
{
    match Scalar::of(ty) {
        Some(Scalar::Bool) => Some(Width::W8),
        Some(Scalar::Int(int)) => Some(int.width),
        _ => None,
    }
}

fn float_of(format: Format) -> Float
    ensures { result ≡ float_kind format }
{
    match format {
        Format::Binary32 => Float::F32,
        Format::Binary64 => Float::F64,
    }
}

pub fn bytes_in(width: Width) -> u32
    ensures { result ≡ Words.bytes_in width }
{
    match width {
        Width::W8 => 1,
        Width::W16 => 2,
        Width::W32 => 4,
        Width::W64 => 8,
    }
}

/// The widest access within this many bytes.
pub fn widest(bytes: u32) -> Width
    ensures { IsWidest bytes result }
{
    match bytes {
        0 | 1 => Width::W8,
        2 | 3 => Width::W16,
        4..=7 => Width::W32,
        _ => Width::W64,
    }
}

/// A mask of a word's low bytes.
pub fn low_bytes(count: u32) -> u64
    ensures { count ≤ 8 → result ≡ 256 ^ count - 1 }
{
    if count < 8 {
        !(u64::MAX << (8 * count))
    } else {
        u64::MAX
    }
}
