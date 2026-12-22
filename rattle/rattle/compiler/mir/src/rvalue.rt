// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operands, places, and the values that a statement computes from them.

use crate::derive::Pack;
use crate::list::{List, copy_elements};
use crate::operator::{BinaryOp, Intrinsic, Mode, UnaryOp};
use crate::ty::{Format, TermIndex, Ty};
use base::ItemId;

/// A function's parameters and variables are numbered from zero, with the parameters first.
pub type Local = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Pack)]
pub enum Operand {
    Copy(Local),
    /// The bits are in two's complement, or are a float's pattern.
    Constant(Ty, u64),
    /// The same, for bits that need more than a `u64`.
    WideConstant(Ty, u128),
}

impl Operand {
    ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
    ghost { from RattleLanguage.Syntax use constant };

    /// Picks the smaller variant that holds the bits.
    #[inline]
    pub fn constant(ty: Ty, bits: u128) -> Operand
        ensures { operand_of result ≡ constant (ty_of ty) bits }
    {
        if bits <= u64::MAX as u128 {
            Operand::Constant(ty, bits as u64)
        } else {
            Operand::WideConstant(ty, bits)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Pack)]
pub enum Projection {
    /// A variant, and a field of it.
    Field(u32, u32),
    Element(Operand),
    /// The place of the same type that is this many further on.
    Further(Operand),
    Unaligned,
}

/// What `pointer` points to, as a `ty`, with each projection then applied in order.
#[derive(Debug, Drop, Pack)]
pub struct Place<'a> {
    pub pointer: Operand,
    pub ty: Ty,
    pub projections: List<'a, Projection>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Pack)]
pub enum GenericArg {
    Known(TermIndex),
    FromTable(Operand),
    TablePart(Operand, u32),
}

#[derive(Debug, Drop, Pack)]
pub enum FunctionRef<'a> {
    Function(ItemId, List<'a, GenericArg>),
    /// A witness, its trait, the method's index there, and the method's own generic arguments.
    Method(GenericArg, ItemId, u32, List<'a, GenericArg>),
    Indirect(Operand),
    IndirectC(Operand),
}

/// An operator carries the type of its operands, and a cast goes from its first type to its second.
#[derive(Debug, Drop, Pack)]
pub enum Rvalue<'a> {
    Operand(Operand),
    Unary(UnaryOp, Ty, Operand),
    Binary(BinaryOp, Ty, Operand, Operand),
    MulAdd(Mode, Ty, Operand, Operand, Operand),
    Cast(Ty, Ty, Operand),
    TruncatingCast(Ty, Ty, Operand),
    SaturatingCast(Ty, Ty, Operand),
    BitCast(Ty, Ty, Operand),
    RoundingCast(Mode, Ty, Ty, Operand),
    ChooseBits(Format, Operand),
    /// A variant, from its fields.
    Construct(Ty, u32, List<'a, Operand>),
    /// A value's variant, and a field of it.
    Extract(Operand, u32, u32),
    VariantOf(Operand),
    Load(Place<'a>),
    AddressOf(Place<'a>),
    VariantAt(Place<'a>),
    SizeOf(Ty),
    AlignOf(Ty),
    SizeFrom(GenericArg),
    AlignFrom(GenericArg),
    ConstValue(TermIndex),
    IsSame(GenericArg, GenericArg),
    FunctionPointer(FunctionRef<'a>),
    CFunctionPointer(ItemId),
    TablePointer(TermIndex),
    StaticPointer(ItemId),
    ThreadLocalPointer(ItemId),
    Intrinsic(Intrinsic<'a>, List<'a, Operand>),
}

/// Which lanes are active.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Pack)]
pub enum Mask {
    TrueLanes(Operand),
    TopBits(Operand),
    SetBits(Operand),
    FirstLanes(Operand),
}

#[derive(Debug, Drop, Pack)]
pub enum VectorOp<'a> {
    EachLane(Rvalue<'a>),
    AllOnesIf(Rvalue<'a>),
    LaneIndices,
    /// The lanes where the mask is true, and then those where it is false.
    Select(Mask, Operand, Operand),
    /// A scalar to start from, and a vector.
    Fold(BinaryOp, Operand, Operand),
    /// A vector and an index.
    GetLane(Operand, Operand),
    /// A vector, an index and a value.
    SetLane(Operand, Operand, Operand),
    /// Two vectors, and indices into both.
    Shuffle(Operand, Operand, List<'a, u32>),
    ShuffleBy(Operand, Operand, Operand),
    /// A block size, a table and indices.
    Swizzle(Option<u32>, Operand, Operand),
    ToBools(Mask),
    ToBitmask(Operand),
    FromArray(Operand),
    ToArray(Operand),
    Reinterpret(Operand),
    /// A pointer, and the lanes to use where the mask is false.
    MaskedLoad(Mask, Operand, Operand),
    Gather(Mask, Operand, Operand),
    /// A pointer, and the vector to store.
    MaskedStore(Mask, Operand, Operand),
    Scatter(Mask, Operand, Operand),
    /// The state, and then the words.
    Sha256Rounds(Operand, Operand),
    Sha256Schedule(Operand),
}

copy_elements!(Operand, Projection, GenericArg);
