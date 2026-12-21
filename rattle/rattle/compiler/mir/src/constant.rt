// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The initial values of statics.

ghost {
  from Rattle.mir.specs.Constants use
    IsSingle, TakesConstant, add_constant, add_constants, byte_constants, constant_of, constants_of,
    element_of
};
ghost { use Rattle.mir.specs.Internal.Grammar };
ghost { from Rattle.mir.specs.Internal.Parser use IsWhole, Raw };
ghost { use Rattle.mir.specs.Internal.Shapes };
ghost { from Rattle.mir.specs.Internal.Sound use AcceptsAll, SpellsAll };
ghost { from Rattle.mir.types use constant-Constant as Constant_variants_ };
ghost { from RattleLanguage.Syntax use no_constants };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::bytes::{Reader, Writer};
use crate::derive::Pack;
use crate::list::{Element, List};
use crate::pack::Pack;
use crate::pending::Pending;
use crate::raw::{RawBuf, RawList};
use crate::ty::{IntTy, TermIndex, Ty};
use base::ItemId;
use std::fmt;
use std::marker::Model;

/// A value that the defining crate has already computed.
#[derive(Debug, Drop, Pack)]
pub enum Constant<'a> {
    Scalar(Ty, u128),
    /// A variant, from its fields.
    Aggregate(Ty, u32, Constants<'a>),
    Function(ItemId, List<'a, TermIndex>),
    Table(TermIndex),
    /// A pointer to an offset in a static.
    Static(ItemId, u64),
    /// An array of this many elements, which are all the same.
    Repeat(Ty, u64, Repeated<'a>),
}

impl<'a> Constant<'a> {
    pub(crate) fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        match self {
            Constant::Scalar(ty, bits) => Constant::Scalar(*ty, *bits),
            Constant::Aggregate(ty, variant, fields) => {
                Constant::Aggregate(*ty, *variant, fields.copy())
            }
            Constant::Function(id, arguments) => Constant::Function(*id, arguments.copy()),
            Constant::Table(witness) => Constant::Table(*witness),
            Constant::Static(id, offset) => Constant::Static(*id, *offset),
            Constant::Repeat(ty, count, element) => Constant::Repeat(*ty, *count, element.copy()),
        }
    }
}

/// The fields of an aggregate, which iterates over them.
///
/// If the list counts no element, each of its bytes is a `u8`. So a string takes only its own length.
#[derive(Drop)]
pub struct Constants<'a> {
    raw: RawList<'a>,
    ghost invariant: {
        AcceptsAll Shapes.constant raw
    },
}

impl<'a> Model for Constants<'a> {
    ghost Value = { Raw };

    ghost Constants = {
        λ raw. raw
    };
}

impl<'a> Constants<'a> {
    /// A `u8` for each byte.
    pub fn from_bytes(bytes: &'a [u8]) -> Self
        ensures { constants_of result ≡ byte_constants bytes.now }
    {
        Constants {
            raw: RawList::uncounted(bytes),
        }
    }

    /// Gives what `from_bytes` was given, unless the list counts its elements.
    pub fn as_bytes(&self) -> Option<&'a [u8]>
        ensures { IfSome result λ bytes. constants_of self.now ≡ byte_constants bytes.now }
    {
        if self.raw.len() == 0 {
            Some(self.raw.bytes())
        } else {
            None
        }
    }

    pub fn len(&self) -> usize
        ensures { result ≡ 0 → constants_of self.now ≡ no_constants }
    {
        if self.raw.len() == 0 {
            return self.raw.bytes().len();
        }
        self.raw.len() as usize
    }

    /// Whether there are several, and each is written as the first is.
    pub fn are_copies(&self) -> bool {
        let mut rest = self.copy();
        rest.next();
        rest.len() > 0 && self.raw.bytes().starts_with(rest.raw.bytes())
    }

    pub fn empty() -> Self
        ensures { constants_of result ≡ no_constants }
    {
        Constants {
            raw: RawList::empty(),
        }
    }

    pub(crate) fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        Constants {
            raw: self.raw.copy(),
        }
    }
}

impl<'a, level l> Iterator<l> for Constants<'a> {
    type Item = Constant<'a>;

    ghost next_gives = {
        λ before item after. Lift {0, l} (TakesConstant before item after)
    };

    ghost { use Rattle.mir.specs.Bounds as bounds };
    ghost { use Rattle.mir.specs.Parts as counting };

    ghost remaining = { record { at_most = λ it. counting.count (constants_of it); shrinks = λ _ _ _ step _. bounds.fewer_constants step.lower } };

    #[inline(always)]
    fn next(&mut self) -> Option<Constant<'a>> {
        if self.raw.len() == 0 {
            let (byte, rest) = self.raw.bytes().split_first()?;
            self.raw = RawList::uncounted(rest);
            return Some(Constant::Scalar(Ty::Int(IntTy::U8), *byte as u128));
        }

        let first = self.raw.next();
        // Any bytes after the last element aren't part of the list.
        if self.raw.len() == 0 {
            self.raw = RawList::empty();
            return first;
        }
        first
    }
}

impl<'a> Clone for Constants<'a> {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ source clone. clone ≡ source };
    ghost exact = { always };

    fn clone(&self) -> Self {
        self.copy()
    }
}

impl<'a> Pack<'a> for Constants<'a> {
    #[inline]
    fn write(&self, out: &mut Writer) {
        self.raw.write(out);
    }

    #[inline(always)]
    fn read(input: &mut Reader<'a>) -> Self {
        Constants {
            raw: RawList::read(input),
        }
    }

    #[inline]
    fn check(input: &mut Reader<'a>, pending: &mut Pending<'a>) -> bool {
        let Some(list) = RawList::take(input) else {
            return false;
        };
        pending.add_aggregate(list);
        true
    }
}

/// The element of a repeat. It is packed as a list of one.
#[derive(Drop)]
pub struct Repeated<'a> {
    raw: RawList<'a>,
    ghost invariant: {
        (raw.count ≡ 1) × AcceptsAll Shapes.constant raw
    },
}

impl<'a> Model for Repeated<'a> {
    ghost Value = { Raw };

    ghost Repeated = {
        λ raw. raw
    };
}

impl<'a> Repeated<'a> {
    pub fn get(&self) -> Constant<'a>
        ensures { constant_of result ≡ element_of self.now }
    {
        self.raw.first()
    }

    pub fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        Repeated {
            raw: self.raw.copy(),
        }
    }
}

impl<'a> Pack<'a> for Repeated<'a> {
    fn write(&self, out: &mut Writer) {
        self.raw.write(out);
    }

    fn read(input: &mut Reader<'a>) -> Self {
        Repeated {
            raw: RawList::read(input),
        }
    }

    fn check(input: &mut Reader<'a>, pending: &mut Pending<'a>) -> bool {
        let Some(list) = RawList::take(input) else {
            return false;
        };
        if list.len() != 1 {
            return false;
        }
        pending.add_aggregate(list);
        true
    }
}

/// The fields of an aggregate, as they are written.
#[derive(Drop)]
pub struct ConstantBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole Grammar.constant raw × SpellsAll Shapes.constant raw
    },
}

impl Model for ConstantBuf {
    ghost Value = { Raw };

    ghost ConstantBuf = {
        λ raw. raw
    };
}

/// The number of this variant of `Constant`.
const AGGREGATE: u8 = 1;

/// The number of this variant of `Constant`.
const REPEAT: u8 = 5;

impl ConstantBuf {
    pub fn new() -> Self
        ensures { constants_of result ≡ no_constants }
    {
        ConstantBuf { raw: RawBuf::new() }
    }

    #[inline(always)]
    pub fn push(&mut self, constant: &Constant<'_>)
        ensures {
            constants_of self.new ≡ add_constant (constants_of self.old) (constant_of constant.now)
        }
    {
        self.raw.push(constant);
    }

    /// Moves the fields, as `BodyBuf::push_block` moves a body.
    pub fn push_aggregate(&mut self, ty: Ty, variant: u32, fields: &mut ConstantBuf)
        ensures {
            constants_of self.new
            ≡ add_constant
                (constants_of self.old)
                (constant_of (Constant_variants_.Aggregate ty variant fields.old))
        }
    {
        self.raw.start_variant(AGGREGATE);
        self.raw.write_part(&ty);
        self.raw.write_part(&variant);
        self.raw.move_part(&mut fields.raw);
    }

    /// Moves the element.
    pub fn push_repeat(&mut self, ty: Ty, count: u64, element: &mut ConstantBuf)
        requires { IsSingle element.old }
        ensures {
            constants_of self.new
            ≡ add_constant
                (constants_of self.old)
                (constant_of (Constant_variants_.Repeat ty count element.old))
        }
    {
        self.raw.start_variant(REPEAT);
        self.raw.write_part(&ty);
        self.raw.write_part(&count);
        self.raw.move_part(&mut element.raw);
    }

    pub fn is_single(&self) -> bool
        ensures { IsTrue result → IsSingle self.now }
    {
        self.raw.as_list().len() == 1
    }

    pub fn byte_len(&self) -> usize {
        self.raw.as_list().byte_len()
    }

    /// Leaves `later` empty.
    pub fn append(&mut self, later: &mut ConstantBuf)
        ensures {
            constants_of self.new ≡ add_constants (constants_of self.old) (constants_of later.old)
        }
    {
        self.raw.move_elements(&mut later.raw);
    }

    #[inline]
    pub fn as_constants(&self) -> Constants<'_>
        ensures { result ≡ self.now }
    {
        Constants {
            raw: self.raw.as_list(),
        }
    }
}

impl<'a> fmt::Debug for Constants<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("..")
    }
}

impl<'a> fmt::Debug for Repeated<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("..")
    }
}
