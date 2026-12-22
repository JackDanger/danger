// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sizes, alignments and niches.

ghost { from Rattle.layout.specs.Internal.Composite use IsAligned };
ghost { from Rattle.layout.specs.Internal.Lookups use is_resolved };
ghost { from Rattle.layout.specs.Shape use as_extent };
ghost { from Rattle.mir.specs.Meaning use format_of, int_ty_of, ty_of };
ghost { from RattleLanguage.Layout use extent_of, scalar_layout };
ghost { use RattleLanguage.Layout.Scalars };
ghost { from RattleLanguage.Layout.Scalars use float_layout };
ghost { from RattleLanguage.Target use x86_64 };
ghost { from RattleLanguage.Value use width };
ghost { from RattleUsable.Conditions use IsProper };
ghost { from std.Option use some };

use mir::{Format, IntTy, Ty};

/// What a type's users need to know in order to hold one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub(crate) size: u64,
    pub(crate) align: u64,
    pub(crate) niche: Niche,
    pub(crate) inhabited: bool,
}

/// Numbers that some bytes of a valid value never hold, such as 2 to 255 for a `bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Niche {
    pub(crate) offset: u64,
    pub(crate) size: u64,
    pub(crate) first: u64,
    pub(crate) count: u64,
    /// The semantics doesn't reduce `first`, so there it may have passed 2^64.
    pub(crate) has_wrapped: bool,
}

pub(crate) const NO_NICHE: Niche = Niche {
    offset: 0,
    size: 0,
    first: 0,
    count: 0,
    has_wrapped: false,
};

impl Layout {
    pub fn niche_offset(self) -> u64
        ensures { result ≡ (as_extent self).niche.bytes.start }
    {
        self.niche.offset
    }

    pub fn niche_size(self) -> u64
        ensures { result ≡ (as_extent self).niche.bytes.size }
    {
        self.niche.size
    }

    /// Only as many of its bytes count as the niche has.
    pub fn niche_start(self) -> u64
        ensures { result ≡ (as_extent self).niche.numbers.start % 2 ^ 64 }
    {
        self.niche.first
    }

    pub fn niche_count(self) -> u64
        ensures { result ≡ (as_extent self).niche.numbers.size }
    {
        self.niche.count
    }

    #[inline]
    pub fn size(self) -> u64
        ensures { result ≡ (as_extent self).size }
    {
        self.size
    }

    #[inline]
    pub fn align(self) -> u64
        ensures { result ≡ (as_extent self).align }
    {
        self.align
    }

    #[inline]
    pub fn is_inhabited(self) -> bool
        ensures { result ≡ (as_extent self).inhabited }
    {
        self.inhabited
    }

    #[inline]
    pub(crate) fn scalar(ty: Ty) -> Self
        requires { is_resolved ty ≡ true }
        ensures is_proper { IsProper (as_extent result) }
        ensures aligned { IsAligned (as_extent result) }
        ensures layout {
            (layout : Scalars.Layout) × (scalar_layout x86_64 (ty_of ty) ≡ some layout)
            × (extent_of layout ≡ as_extent result)
        }
        ensures plain { result.niche.has_wrapped ≡ false }
    {
        match ty {
            Ty::Unit => Layout {
                size: 0,
                align: 1,
                niche: NO_NICHE,
                inhabited: true,
            },
            Ty::Bool => Layout::number(
                1,
                Niche {
                    offset: 0,
                    size: 1,
                    first: 2,
                    count: 254,
                    has_wrapped: false,
                },
            ),
            Ty::RawPointer => Layout::number(
                8,
                Niche {
                    offset: 0,
                    size: 8,
                    first: 0,
                    count: 0,
                    has_wrapped: false,
                },
            ),
            Ty::NonNull => Layout::number(
                8,
                Niche {
                    offset: 0,
                    size: 8,
                    first: 0,
                    count: 1,
                    has_wrapped: false,
                },
            ),
            Ty::Int(int) => Layout::number(int_size(int), NO_NICHE),
            Ty::Float(format) => Layout::number(float_size(format), NO_NICHE),
            Ty::MaybeNan(format) => Layout::number(float_size(format), NO_NICHE),
            Ty::Usize | Ty::Isize | Ty::Term(_) => unreachable!(),
        }
    }

    #[inline]
    fn number(size: u64, niche: Niche) -> Self
        ensures { result ≡ record { size = size; align = size; niche = niche; inhabited = true } }
    {
        Layout {
            size,
            align: size,
            niche,
            inhabited: true,
        }
    }
}

#[inline]
pub(crate) fn int_size(int: IntTy) -> u64
    ensures { result ≡ width (int_ty_of int) / 8 }
{
    match int {
        IntTy::U8 | IntTy::I8 => 1,
        IntTy::U16 | IntTy::I16 => 2,
        IntTy::U32 | IntTy::I32 => 4,
        IntTy::U64 | IntTy::I64 => 8,
        IntTy::U128 | IntTy::I128 => 16,
    }
}

#[inline]
fn float_size(format: Format) -> u64
    ensures { result ≡ (float_layout x86_64 (format_of format)).size }
{
    match format {
        Format::Binary32 => 4,
        Format::Binary64 => 8,
    }
}
