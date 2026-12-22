// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators that follow from the others: a shift by one number, and `a += b` and the like.

use crate::ops::{
    Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Div, DivAssign,
    Mul, MulAssign, Rem, RemAssign, Shl, ShlAssign, Shr, ShrAssign, Sub, SubAssign,
};
use crate::simd::{LaneCount, Lanes, Mask, MaskElement, Simd, SimdElement, SupportedLaneCount};

impl<T: Lanes<N>, const N: usize> Shl<T> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Shl<Self, Output = Self>,
{
    type Output = Self;

    ghost gives = { λ vector amount. Simd-Shl.gives vector (specs.simd.replicate N amount) };

    #[inline]
    fn shl(self, amount: T) -> Self {
        Shl::shl(self, T::splat(amount))
    }
}

impl<T: Lanes<N>, const N: usize> Shr<T> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Shr<Self, Output = Self>,
{
    type Output = Self;

    ghost gives = { λ vector amount. Simd-Shr.gives vector (specs.simd.replicate N amount) };

    #[inline]
    fn shr(self, amount: T) -> Self {
        Shr::shr(self, T::splat(amount))
    }
}

impl<T: SimdElement, Other, const N: usize> AddAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Add<Other, Output = Self>,
{
    ghost gives = { Simd-Add.gives };

    #[inline]
    fn add_assign(&mut self, other: Other) {
        *self = Add::add(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> SubAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Sub<Other, Output = Self>,
{
    ghost gives = { Simd-Sub.gives };

    #[inline]
    fn sub_assign(&mut self, other: Other) {
        *self = Sub::sub(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> MulAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Mul<Other, Output = Self>,
{
    ghost gives = { Simd-Mul.gives };

    #[inline]
    fn mul_assign(&mut self, other: Other) {
        *self = Mul::mul(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> DivAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Div<Other, Output = Self>,
{
    ghost gives = { Simd-Div.gives };

    #[inline]
    fn div_assign(&mut self, other: Other) {
        *self = Div::div(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> RemAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Rem<Other, Output = Self>,
{
    ghost gives = { Simd-Rem.gives };

    #[inline]
    fn rem_assign(&mut self, other: Other) {
        *self = Rem::rem(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> BitAndAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitAnd<Other, Output = Self>,
{
    ghost gives = { Simd-BitAnd.gives };

    #[inline]
    fn bitand_assign(&mut self, other: Other) {
        *self = BitAnd::bitand(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> BitOrAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitOr<Other, Output = Self>,
{
    ghost gives = { Simd-BitOr.gives };

    #[inline]
    fn bitor_assign(&mut self, other: Other) {
        *self = BitOr::bitor(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> BitXorAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitXor<Other, Output = Self>,
{
    ghost gives = { Simd-BitXor.gives };

    #[inline]
    fn bitxor_assign(&mut self, other: Other) {
        *self = BitXor::bitxor(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> ShlAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Shl<Other, Output = Self>,
{
    ghost gives = { Simd-Shl.gives };

    #[inline]
    fn shl_assign(&mut self, other: Other) {
        *self = Shl::shl(*self, other);
    }
}

impl<T: SimdElement, Other, const N: usize> ShrAssign<Other> for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: Shr<Other, Output = Self>,
{
    ghost gives = { Simd-Shr.gives };

    #[inline]
    fn shr_assign(&mut self, other: Other) {
        *self = Shr::shr(*self, other);
    }
}

impl<T: MaskElement, Other, const N: usize> BitAndAssign<Other> for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitAnd<Other, Output = Self>,
{
    ghost gives = { Mask-BitAnd.gives };

    #[inline]
    fn bitand_assign(&mut self, other: Other) {
        *self = BitAnd::bitand(*self, other);
    }
}

impl<T: MaskElement, Other, const N: usize> BitOrAssign<Other> for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitOr<Other, Output = Self>,
{
    ghost gives = { Mask-BitOr.gives };

    #[inline]
    fn bitor_assign(&mut self, other: Other) {
        *self = BitOr::bitor(*self, other);
    }
}

impl<T: MaskElement, Other, const N: usize> BitXorAssign<Other> for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    Self: BitXor<Other, Output = Self>,
{
    ghost gives = { Mask-BitXor.gives };

    #[inline]
    fn bitxor_assign(&mut self, other: Other) {
        *self = BitXor::bitxor(*self, other);
    }
}
