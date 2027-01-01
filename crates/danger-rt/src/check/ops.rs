//! Arithmetic for generated checkers: what rustc's overflow checks report with a panic in a build
//! that unwinds, reported here as a fault of the step instead, with the wrapped value so the step
//! can end at its next tick. Nothing reads the wrapped value: the search reports the fault, whose
//! message is the one the panic would have carried, on every backend.

use super::fault;

/// The same-type operations that fault on overflow or a zero divisor. Both sides are the one type,
/// so an untyped literal takes the other side's, as it does in the operator the call stands for.
pub trait Checked: Sized {
    fn cadd(self, rhs: Self) -> Self;
    fn csub(self, rhs: Self) -> Self;
    fn cmul(self, rhs: Self) -> Self;
    fn cdiv(self, rhs: Self) -> Self;
    fn crem(self, rhs: Self) -> Self;
}

/// What may stand on the left of an operator: a number or a reference to one, as in Rust's own.
pub trait Operand<Rhs> {
    type Out: Checked;
    fn both(self, rhs: Rhs) -> (Self::Out, Self::Out);
}

macro_rules! operands {
    ($($t:ty),*) => {$(
        impl Operand<$t> for $t {
            type Out = $t;
            #[inline(always)]
            fn both(self, rhs: $t) -> ($t, $t) { (self, rhs) }
        }
        impl Operand<&$t> for $t {
            type Out = $t;
            #[inline(always)]
            fn both(self, rhs: &$t) -> ($t, $t) { (self, rhs.clone()) }
        }
        impl Operand<$t> for &$t {
            type Out = $t;
            #[inline(always)]
            fn both(self, rhs: $t) -> ($t, $t) { (self.clone(), rhs) }
        }
        impl Operand<&$t> for &$t {
            type Out = $t;
            #[inline(always)]
            fn both(self, rhs: &$t) -> ($t, $t) { (self.clone(), rhs.clone()) }
        }
    )*};
}

operands!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64, crate::Int);

/// A negation that faults on overflow, as an overflow check panics. Only the signed numbers have
/// one: rustc refuses a `-` of an unsigned number, and then so does this.
pub trait CheckedNeg {
    type Out;
    fn cneg(self) -> Self::Out;
}

/// A left shift that faults when the shift is past the type's width, as an overflow check panics.
/// It answers its left side's own type, so nothing downstream infers from a projection.
pub trait CheckedShl<Rhs> {
    fn cshl(self, rhs: Rhs) -> Self;
}

/// A right shift that faults when the shift is past the type's width, as an overflow check panics.
pub trait CheckedShr<Rhs> {
    fn cshr(self, rhs: Rhs) -> Self;
}

#[inline(always)]
pub fn add<A: Operand<B>, B>(a: A, b: B) -> A::Out {
    let (a, b) = a.both(b);
    a.cadd(b)
}

#[inline(always)]
pub fn sub<A: Operand<B>, B>(a: A, b: B) -> A::Out {
    let (a, b) = a.both(b);
    a.csub(b)
}

#[inline(always)]
pub fn mul<A: Operand<B>, B>(a: A, b: B) -> A::Out {
    let (a, b) = a.both(b);
    a.cmul(b)
}

#[inline(always)]
pub fn div<A: Operand<B>, B>(a: A, b: B) -> A::Out {
    let (a, b) = a.both(b);
    a.cdiv(b)
}

#[inline(always)]
pub fn rem<A: Operand<B>, B>(a: A, b: B) -> A::Out {
    let (a, b) = a.both(b);
    a.crem(b)
}

#[inline(always)]
pub fn neg<A: CheckedNeg>(a: A) -> A::Out {
    a.cneg()
}

#[inline(always)]
pub fn shl<L: CheckedShl<R>, R>(a: L, b: R) -> L {
    a.cshl(b)
}

#[inline(always)]
pub fn shr<L: CheckedShr<R>, R>(a: L, b: R) -> L {
    a.cshr(b)
}

macro_rules! checked_ops {
    ($t:ty, $se:expr, $re:expr) => {
        impl Checked for $t {
            #[inline(always)]
            fn cadd(self, rhs: Self) -> Self {
                let (a, b) = ($se(self), $re(rhs));
                match a.checked_add(b) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to add with overflow"));
                        a.wrapping_add(b)
                    }
                }
            }
            #[inline(always)]
            fn csub(self, rhs: Self) -> Self {
                let (a, b) = ($se(self), $re(rhs));
                match a.checked_sub(b) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to subtract with overflow"));
                        a.wrapping_sub(b)
                    }
                }
            }
            #[inline(always)]
            fn cmul(self, rhs: Self) -> Self {
                let (a, b) = ($se(self), $re(rhs));
                match a.checked_mul(b) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to multiply with overflow"));
                        a.wrapping_mul(b)
                    }
                }
            }
            #[inline(always)]
            fn cdiv(self, rhs: Self) -> Self {
                let (a, b) = ($se(self), $re(rhs));
                if b == 0 {
                    fault(format_args!("attempt to divide by zero"));
                    return a;
                }
                match a.checked_div(b) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to divide with overflow"));
                        a.wrapping_div(b)
                    }
                }
            }
            #[inline(always)]
            fn crem(self, rhs: Self) -> Self {
                let (a, b) = ($se(self), $re(rhs));
                if b == 0 {
                    fault(format_args!("attempt to calculate the remainder with a divisor of zero"));
                    return a;
                }
                match a.checked_rem(b) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to calculate the remainder with overflow"));
                        a.wrapping_rem(b)
                    }
                }
            }
        }
    };
}

macro_rules! checked_negs {
    ($t:ty, $self:ty, $se:expr) => {
        impl CheckedNeg for $self {
            type Out = $t;
            #[inline(always)]
            fn cneg(self) -> $t {
                let a = $se(self);
                match a.checked_neg() {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to negate with overflow"));
                        a.wrapping_neg()
                    }
                }
            }
        }
    };
}

macro_rules! checked_for {
    ($($t:ty),*) => {$(
        checked_ops!($t, |s| s, |r| r);
    )*};
}

checked_for!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

macro_rules! negs_for {
    ($($t:ty),*) => {$(
        checked_negs!($t, $t, |s| s);
        checked_negs!($t, &$t, |s: &$t| *s);
    )*};
}

negs_for!(i8, i16, i32, i64, i128, isize);

/// Float arithmetic never faults, as rustc's overflow checks never panic on it.
macro_rules! plain_float {
    ($($t:ty),*) => {$(
        impl Checked for $t {
            #[inline(always)]
            fn cadd(self, rhs: Self) -> Self { self + rhs }
            #[inline(always)]
            fn csub(self, rhs: Self) -> Self { self - rhs }
            #[inline(always)]
            fn cmul(self, rhs: Self) -> Self { self * rhs }
            #[inline(always)]
            fn cdiv(self, rhs: Self) -> Self { self / rhs }
            #[inline(always)]
            fn crem(self, rhs: Self) -> Self { self % rhs }
        }
        impl CheckedNeg for $t {
            type Out = $t;
            #[inline(always)]
            fn cneg(self) -> $t { -self }
        }
        impl CheckedNeg for &$t {
            type Out = $t;
            #[inline(always)]
            fn cneg(self) -> $t { -*self }
        }
    )*};
}

plain_float!(f32, f64);

macro_rules! shifts {
    ($l:ty, $self:ty, $rhs:ty, $se:expr, $re:expr) => {
        impl CheckedShl<$rhs> for $self {
            #[inline(always)]
            fn cshl(self, rhs: $rhs) -> $l {
                let (a, b) = ($se(self), $re(rhs));
                match u32::try_from(b).ok().and_then(|by| a.checked_shl(by)) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to shift left with overflow"));
                        a.wrapping_shl(b as u32)
                    }
                }
            }
        }
        impl CheckedShr<$rhs> for $self {
            #[inline(always)]
            fn cshr(self, rhs: $rhs) -> $l {
                let (a, b) = ($se(self), $re(rhs));
                match u32::try_from(b).ok().and_then(|by| a.checked_shr(by)) {
                    Some(v) => v,
                    None => {
                        fault(format_args!("attempt to shift right with overflow"));
                        a.wrapping_shr(b as u32)
                    }
                }
            }
        }
    };
}

macro_rules! shifts_for {
    ($l:ty: $($r:ty),*) => {$(
        shifts!($l, $l, $r, |s| s, |r| r);
        shifts!($l, $l, &$r, |s| s, |r: &$r| *r);
    )*};
}

macro_rules! all_shifts {
    ($($l:ty),*) => {$(
        shifts_for!($l: u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);
    )*};
}

all_shifts!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

/// An arbitrary-precision integer cannot overflow; a zero divisor faults as it would panic.
impl Checked for crate::Int {
    #[inline(always)]
    fn cadd(self, rhs: Self) -> Self {
        self + rhs
    }
    #[inline(always)]
    fn csub(self, rhs: Self) -> Self {
        self - rhs
    }
    #[inline(always)]
    fn cmul(self, rhs: Self) -> Self {
        self * rhs
    }
    #[inline(always)]
    fn cdiv(self, rhs: Self) -> Self {
        if rhs.is_zero() {
            fault(format_args!("attempt to divide by zero"));
            return self;
        }
        self / rhs
    }
    #[inline(always)]
    fn crem(self, rhs: Self) -> Self {
        if rhs.is_zero() {
            fault(format_args!("attempt to calculate the remainder with a divisor of zero"));
            return self;
        }
        self % rhs
    }
}

impl CheckedNeg for crate::Int {
    type Out = crate::Int;
    #[inline(always)]
    fn cneg(self) -> crate::Int {
        -self
    }
}

impl CheckedNeg for &crate::Int {
    type Out = crate::Int;
    #[inline(always)]
    fn cneg(self) -> crate::Int {
        -self
    }
}

/// The element at `index`, with the fault that an index out of range is, and the first element to
/// stand in for it: the step ends at its next tick, so nothing reads the stand-in. An empty slice
/// has none, and panics as a build that unwinds would.
#[inline(always)]
pub fn at<T>(slice: &[T], index: usize) -> &T {
    if index >= slice.len() {
        fault(format_args!("index out of bounds: the len is {} but the index is {}", slice.len(), index));
        if !slice.is_empty() {
            return &slice[0];
        }
        panic!("index out of bounds: the len is {} but the index is {}", slice.len(), index);
    }
    &slice[index]
}

/// The mutable element at `index`, as [`at`].
#[inline(always)]
pub fn at_mut<T>(slice: &mut [T], index: usize) -> &mut T {
    if index >= slice.len() {
        fault(format_args!("index out of bounds: the len is {} but the index is {}", slice.len(), index));
        if !slice.is_empty() {
            return &mut slice[0];
        }
        panic!("index out of bounds: the len is {} but the index is {}", slice.len(), index);
    }
    &mut slice[index]
}
