// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait Lasting<U>: 'static {}
struct Lent<'a>(&'a u8);

trait BadValue: Sized { type Part: Lasting<Self>; }
impl<T: BadValue> Lasting<T> for T::Part {}
impl<'a> BadValue for Lent<'a> { type Part = &'a u8; }

trait Staying<U>: 'static {}
trait Extends<U>: Staying<U> {}
trait BadInTuple: Sized where (Self::Part, u8): Extends<Self> { type Part; }
impl<T: BadInTuple> Staying<T> for (T::Part, u8) {}
impl<T: BadInTuple> Extends<T> for (T::Part, u8) {}
impl<'a> BadInTuple for Lent<'a> { type Part = &'a u8; }

trait For<'a, U>: 'a {}
trait BadUnderABinder: Sized where for<'a> (Self::Part,): For<'a, Self> { type Part; }
impl<'a, T: BadUnderABinder> For<'a, T> for (T::Part,) where T::Part: 'a {}
impl<'b> BadUnderABinder for Lent<'b> { type Part = &'b u8; }

trait Owned: 'static {}
impl Owned for u8 {}
impl<T: Owned> Owned for Option<T> {}
trait Has { type Part: Owned; }
impl<'a> Has for Lent<'a> { type Part = u8; }
impl<T: Has> Has for Option<T> { type Part = Option<T::Part>; }
trait At<'a> { type Part: For<'a, u8>; }
impl<'a> For<'a, u8> for &'a u8 {}
impl<'a> At<'a> for u8 { type Part = &'a u8; }
