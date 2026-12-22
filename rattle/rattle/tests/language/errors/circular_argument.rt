// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// One stored term stands for `Inner<u8>`, which ends, and for `Inner<u16>`, which doesn't.

struct Counter;

trait Top<U> {}
trait Inner<U>: Top<U> {}
trait Outer<U>: Inner<U> {}
trait Gives<U>: Top<U> {}
trait Both: Outer<u16> + Outer<u8> + Wide<u8> {}
trait Closes: Both {}

impl<T: Gives<U>, U> Inner<U> for T {}
impl<T: Gives<U>, U> Outer<U> for T {}
impl<T: Gives<u8> + Gives<u16>> Both for T {}
impl<T: Closes> Gives<u16> for T {}
impl Top<u8> for Counter {}
impl Gives<u8> for Counter {}
impl Closes for Counter {}

// The walk remembers nothing until it has met many terms.
trait Plain {}
impl<T> Plain for T {}
trait One<U>: Plain {}
impl<T, U> One<U> for T {}
trait Two<U>: One<(U, u8)> + One<(U, u16)> + One<(U, u32)> + One<(U, u64)>
    + One<(U, i8)> {}
impl<T, U> Two<U> for T {}
trait Three<U>: Two<(U, u8)> + Two<(U, u16)> + Two<(U, u32)> + Two<(U, u64)>
    + Two<(U, i8)> {}
impl<T, U> Three<U> for T {}
trait Wide<U>: Three<(U, u8)> + Three<(U, u16)> + Three<(U, u32)> + Three<(U, u64)>
    + Three<(U, i8)> {}
impl<T, U> Wide<U> for T {}
