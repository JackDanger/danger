// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait K { type Value; type Other; }
trait Names { type Keeper: K; }
struct Lent<'a, T>(&'a u8, T);
impl<'a, T: Names> K for Lent<'a, T> { type Value = <T::Keeper as K>::Other; type Other = &'a u8; }
struct X<'a>(&'a u8);
impl<'a> Names for X<'a> { type Keeper = Lent<'a, X<'a>>; }

fn make<'a>(x: &'a u8) -> <Lent<'a, X<'a>> as K>::Value { x }
fn value<T: K>(value: T::Value) -> T::Value { value }
fn kept<'a>(x: &'a u8) -> &'a u8 { value::<Lent<'a, X<'a>>>(x) }
fn bad_longer<'a>(x: &'a u8) -> &'static u8 { value::<Lent<'static, X<'static>>>(x) }
