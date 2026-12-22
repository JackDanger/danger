// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait K { type Value; }
trait J { type Other; }
trait Names { type Keeper: J; }
struct Lent<'a, T>(&'a u8, T);
impl<'a, T> J for Lent<'a, T> { type Other = &'a u8; }
impl<'a, T: Names> K for Lent<'a, T> { type Value = <T::Keeper as J>::Other; }
struct X<'a>(&'a u8);
impl<'a> Names for X<'a> { type Keeper = Lent<'a, X<'a>>; }
type Far<'a> = <Lent<'a, X<'a>> as K>::Value;

fn bad_loan<'a>(mut x: Far<'a>) -> &'a u8 { let z = 5u8; x = &z; x }
fn bad_loan_back<'a>(mut x: Far<'a>) -> Far<'a> { let z = 5u8; x = &z; x }
async fn bad_output<'a>(_x: &'a u8) -> Far<'a> { let z = 5u8; &z }
// This one is sound.
fn shorter<'a, 'b: 'a>(mut x: Far<'a>, y: Far<'b>) -> Far<'a> { x = y; x }
