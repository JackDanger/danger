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

fn same<'a>(x: &'a u8) -> Far<'a> { x }
fn shorter<'a>(x: &'static u8) -> Far<'a> { x }
fn read<'a>(x: Far<'a>) -> &'a u8 { x }
fn inside<'a>(x: &'a u8) -> Option<Far<'a>> { Some(x) }
fn assigned<'a>(mut x: Far<'a>, y: &'a u8) -> u8 { x = y; *x }
fn bad_result<'a>(x: &'a u8) -> Far<'static> { x }
fn bad_read<'a>(x: Far<'a>) -> &'static u8 { x }
fn bad_inside<'a>(x: &'a u8) -> Option<Far<'static>> { Some(x) }
fn bad_assigned<'a>(mut x: Far<'static>, y: &'a u8) -> &'static u8 { x = y; x }
async fn bad_output(x: &u8) -> Far<'static> { x }

trait Gives { type Out; fn bad_give(x: &u8) -> Self::Out; }
struct G;
impl Gives for G { type Out = Far<'static>; fn bad_give(x: &u8) -> Self::Out { x } }

struct Plain;
struct Keeps<T>(T);
impl J for Plain { type Other = &'static u8; }
impl Names for Plain { type Keeper = Plain; }
impl<T: Names> K for Keeps<T> { type Value = <T::Keeper as J>::Other; }
fn forever(x: &'static u8) -> <Keeps<Plain> as K>::Value { x }
fn bad_forever(x: &u8) -> <Keeps<Plain> as K>::Value { x }
