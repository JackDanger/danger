// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl may take its arguments from inside a function pointer or a `dyn`. Each keeps its own `for<..>`.

trait Gives { type Out; }
trait Takes<T> {}

struct Called<F>(F);

impl<'a> Gives for fn(&'a u8) { type Out = &'a u8; }
impl<T> Gives for &dyn Takes<T> { type Out = T; }
impl<F: Fn() -> R, R> Gives for Called<F> { type Out = R; }

type Inner = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> &'c u8;
type Outer = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> &'x u8;

type ByLifetime = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> <fn(&'c u8) as Gives>::Out;
type ByType = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> <&'c dyn Takes<&'c u8> as Gives>::Out;
type ByCall = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> <Called<fn() -> &'c u8> as Gives>::Out;

fn by_lifetime(f: ByLifetime) -> Inner { f }
fn by_type(f: ByType) -> Inner { f }
fn by_call(f: ByCall) -> Inner { f }

fn bad_by_lifetime(f: ByLifetime) -> Outer { f }
fn bad_by_type(f: ByType) -> Outer { f }
fn bad_by_call(f: ByCall) -> Outer { f }

// So does one that a family's binding names.

trait Lends { type Item<'b>; }
trait Makes { type Lender<'a>: for<'b> Lends<Item<'b> = &'a u8>; }

fn by_binding<T: Makes>(f: for<'c> fn(&'c u8) -> <T::Lender<'c> as Lends>::Item<'static>) -> fn(&u8) -> &u8 { f }
fn bad_by_binding<T: Makes>(f: for<'c> fn(&'c u8) -> <T::Lender<'c> as Lends>::Item<'static>) -> fn(&u8) -> &'static u8 { f }

// A witness that a struct holds gives no lifetime, and may have its own bound's.

trait At<'t> { type Out; }
struct Holds<T: for<'t> At<'t>>(T);

impl<'t> At<'t> for &u8 { type Out = &'t u8; }
impl<'a> Gives for Holds<&'a u8> { type Out = &'a u8; }

type ByHeld = for<'x> fn(&'x u8) -> for<'c> fn(&'c u8) -> <Holds<&'c u8> as Gives>::Out;

fn by_held(f: ByHeld) -> Inner { f }
fn held_inside<'a>(it: <&'a dyn Takes<Holds<&'a u8>> as Gives>::Out) -> Holds<&'a u8> { it }
