// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The programs, each on a line after its name. What is between `«` and `»` is repeated `$N` times,
//! and there `$I` counts from 0 and `$J` from 1. A `*` marks a program that some pass
//! takes quadratic time on, so it gets a quarter of the depth.

/// The start of each program.
pub const SUPPORT: &str = "\
#![dialect(Rust)]
use core::future::Future;
use core::task::{Context, Poll, Waker};
pub struct Wrap<T>(pub T);
pub struct Pair { x: u64, y: u64 }
pub struct Noisy;
impl Drop for Noisy { fn drop(&mut self) {} }
fn same<T>(value: T) -> T { value }
fn none() -> Option<u8> { None }
macro_rules! same { ($value:expr) => { $value }; }
fn run<F: Future>(mut future: F) {
    let mut context = Context::from_waker(Waker::noop());
    while let Poll::Pending = F::poll(&pin mut future, &mut context) {}
}
";

pub const IN_FUNCTION: &str = "fn f(a: u64, b: bool) -> u64 { $SHAPE } fn main() { f(1, true); }";

/// Bodies of that function.
pub const BODIES: &str = "\
parentheses: «(»a«)»
left_operators: a« + a»
right_operators: «a ^ (»a«)»
conditions: if b« && a == 1» { 1 } else { 0 }
lazy_operators*: («!b || (»b«)») as u64
prefixes*: «!*&»a
casts: a« as u32 as u64»
calls: «same(»a«)»
methods: a«.wrapping_add(1)»
indices*: let x = [0usize]; «x[»0«]» as u64
arrays*: let «[»x«]» = «[»a«]»; x
updates: let pair = «Pair { x: a, ..»Pair { x: a, y: a } « }»; pair.y
returns: «return »a
assignments: let mut unit = (); «unit = »(); same(unit); a
blocks*: «{ let _noisy = Noisy; »a« }»
ifs: «if b { »a« } else { 0 }»
ifs_in_conditions*: («if (»b«) { b } else { false }») as u64
else_ifs: «if a == $I { $I } else »{ 1 }
matches: «match a { 0 => 0, _ => »a« }»
matched_matches: «match (»a«) { 0 => 1, x => x }»
loops*: «loop { break »a« }»
labels*: «'l$I: { if b { break 'l0 a; } »a« }»
lets: «let x = { »let x = a; « x };» x
let_elses*: «let Some(_) = none() else { »return 0; « }; return 1;»
drops_in_turn*: «let _noisy = Noisy; »a
borrows_in_turn*: «let x = a; same(&x); »a
alternatives: match a { «($J | »0«)» => 1, _ => 0 }
bindings*: match a { «_x$I @ »0 => 1, _ => 0 }
pairs: match (a, a) { «($I, $I) => $I, »_ => 0 }
macro_arguments: same!(«(»a«)»)
";

/// Whole crates.
pub const CRATES: &str = "\
arguments: fn g(«_a$I: u64,») {} fn main() { g(«$I,»); }
fields: pub struct L<'a> { v: u8, n: &'a L<'a> } pub fn g(x: &L<'_>) -> u8 { x«.n».v } fn main() {}
tries: fn g() -> Option<u64> { None } pub fn h() -> Option<u64> { «g()?; »None } fn main() {}
after_opening: pub trait T { fn copy(&self) -> Self; } pub fn g(x: &dyn T, a: u64) { x.copy(); «if a == $I { same(a); } »} fn main() {}
call_cycle*: «fn g$I(a: u8) -> u8 { g$J(a) } »fn g$N(a: u8) -> u8 { if a == 0 { g0(1) } else { a } } fn main() { g0(1); }
inline_chain*: «#[inline] pub fn g$I(a: u8) -> u8 { g$J(a) } »#[inline] pub fn g$N(a: u8) -> u8 { a } fn main() { g0(1); }
generic_types*: pub fn g(x: «Wrap<»Noisy«>») -> «Wrap<»Noisy«>» { x } pub fn h(_x: «Wrap<»Noisy«>») {} fn main() { let _f: (fn(_) -> _, fn(_)) = (g, h); }
pointers: pub fn g(x: «*const »u8) -> «*const »u8 { x } pub fn h(_x: «*const »u8) {} fn main() { let _f = (g, h); }
projections: pub trait T { type A: T; } impl T for u8 { type A = u8; } pub fn g(x: «<»u8« as T>::A») -> «<»u8« as T>::A» { x } pub fn h(_x: «<»u8« as T>::A») {} fn main() { let _f = (g, h); }
generic_calls*: «pub fn g$I<T>(a: T) -> T { g$J(a) } »pub fn g$N<T>(a: T) -> T { a } fn main() { g0(1u8); }
blanket_impls*: «pub trait T$I {} impl<X: T$J> T$I for X {} »pub trait T$N {} impl T$N for u8 {} pub fn g<X: T0>() {} fn main() { g::<u8>(); }
markers*: fn need<T: Send + Sync>() {} fn main() { need::<«Wrap<»u8«>»>(); }
macro_rules: macro_rules! m { («(»$e:expr«)») => { «(»$e«)» }; } fn main() { let a = 1u8; m!(«(»a«)»); }
constants*: «pub const C$I: u64 = C$J + 1; »pub const C$N: u64 = 1; fn main() { let _x = C0; }
static_value*: static S: «Option<»u8«>» = «Some(»1«)»; fn main() { let _x = &S; }
static_references*: struct L(Option<&'static L>); static S: L = «L(Some(&»L(None)«))»; fn main() { let _x = &S; }
static_chain*: struct L(Option<&'static L>); «static S$I: L = L(Some(&S$J)); »static S$N: L = L(None); fn main() { let _x = &S0; }
modules*: pub fn g() {} «pub mod m { »pub fn h() { «super::»g() } « }» fn main() {}
import_tree*: «pub mod m { »pub fn g() {} « }» use crate::«m::{»g«}»; fn main() { g(); }
awaits: async fn g() {} pub async fn h() { «g().await; »} fn main() { run(h()); }
awaited_arguments*: async fn g(x: u8) -> u8 { x } pub async fn h() -> u8 { «g(»1«).await» } fn main() { run(h()); }
await_in_ifs: async fn g() {} pub async fn h(b: bool) { «if b { »g().await; « }» } fn main() { run(h(false)); }
locals_across_await*: async fn g() {} pub async fn h() { «let _d$I = Noisy; » g().await; } fn main() { run(h()); }
";

/// Crates that have an error.
pub const REFUSED: &str = "\
mismatch: fn g(x: «Option<»u8«>») -> «Option<»u16«>» { x } fn main() {}
missing_arm*: fn g(x: «(»bool«,)») -> u8 { match x { «(»true«,)» => 1 } } fn main() {}
moved*: fn g(x: «Wrap<»Noisy«>») -> Noisy { let _y = x« .0»; x« .0» } fn main() {}
unclosed: fn main() { «(»
syntax: fn main() { «{ let = »« }» }
alias_cycle: «type T$I = T$J; »type T$N = T0; fn main() {}
struct_cycle: «struct S$I(S$J); »struct S$N(S0); fn g(_x: S0) {} fn main() {}
const_cycle: «const C$I: u8 = C$J; »const C$N: u8 = C0; fn main() { let _x = C0; }
super_cycle: «trait T$I: T$J {} »trait T$N: T0 {} fn main() {}
import_cycle: «use g$J as g$I; »use g0 as g$N; fn main() { g0(); }
lifetimes*: fn g<«'a$I: 'a$J,»'a$N>(x: &'a$N u8) -> &'a0 u8 { x } fn main() {}
occurs*: fn main() { let mut x = None; x = «Some(»x«)»; }
";
