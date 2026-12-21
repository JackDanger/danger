// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of nested types, as constants and statics, and on their way through generic code.
//!
//! A case builds each type from those with lower numbers, along with a function that makes its values.

pub const RULES: &str = "
part:
    $items*1 $leaf-0*1 $leaf-1*1 $leaf-2*1 $nested-3*1 $nested-4*1 $nested-5*1 $nested-6*1
run:
    $use*8
items:
    pub use std::{any::Any, cell::{Cell, RefCell}, cmp::Ordering, collections::*, fmt::Debug, marker::PhantomData, num::NonZero, rc::Rc, sync::*}; $nothing*0 $derives pub struct G<A, B>(pub A, pub u8, pub B); $nothing*0 $derives pub enum H<A, B> { N, L(A), R { b: B }, M, Both(B, A) } $nothing*0 pub fn print(value: &dyn Debug) { log(format!(\"{value:?}\")) } $nothing*0 pub trait Pass<X> { fn pass(&self, x: X) -> X { x } } impl<X> Pass<X> for u8 {} $nothing*0 pub trait Pack: Drop { type Packed: Debug + Clone; fn pack(self) -> Self::Packed; } impl<X: Debug + Clone> Pack for X { type Packed = (u8, Option<X>, u16); fn pack(self) -> Self::Packed { (1, Some(self), 2) } } $nothing*0 pub fn ready<F: Future>(f: F) -> F::Output { let mut f = Box::pin(f); loop { if let std::task::Poll::Ready(x) = f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { return x } } } $nothing*0 pub async fn pause() { let mut is_ready = false; std::future::poll_fn(move |_| if std::mem::replace(&mut is_ready, true) { std::task::Poll::Ready(()) } else { std::task::Poll::Pending }).await } $nothing*0 pub fn through<A: $bounds, B: $bounds>(mut a: A, mut b: B, depth: u8) -> (A, B) { $step*4 (a, b) } $nothing*0 pub fn inner<A: $bounds, B: $bounds>(mut a: A, mut b: B) -> (A, B) { $moving*2 (a, b) }
bounds: Debug+Clone+PartialOrd+Any
derives:
    #[derive(Clone, Debug, PartialEq, PartialOrd)]

leaf:
    pub type T~ = @integer; pub const fn v~(n: u32) -> T~ { (n as u128).wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835) as @integer }
    pub type T~ = @integer; pub const fn v~(n: u32) -> T~ { [0, 1, 2, @integer::MAX, @integer::MIN][n as usize % 5] }
    pub type T~ = NonZero<@integer>; pub const fn v~(n: u32) -> T~ { if n % 2 == 0 { <T~>::MIN } else { <T~>::MAX } }
    pub type T~ = @float; pub const fn v~(n: u32) -> T~ { n as @float / -4.0 }
    pub type T~ = bool; pub const fn v~(n: u32) -> T~ { n % 2 == 0 }
    pub type T~ = char; pub const fn v~(n: u32) -> T~ { ['a', char::MAX, '\\0'][n as usize % 3] }
    pub type T~ = (); pub const fn v~(_: u32) -> T~ {}
    pub type T~ = [@integer; 0]; pub const fn v~(_: u32) -> T~ { [] }
    pub type T~ = &'static str; pub const fn v~(n: u32) -> T~ { if n % 2 == 0 { \"\" } else { \"ab\" } }
    pub type T~ = &'static [@integer]; pub const fn v~(n: u32) -> T~ { if n % 2 == 0 { &[] } else { &[1, 2] } }
    pub type T~ = &'static @integer; pub const fn v~(n: u32) -> T~ { if n % 2 == 0 { &0 } else { &7 } }
    pub type T~ = Vec<u8>; pub const fn v~(_: u32) -> T~ { Vec::new() }
    pub type T~ = Ordering; pub const fn v~(n: u32) -> T~ { [Ordering::Less, Ordering::Equal, Ordering::Greater][n as usize % 3] }
    $derives pub enum Never~ {} pub type T~ = Result<@integer, Never~>; pub const fn v~(n: u32) -> T~ { Ok(n as @integer) }
    $derives $tag pub enum T~ { A = $discriminant, B = 5, C } pub const fn v~(n: u32) -> T~ { match n % 3 { 0 => T~::A, 1 => T~::B, _ => T~::C } }
    $owning_@favorite_maker-~
    $owning_@favorite_maker-~
    $owning_@favorite_maker-~
favorite_maker: constant constant running
maker: $maker_@favorite_maker
maker_constant:
    pub const fn
maker_running:
    pub fn
owning_constant: $leaf-~
owning_running:
    pub type T~ = Loud; pub fn v~(n: u32) -> T~ { loud(n as u8 % 3) }
    pub type T~ = Box<Loud>; pub fn v~(n: u32) -> T~ { Box::new(loud(n as u8 % 3)) }
    pub type T~ = String; pub fn v~(n: u32) -> T~ { n.to_string() }
    pub type T~ = Rc<str>; pub fn v~(n: u32) -> T~ { n.to_string().into() }
integer: u8 u8 i8 u16 i32 u64 usize u128 i128
float: f32 f64
tag: $nothing $nothing #[repr(u8)] #[repr(i16)] #[repr(i64)]
discriminant: 0 1 -1 127 255
layout: $nothing $nothing $nothing #[repr(C)] #[repr(align(32))]
below_3: 0 1 2
below_4: 0 1 2 3 3
below_5: 0 1 2 3 4 4
below_6: 0 1 2 3 4 5 5 5
a: $below_~
b: $below_~
c: $below_~
nested:
    pub type T~ = (T@a-~, T@b-~, T@c-~); $maker v~(n: u32) -> T~ { (v@a-~(n), v@b-~(n / 2), v@c-~(n / 3)) }
    pub type T~ = [T@a-~; 3]; $maker v~(n: u32) -> T~ { [v@a-~(n), v@a-~(n / 2), v@a-~(n / 3)] }
    pub type T~ = Option<T@a-~>; $maker v~(n: u32) -> T~ { if n % 4 == 0 { None } else { Some(v@a-~(n / 4)) } }
    pub type T~ = Option<T@a-~>; $maker v~(n: u32) -> T~ { if n % 3 == 0 { None } else { Some(v@a-~(n / 3)) } }
    pub type T~ = Result<T@a-~, T@b-~>; $maker v~(n: u32) -> T~ { if n % 2 == 0 { Ok(v@a-~(n / 2)) } else { Err(v@b-~(n / 2)) } }
    pub type T~ = G<T@a-~, T@b-~>; $maker v~(n: u32) -> T~ { G(v@a-~(n), n as u8, v@b-~(n / 2)) }
    pub type T~ = H<T@a-~, T@b-~>; $maker v~(n: u32) -> T~ { match n % 5 { 0 => H::N, 1 => H::L(v@a-~(n / 5)), 2 => H::R { b: v@b-~(n / 5) }, 3 => H::M, _ => H::Both(v@b-~(n / 5), v@a-~(n / 7)) } }
    $derives $layout pub struct T~ { a: T@a-~, b: T@b-~, c: T@c-~ } $maker v~(n: u32) -> T~ { T~ { c: v@c-~(n), a: v@a-~(n / 2), b: v@b-~(n / 3) } }
    $derives $tag pub enum T~ { A, B(T@a-~, T@b-~), C, D { c: T@c-~ } } $maker v~(n: u32) -> T~ { match n % 5 { 0 => T~::A, 1 => T~::C, 2 => T~::D { c: v@c-~(n / 5) }, _ => T~::B(v@a-~(n / 5), v@b-~(n / 7)) } }
    $derives pub enum T~ { A, B(T@a-~, T@b-~), C } $maker v~(n: u32) -> T~ { match n % 4 { 0 => T~::A, 1 => T~::C, _ => T~::B(v@a-~(n / 4), v@b-~(n / 7)) } }

top: 3 4 5 6 6 6
other: 0 1 2 3 4 5
use:
    { const C: T@top = v@top($N); print(&C); }
    { const C: &[T@top] = &[v@top($N), v@top($N), v@top($N)]; print(&C); }
    { static S: [T@top; 2] = [v@top($N), v@top($N)]; print(&S); }
    { static S: (T@other, T@top) = (v@other($N), v@top($N)); static R: Option<&T@top> = Some(&S.1); print(&R); }
    { static S: Mutex<T@top> = Mutex::new(v@top($N)); print(&std::mem::replace(&mut *S.lock().unwrap(), v@top($N))); print(&*S.lock().unwrap()); }
    print(&[const { v@top($N) }; 2]);
    for n in 0..6 { print(&v@top(n * $N).partial_cmp(&v@top(n))); }
    for n in 0..4 { print(&through(v@top(n + $N), v@other(n + $N), 1)); }
    for n in 0..4 { print(&through(v@other(n + $N), v@top(n + $N), 1)); }
    for n in 0..4 { let (mut a, mut b) = (v@top(n + $N), v@other(n + $N)); $moving*2 print(&(a, b)); }
step: $moving $moving $moving
    if depth > 0 { (b, a) = through(b, a, depth - 1); }
    print(&inner(Some(a.clone()), G(b.clone(), 1, a.clone())));
    print(&inner(H::Both(a.clone(), b.clone()), [b.clone(), b.clone()]));
moving:
    a = *Box::new(a);
    a = Some(Some(a)).flatten().unwrap();
    a = vec![a.clone(), a].pop().unwrap();
    a = Rc::unwrap_or_clone(Rc::new(a));
    a = RefCell::new(a.clone()).replace(a);
    a = Mutex::new(a).into_inner().unwrap();
    a = BTreeMap::from([(1u8, a)]).remove(&1).unwrap();
    a = HashMap::from([(1u16, a)]).remove(&1).unwrap();
    a = (&1u8 as &dyn Pass<_>).pass(a);
    a = *(Box::new(a) as Box<dyn Any>).downcast().ok().unwrap();
    let f: fn(_) -> _ = std::convert::identity; a = f(a);
    let f: Box<dyn FnOnce(u8, _) -> _> = Box::new(move |_, b| (a, b)); (a, b) = f(1, b);
    let n = 3u8; let f = move || (n, a, b); (_, a, b) = f.clone()();
    (a, b) = ready(async move { let held = (1u8, b); pause().await; (a, held.1) });
    G(a, _, b) = G(a, 1, b).clone();
    let mut g = G(b, 1, (2u16, a)); let r = &mut g.2.1; *r = r.clone(); print(&g); a = g.2.1; b = g.0;
    let H::Both(x, y) = H::Both(a, b) else { panic!() }; (a, b) = (x, y);
    print(&[H::N, H::L(a.clone()), H::R { b: b.clone() }, H::M].map(Some));
    print(&[None, Some(None), Some(Some(Ok(a.clone()))), Some(Some(Err(b.clone())))]);
    print(&(a.clone(), b.clone()).pack().pack());
    let mut pair = [(1u8, a.clone()), (2, a)]; pair.swap(0, 1); print(&&pair[1..]); [(_, a), _] = pair;
    print(&(G(a.clone(), 1, b.clone()) < G(a.clone(), 2, b.clone())));
";
