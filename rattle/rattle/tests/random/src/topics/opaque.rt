// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `impl Trait` and generic associated types, which hide some of a type's methods and impls.

pub const RULES: &str = "
part:
    $types*1 $traits*1 $impl*4 $maker*1 $taker-take*1 $taker-eat*1 $family*1
types:
    pub struct S(pub Loud); #[derive(Clone)] pub struct W<X>(pub X); impl Show for S { fn name() -> String { String::from(\"S\") } } impl<X: Show> Show for W<X> { fn name() -> String { X::name() + \" W\" } }
traits:
    pub trait A: Drop { fn m($receiver) -> u32 { $N } fn k(&self) -> u32 { $N } } $nothing*0 pub trait B: Drop { fn m($receiver) -> u32 { $N } } $nothing*0 pub trait Sub: A { fn n(self) -> u32 { let mut x = self; x.m() } } $nothing*0 impl A for $type_@favorite_shape { fn k(&self) -> u32 { $N } } $nothing*0 impl Sub for $type_@favorite_shape {}
receiver: self &self &self
    &mut self
impl:
    impl B for $type {}
    impl B for $type_@favorite_shape {}
    impl $trait for $type { fn m($receiver) -> u32 { $N } }
    impl<X: $bound> $trait for $generic {}
    impl<X: $bound> B for $generic {}
    impl<X> B for $generic {}
    impl S { pub fn $inherent($receiver) -> u32 { $N } }
    impl<X: $bound> W<X> { pub fn $inherent($receiver) -> u32 { $N } }
    impl W<$type> { pub fn m($receiver) -> u32 { $N } }
inherent: m m m k n clone to_string
trait: A B
generic: X &X W<X> Box<X> Option<X>
    &mut X
bound: A A B Sub Clone Copy Send Show Any std::fmt::Display
bounds: A A Sub A+$bound A+$bound $bound+$bound
favorite_shape: own wrapped loud number text boxed
shape: own wrapped loud number text boxed $favorite_shape $favorite_shape $favorite_shape
type: $type_@shape $type_@shape &$type_@shape
type_own: S
type_wrapped: W<Loud>
type_loud: Loud
type_number: $favorite_number
type_text: String
type_boxed: Box<S>
favorite_number: u8 i32 u128
value: $value_@favorite_shape
value_own: S(loud(1))
value_wrapped: W(loud(2))
value_loud: loud(3)
value_number: 4
value_text: String::from(\"five\")
value_boxed: Box::new(S(loud(6)))

maker:
    pub fn make(_: Loud) -> impl $bounds { $value }
    pub fn make(y: Loud) -> impl $bounds { if y.key == 0 { return $value; } let mut x = make(loud(0)); $use*1 $value }
    pub fn make(y: Loud) -> impl @bounds { inner(y) } fn inner(_y: impl Any) -> impl @bounds + $bound { $value }
    pub fn make(y: Loud) -> impl @bounds { hide($value) } fn hide<X: @bounds>(x: X) -> impl @bounds { x }
    pub fn make(_: Loud) -> Option<impl $bounds> { Some($value) }
    pub fn make(y: Loud) -> impl @bounds { later(y)() } fn later(y: Loud) -> impl $callable() -> $type_@favorite_shape { move || { show(&y); $value } }
    pub fn make(y: Loud) -> impl @bounds { many(y).last().unwrap() } fn many(y: Loud) -> impl Iterator<Item = $type_@favorite_shape> { (0..2).map(move |_| { show(&y); $value }) }
    pub fn make(y: Loud) -> impl @bounds { pair(y).0 } fn pair(y: Loud) -> (impl @bounds, Loud) { ($value, y) }
callable: Fn FnMut FnOnce
taker:
    pub fn ~(mut x: impl $bounds, _: impl Any) { $use*2 }
    pub fn ~<Y: Show>(mut x: impl $bounds, y: Y) { show(&y); $use*2 }
    pub fn ~(x: impl Into<$type_@favorite_shape>, _y: impl Show) { let mut x = x.into(); $use*2 }
taker_name: take eat
family:
    pub trait Family { type Of<X: A>: $family_bound; fn wrap<X: A>(x: X) -> Self::Of<X>; } $member-u8*1 $member-i32*1 pub fn through<F: Family>(_: F, x: impl A + $bound) { let mut x = F::wrap(x); $use*2 }
    pub trait Lend { type Of<'a>: $family_bound where Self: 'a; fn lend<'a>(&'a mut self) -> Self::Of<'a>; } $lender*1 pub fn through<L: Lend>(_: u8, mut l: L) { let mut x = l.lend(); $use*2 }
family_bound: Any Any A B Show
member:
    impl Family for ~ { type Of<X: A> = X; fn wrap<X: A>(x: X) -> X { note($N, x) } }
    impl Family for ~ { type Of<X: A> = W<X>; fn wrap<X: A>(x: X) -> W<X> { note($N, W(x)) } }
    impl Family for ~ { type Of<X: A> = Box<X>; fn wrap<X: A>(x: X) -> Self::Of<X> { Box::new(x) } }
    impl Family for ~ { type Of<X: A> = $type_@favorite_shape; fn wrap<X: A>(mut x: X) -> Self::Of<X> { $use*1 $value } }
lender:
    impl<X: $bounds> Lend for X { type Of<'a> = &'a X where X: 'a; fn lend<'a>(&'a mut self) -> &'a X { self } }
    impl<X: $bounds> Lend for X { type Of<'a> = W<&'a mut X> where X: 'a; fn lend<'a>(&'a mut self) -> Self::Of<'a> { W(self) } }
    impl<X> Lend for X { type Of<'a> = $type_@favorite_shape where X: 'a; fn lend<'a>(&'a mut self) -> Self::Of<'a> { $value } }

run:
    $block*3
block:
    { let mut x = $source; $use*5 }
    $taker_name($source, loud(8));
    through($selector, $source);
source: make(loud(7)) make(loud(7)) make(loud(7)) $value W($source) u8::wrap($source) i32::wrap($source)
selector: 1 1u8
use:
    show(&$place.$method());
    show(&$place.$method());
    show(&$place.clone().$method());
    show(&Probe(&$place.clone()).is_reference());
    show(&$place.lend().$method());
    show(&(|| $place.m())());
    { let y = x; say($N); }
    show(&x);
place: x x x (&x) (&&x) (*x) W(&x) Box::new(x) Some(&x)
    (&mut x)
method: m m m m k n to_string
";
