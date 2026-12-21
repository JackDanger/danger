// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trait objects: supertraits, parameters, associated types, binders, markers and upcasts.

pub const RULES: &str = "
part:
    pub struct S(pub Loud); pub struct W<X>(pub X); pub use std::sync::Arc; $nothing*0 $traits*1 $impls-S*1 $generic_impls*1 $generic*2
traits:
    pub trait A { fn a(&self) -> u32; } pub trait G<X> { fn g(&self, x: X) -> X; } pub trait I { type Item; fn i(&self) -> Self::Item; } $nothing*0 pub trait B: $super_@favorite_first { fn b(&self) -> u32 { $N } fn m(&mut self) -> u32 { $N } } $nothing*0 pub trait C: B + $super_@favorite_second { fn c(&self) -> u32 { self.b() } $consuming*1 } $nothing*0 pub trait D<X>: B + G<X> { fn d(&self, x: X) -> X { G::<X>::g(self, x) } }
consuming: $nothing $nothing
    fn o(self: Box<Self>) -> u32 { $N }
favorite_first: plain parameter item open ranked marker shown
favorite_second: plain parameter other item ranked marker shown
super_plain: A
super_parameter: G<u8>
super_other: G<Loud>
super_item: I<Item=Loud>
super_open: I
super_ranked:
    for<'r> G<&'r u8>
super_marker: Send Sync Send+Sync 'static
super_shown: std::fmt::Debug
fixed: $fixed_@favorite_first
fixed_plain:
fixed_parameter:
fixed_item:
fixed_open: <Item=Loud>
fixed_ranked:
fixed_marker:
fixed_shown:
impls:
    impl A for ~ { fn a(&self) -> u32 { $N } } impl<Y> G<Y> for ~ { fn g(&self, x: Y) -> Y { note($N, x) } } impl I for ~ { type Item = Loud; fn i(&self) -> Loud { note($N, loud(1)) } } impl std::fmt::Debug for ~ { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.pad(\"$N\") } } $nothing*0 impl B for ~ { $overriding } $nothing*0 impl C for ~ {} $nothing*0 impl<Y> D<Y> for ~ {}
generic_impls:
    impl<X: Show> A for W<X> { fn a(&self) -> u32 { show(&self.0); $N } } impl<X: Show, Y> G<Y> for W<X> { fn g(&self, x: Y) -> Y { show(&self.0); x } } impl<X> I for W<X> { type Item = Loud; fn i(&self) -> Loud { loud(2) } } impl<X> std::fmt::Debug for W<X> { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.pad(\"$N\") } } $nothing*0 impl<X: $lasting> B for W<X> { $overriding } $nothing*0 impl<X: $lasting> C for W<X> {} $nothing*0 impl<X: $lasting, Y> D<Y> for W<X> {}
lasting: Show+Send+Sync+'static
overriding: $nothing
    fn b(&self) -> u32 { $N }
generic:
    pub fn wrap<X: $lasting>(x: X) { let v = W(x); $session }
    pub fn pass<X: $bound + Send + Sync + 'static>(v: X) { $session }
    pub fn look<X: $bound + ?Sized>(o: &X) { $use*3 }
run: $statement*4
statement: wrap($content); pass($value);
    { let v = $value; $session }
    { let v = $value; $session }
content: loud(3) () 7u8 [9u128;3] String::new()
value: S(loud(0)) W($content)
favorite_bound: B$fixed B$fixed C$fixed C$fixed D<Loud> $super_@favorite_first$fixed
bound: $favorite_bound
markers: $nothing $nothing +Send +Send+Sync +'static
session:
    { let mut v = v; $making*1 $use*4 }
making:
    let mut o: Box<dyn $bound$markers> = Box::new(v);
    let o: Arc<dyn $bound$markers> = Arc::new(v);
    let o = &v as &(dyn $bound$markers);
    let o: &mut (dyn $bound$markers) = &mut v;
upper: B$fixed $super_@favorite_first$fixed $super_@favorite_first$fixed $super_@favorite_second G<Loud> $bound
use: $call $call $call look(&*o);
    { let o: &(dyn $upper$markers) = &*o; $use*2 }
    { let o = &mut *o as &mut (dyn $upper); $use*2 }
    { let mut o: Box<dyn $upper$markers> = o; $use*2 }
call: $call_@favorite_first $call_@favorite_first $call_@favorite_second show(&o.b()); show(&o.m()); show(&o.c()); show(&o.o()); show(&o.d(loud(4)));
call_plain: show(&o.a()); show(&A::a(&*o));
call_parameter: show(&o.g(1u8));
call_other: show(&o.g(loud(5)));
call_item: show(&o.i());
call_open: $call_item
call_ranked: show(&o.g(&loud(6).key));
call_marker: $nothing
call_shown: println!(\"{o:?}\");
";
