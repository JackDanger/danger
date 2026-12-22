// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named impls. In a case's twin, which has none, each name is a type that wraps `P` and has the name's impls.
//!
//! A wrapper forwards each trait that its name lacks. Where a module imports a name, its `T` is that wrapper.

pub const RULES: &str = "
part:
    pub use std::{cmp::Ordering, fmt::{self, Display, Formatter}, ops::{Add, AddAssign, Neg}}; $types*1 $traits*1 $defaults*1 $containers*1 $name-A*1 $name-B*1 $generic_name*1 $function-h*1 $function-g*1 $function-f*1
types:
    #[derive(Clone, Copy)] pub struct P { pub k: u8 } pub trait New: Copy + Send { fn new(k: u8) -> Self; fn key(&self) -> u8; } impl New for P { fn new(k: u8) -> P { P { k } } fn key(&self) -> u8 { self.k } } pub fn new<T: New>(k: u8) -> T { T::new(k) } #[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)] pub struct W<T>(pub T);
traits:
    pub trait Base { fn m(&self) -> u32; fn d(&self) -> u32 { Self::m(self) + 100000 } } pub trait Sub: Base { fn s(&self) -> u32; } pub trait Wide { type Out: Show + Default; const K: u32; fn w(&self) -> Self::Out; } pub trait Extra { fn e(&self) -> u32; } impl<T: Base> Extra for T { fn e(&self) -> u32 { T::m(self) } }
defaults:
    impl Base for P $base impl Sub for P $sub impl Wide for P $wide impl PartialEq for P $equal impl Eq for P {} impl PartialOrd for P $partial impl Ord for P $total impl Default for P $default impl Display for P $display impl Add<u8> for P $add impl AddAssign<u8> for P $assign impl Neg for P $negate impl From<u8> for P $convert $iterating_@favorite_mode*1
containers:
    impl<T: Base> Base for W<T> { fn m(&self) -> u32 { self.0.m() } } impl<T: Base> Base for Option<T> { fn m(&self) -> u32 { self.as_ref().map_or(0, T::m) } } $nothing*0 #[keyed_by(Base)] pub struct K<T: Base>(pub T); impl<T: Base> K<T> { pub fn ask(&self) -> u32 { self.0.m() } } impl<T: Base> Drop for K<T> { fn drop(&mut self) { say(self.0.m()) } } $nothing*0 pub struct L<T: Wide>(pub u8, pub T::Out, pub u8); $nothing*0 pub fn hide<T: Base>(x: T) -> impl Base { x } pub fn hide_sub<T: Sub>(x: T) -> impl Sub { x } pub fn hide_iterator<T: Iterator>(x: T) -> impl Iterator<Item = T::Item> { x } $nothing*0 pub trait Has { type Item; fn item(self) -> Self::Item; } impl<T> Has for W<T> { type Item = T; fn item(self) -> T { self.0 } } pub fn ask<H: Has>(h: H) -> u32 where H::Item: Base { h.item().m() } $nothing*0 pub trait Holds { type Item: Base; fn held(self) -> Self::Item; } impl<T: Base> Holds for W<T> { type Item = T; fn held(self) -> T { self.0 } } pub fn ask_held<H: Holds>(h: H) -> u32 { h.held().m() } $nothing*0 pub fn ask_fixed<T, H: Holds<Item = T>>(h: H) -> u32 where T: Base { h.held().m() }
base:
    { fn m(&self) -> u32 { $N } }
    { fn m(&self) -> u32 { $N } fn d(&self) -> u32 { $N } }
sub:
    { fn s(&self) -> u32 { note($N, Self::m(self)) } }
wide:
    { type Out = $output; const K: u32 = $N; fn w(&self) -> Self::Out { note(Self::K, Default::default()) } }
output: u8 u128 String Loud ()
equal:
    { fn eq(&self, o: &Self) -> bool { note($N, self.k / 2 == o.k / 2) } }
partial:
    { fn partial_cmp(&self, o: &Self) -> Option<Ordering> { note($N, Some(<Self as Ord>::cmp(self, o))) } }
total:
    { fn cmp(&self, o: &Self) -> Ordering { note($N, (self.k ^ @mask).cmp(&(o.k ^ @mask))) } }
mask: 0 1 2 3
default:
    { fn default() -> Self { note($N, new(1)) } }
display:
    { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { f.pad(\"$N\") } }
add:
    { type Output = u32; fn add(self, _: u8) -> u32 { $N } }
assign:
    { fn add_assign(&mut self, _: u8) { say($N) } }
negate:
    { type Output = u32; fn neg(self) -> u32 { $N } }
convert:
    { fn from(k: u8) -> Self { note($N, new(k)) } }
iterate:
    { type Item = u32; fn next(&mut self) -> Option<u32> { *self = new(self.k.checked_sub(1)?); Some($N) } }

name:
    $wrapper-~*1 $own_base-~*1 $own_sub-~*1 $own_wide-~*1 $own_order-~*1 $own_others-~*1
favorite_mode: no yes
iterating_no:
iterating_yes:
    impl Iterator for P $iterate $nothing*0 pub impl Iterator for P as A $iterate $nothing*0 pub impl Iterator for P as B $iterate
wrapper:
    // twin: #[derive(Clone, Copy)] pub struct ~(P); impl New for ~ { fn new(k: u8) -> ~ { ~(new(k)) } fn key(&self) -> u8 { self.k } } impl std::ops::Deref for ~ { type Target = P; fn deref(&self) -> &P { &self.0 } }
own_base:
    pub impl Base for P as ~ $base
    pub impl Base for P as ~ { fn m(&self) -> u32 { note($N, P::m(self)) } }
    // twin: impl Base for ~ { fn m(&self) -> u32 { P::m(self) } fn d(&self) -> u32 { P::d(self) } }
own_sub:
    pub impl Sub for P as ~ $sub
own_wide:
    pub impl Wide for P as ~ $wide
    // twin: impl Wide for ~ { type Out = <P as Wide>::Out; const K: u32 = P::K; fn w(&self) -> Self::Out { P::w(self) } }
own_order:
    pub impl PartialEq for P as ~ $equal pub impl Eq for P as ~ {} $own_ordering-~
    // twin: impl PartialEq for ~ { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } } impl Eq for ~ {} $own_ordering-~*1
own_ordering:
    pub impl PartialOrd for P as ~ $partial pub impl Ord for P as ~ $total
own_others:
    pub impl Default for P as ~ $default pub impl Display for P as ~ $display pub impl Add<u8> for P as ~ $add pub impl AddAssign<u8> for P as ~ $assign pub impl Neg for P as ~ $negate pub impl From<u8> for P as ~ $convert
    // twin: impl Default for ~ { fn default() -> ~ { ~(P::default()) } } impl Display for ~ { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { self.0.fmt(f) } } impl Add<u8> for ~ { type Output = u32; fn add(self, n: u8) -> u32 { self.0 + n } } impl AddAssign<u8> for ~ { fn add_assign(&mut self, n: u8) { self.0 += n } } impl Neg for ~ { type Output = u32; fn neg(self) -> u32 { -self.0 } } impl From<u8> for ~ { fn from(k: u8) -> ~ { ~(P::from(k)) } }
generic_name:
    // twin: #[derive(Clone, Copy, PartialEq, Eq)] pub struct R<T>(T); impl<T: New> New for R<T> { fn new(k: u8) -> Self { R(new(k)) } fn key(&self) -> u8 { self.0.key() } } impl<T> std::ops::Deref for R<T> { type Target = T; fn deref(&self) -> &T { &self.0 } } $generic_impls*1
generic_impls:
    pub impl<T: Base> Base for T as R { fn m(&self) -> u32 { note($N, T::m(self)) } } $nothing*0 pub impl<T: PartialOrd> PartialOrd for T as R { fn partial_cmp(&self, o: &Self) -> Option<Ordering> { T::partial_cmp(o, self) } } pub impl<T: Ord> Ord for T as R { fn cmp(&self, o: &Self) -> Ordering { T::cmp(o, self) } }

favorite_first: Base Base Base Sub Sub Wide Ord Ord PartialOrd PartialEq Default Display Add AddAssign Neg From Iterator IntoIterator
favorite_second: Base Base Sub Wide Ord PartialEq Default Display Add AddAssign Any Any Any
function:
    pub fn ~<T: New + 'static + $bound_@favorite_first + $bound_@favorite_second>(x: T, y: T) { $use*3 $below_~*1 }
    pub fn ~<T: New + 'static>(x: T, y: T) where T: $bound_@favorite_first { $use_@favorite_first*3 $below_~*1 }
below_h:
below_g: $passing-h
below_f: $passing-g
passing: $handing-~ $handing-~ $handing-~ ~::<$chosen>(new(1),new(2));
    ~(P { k: 1 }, P { k: 2 });
handing: ~(x,y); ~(y,x); ~::<T>(x,y); ~::<R<T>>(new(1),new(2)); (||~(x,y))(); [~::<T>][0](x,y); std::thread::scope(|s|{s.spawn(move||~(x,y));});
    { let p: fn(T, T) = ~; p(x, y); }
    { let b: Box<dyn Fn(T, T)> = Box::new(~); b(x, y); }
chosen: A A B B P R<$chosen>
plain_name: A B P
use: $use_@favorite_first $use_@favorite_first $use_@favorite_second
bound_Any: Any
use_Any: $nothing
bound_Base: Base
use_Base: show(&$based.$base_method()); show(&$based.$base_method()); show(&Base::m(&$based)); show(&K($based).ask()); show(&ask(W($based))); show(&ask_held(W($based))); show(&ask_fixed(W($based))); show(&W($based).held().m()); show(&[x].map(|v|v.m()));
    let _v = vec![K($based)];
    let _v: Box<dyn Any> = Box::new(K($based));
    show(&(&$based as &dyn Base).d());
    show(&(Box::new($based) as Box<dyn Base>).m());
based: x x W($based) Some($based) hide($based)
base_method: m m d e
bound_Sub: Sub
use_Sub: $use_Base show(&x.s()); show(&hide_sub(x).$sub_method()); show(&hide_sub(hide_sub(x)).$sub_method());
    show(&(Box::new(hide_sub(x)) as Box<dyn Sub>).$sub_method());
    show(&(&x as &dyn Sub).$sub_method());
sub_method: s m d
bound_Wide: Wide
use_Wide: show(&x.w()); show(&T::K); show(&T::Out::default()); show(&vec![x.w(),y.w()]);
    { let l = L::<T>(1, x.w(), 2); show(&(l.0, &l.1, l.2)); }
bound_PartialEq: PartialEq+Default
use_PartialEq: show(&(x==y)); show(&(@around(x)!=@around(y))); show(&([x,y]==[x,x])); show(&((1,x)==(1,y))); show(&[x].contains(&y));
    { let mut v = vec![x, y, y]; v.dedup(); show(&v.len()); }
around: & Some W Box::new std::cmp::Reverse
bound_PartialOrd: PartialOrd
use_PartialOrd: $use_PartialEq show(&(x<y)); show(&(@around(x)>=@around(y))); show(&(vec![x]<vec![y])); show(&x.partial_cmp(&y));
bound_Ord: Ord
use_Ord: $use_PartialOrd $use_PartialOrd show(&x.cmp(&y)); show(&x.max(y).key()); show(&[x,y].iter().min().unwrap().key()); show(&@around(x).cmp(&@around(y)));
    { mute(); let mut v = [x, y, new(0), new(3)]; v.sort(); show(&v.map(|v| v.key())); }
    { mute(); let mut v = std::collections::BTreeSet::new(); v.insert(x); v.insert(y); drain(v.iter().map(|v| v.key())); }
    { mute(); let mut v = std::collections::BinaryHeap::new(); v.push(x); v.push(y); show(&v.pop().unwrap().key()); }
bound_Default: Default
use_Default: T::default(); W::<T>::default(); None::<T>.unwrap_or_default();
    std::mem::take(&mut { x });
bound_Display: Display
use_Display: println!(\"{x:>6}\"); show(&x.to_string()); show(&format!(\"{}\",Box::new(&x)));
bound_Add: Add<u8,Output=u32>
use_Add: show(&(x+1u8)); show(&x.add(1u8)); show(&(x+1));
bound_AddAssign: AddAssign<u8>
use_AddAssign:
    { let mut v = [x]; v[0] += 1u8; }
bound_Neg: Neg<Output=u32>
use_Neg: show(&-x);
bound_From: From<u8>
use_From: T::from(1u8); Into::<T>::into(1u8); Some(1u8).map(T::from);
    (|| -> Result<(), T> { Err(1u8)? })();
bound_IntoIterator: IntoIterator<Item=u32>
use_IntoIterator: drain(x); show(&x.into_iter().next()); drain((0..1).chain(x)); drain([x].into_iter().flatten());
    for v in x { show(&v); }
    { let mut v: Vec<u32> = Vec::new(); v.extend(x); show(&v); }
bound_Iterator: Iterator<Item=u32>
use_Iterator: $use_IntoIterator $use_IntoIterator drain(x.map(|v|v)); drain(x.zip(y)); drain(hide_iterator(x)); show(&x.peekable().peek());
    for v in &mut { x } { show(&v); }
    show(&(&mut { x } as &mut dyn Iterator<Item = u32>).next());

run:
    $calling*4 } $nothing*0 mod inner { use support::*; use crate::part~::*; $import-~*1 pub fn rest() { let (x, y) = (new::<T>(1), new::<T>(2)); $use*4 $handing-f*1 }
calling: f::<$chosen>(new(1),new(2)); f::<$chosen>(new(1),new(2)); g::<$chosen>(new(1),new(2)); inner::rest(); inner::rest(); show(&K::<$chosen>(new(1)).ask()); show(&hide::<$chosen>(new(1)).m()); show(&$plain_name::d(&new(1))); show(&$plain_name::s(&new(1))); show(&$plain_name::w(&new(1))); show(&L::<$chosen>(1,Default::default(),2).1);
import:
    use crate::part~::A; type T = P; // twin: type T = A;
    use crate::part~::A; type T = P; // twin: type T = A;
    type T = P;
";
